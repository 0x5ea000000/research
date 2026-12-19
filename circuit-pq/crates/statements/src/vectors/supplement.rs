//! The supplementary vectors (spec §9): honest ZKTransfers with inactive
//! slots, and for each relation instances that the statement rejects, each
//! with the constraint it violates. Files of the format of the honest
//! vectors next to them:
//!
//! - `transfer_inactive.json`: two honest cases, 2 inputs and 3 outputs
//!   active: in the first slots, then in slots that are not a prefix
//!   (`a = 0101`, `b = 01001010`);
//! - `pol_rejected.json`, `transfer_rejected.json`, `poq_rejected.json`: one
//!   case per violation of the checker, in the order it checks them, with
//!   the key `violation` (the violation's name in spec §6.5, §7.5 or §8.5,
//!   with its slots) instead of `outputs`.
//!
//! A rejected case is the honest instance of the same seed with the least
//! change that violates its constraint and none that is checked earlier.

use super::*;
use crate::ledger::Ledger;
use crate::pol::PolViolation;
use crate::poq::PoqViolation;
use crate::transfer::TransferViolation;
use pq_primitives::vrf_order;

/// An instance the statement rejects, and the violation its checker
/// returns, as it is named.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Rejected<P, W> {
    pub public: P,
    pub witness: W,
    pub violation: String,
}

pub type RejectedPol<F> = Rejected<PolPublic<F>, PolWitness<F>>;
pub type RejectedTransfer<F> = Rejected<TransferPublic<F>, TransferWitness<F>>;
pub type RejectedPoq<F> = Rejected<PoqPublic<F>, PoqWitness<F>>;

/// The supplementary vectors of one suite (module documentation).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Supplement<F> {
    pub seed: u64,
    /// The active slots a prefix, then not.
    pub transfer_inactive: [TransferCase<F>; 2],
    /// One per [`PolViolation`].
    pub pol_rejected: [RejectedPol<F>; 6],
    /// One per [`TransferViolation`].
    pub transfer_rejected: [RejectedTransfer<F>; 5],
    /// One per [`PoqViolation`].
    pub poq_rejected: [RejectedPoq<F>; 6],
}

/// The supplementary vectors of `S` for `seed`: the rejected instances are
/// made from [`generate`]'s, the honest transfers drawn from a generator of
/// their own.
///
/// # Panics
///
/// If a checker does not return the violation a case is made for.
pub fn generate_supplement<S: Suite>(seed: u64) -> Supplement<S::F> {
    Supplement {
        seed,
        transfer_inactive: transfer_inactive::<S>(seed),
        pol_rejected: pol_rejected::<S>(seed),
        transfer_rejected: transfer_rejected::<S>(seed),
        poq_rejected: poq_rejected::<S>(seed),
    }
}

fn transfer_inactive<S: Suite>(seed: u64) -> [TransferCase<S::F>; 2] {
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(seed);
    [false, true].map(|scattered| {
        let (_, mut public, mut witness) = build_transfer::<S>(&mut rng, 2, 3);
        if scattered {
            public.inputs_active.swap(0, 3);
            witness.inputs.swap(0, 3);
            for (from, to) in [(0, 6), (2, 4)] {
                public.outputs_active.swap(from, to);
                witness.outputs.swap(from, to);
            }
        }
        let outputs = check_transfer::<S>(&public, &witness).expect("honest ZKTransfer");
        Case {
            public,
            witness,
            outputs,
        }
    })
}

/// `x` with its last element changed.
fn last_changed<F: PrimeField64>(x: &mut Digest<F>) {
    *x.0.last_mut().expect("a digest") += F::ONE;
}

fn pol_rejected<S: Suite>(seed: u64) -> [RejectedPol<S::F>; 6] {
    use PolViolation::*;
    let (ledger, public, witness) = build_pol::<S>(&mut Xoshiro256PlusPlus::seed_from_u64(seed));
    // The ledger after the note is spent in its set.
    let set = (witness.set_selectors.iter().enumerate())
        .fold(0, |set, (i, &bit)| set | usize::from(bit) << i);
    let cm = crate::notes::note_commitment::<S>(
        witness.value,
        &witness.nonce,
        &crate::notes::public_key::<S>(&witness.nf_key),
        &crate::notes::public_key::<S>(&witness.staking_sk),
    );
    let nf = crate::notes::note_nullifier::<S>(&cm, &witness.nf_key);
    let mut spent = ledger;
    spent.spend(set, nf.clone()).expect("the note is unspent");
    let nfs = spent.set(set).nfs();
    // The note's own leaf `(nf, _)`, and the one before it, `(_, nf)`.
    let leaf = |own: bool| {
        (0..nfs.len() as u64)
            .find(|&i| {
                nfs.leaf(i)
                    .is_some_and(|(low, next)| nf == if own { low } else { next })
            })
            .expect("a leaf of the spent note")
    };
    let (own, before) = (leaf(true), leaf(false));

    [
        PublicOutOfRange,
        NotAged,
        LosesLottery,
        NotLatest,
        LowLeafNotBelow,
        NextLeafNotAbove,
    ]
    .map(|violation| {
        let (mut p, mut w) = (public.clone(), witness.clone());
        match violation {
            PublicOutOfRange => p.t1 = vrf_order::<S>(),
            NotAged => last_changed(&mut p.eligible_aged),
            // A threshold of 0.
            LosesLottery => (p.t0, p.t1) = (BigUint::ZERO, BigUint::ZERO),
            NotLatest => last_changed(&mut p.eligible_latest),
            // The low leaf of the spent note's set: the note's own, then
            // the one before it.
            LowLeafNotBelow => low_leaf_of::<S>(&spent, set, own, &mut p, &mut w),
            NextLeafNotAbove => low_leaf_of::<S>(&spent, set, before, &mut p, &mut w),
        }
        assert_eq!(check_pol::<S>(&p, &w), Err(violation));
        Rejected {
            public: p,
            witness: w,
            violation: format!("{violation:?}"),
        }
    })
}

/// Sets the latest part of a PoL to the state of `ledger`, the low leaf to
/// leaf `low` of the nullifier tree of `set`.
fn low_leaf_of<S: Suite>(
    ledger: &Ledger<S>,
    set: usize,
    low: u64,
    p: &mut PolPublic<S::F>,
    w: &mut PolWitness<S::F>,
) {
    let notes = ledger.set(set);
    (w.low_leaf_nf, w.low_leaf_next_nf) = notes.nfs().leaf(low).expect("a used leaf");
    w.low_leaf_path = notes.nfs().path(low);
    w.cm_root_latest = notes.cm_root();
    w.set_latest_path = ledger.set_path(set).nodes;
    p.eligible_latest = ledger.eligible_root();
}

fn transfer_rejected<S: Suite>(seed: u64) -> [RejectedTransfer<S::F>; 5] {
    use TransferViolation::*;
    let honest = generate::<S>(seed).transfer;
    [
        InactiveInputHasValue(3),
        DuplicateNullifier(0, 1),
        InputNotInTree(2),
        InactiveOutputHasValue(7),
        Unbalanced,
    ]
    .map(|violation| {
        let (mut p, mut w) = (honest.public.clone(), honest.witness.clone());
        match violation {
            InactiveInputHasValue(i) => p.inputs_active[i] = false,
            DuplicateNullifier(i, j) => w.inputs[j] = w.inputs[i].clone(),
            InputNotInTree(i) => last_changed(&mut w.inputs[i].path.nodes[0]),
            InactiveOutputHasValue(j) => {
                p.outputs_active[j] = false;
                w.outputs[j].value = 1;
            }
            // More than 4 values of 64 bits hold.
            Unbalanced => w.outputs.iter_mut().for_each(|o| o.value = u64::MAX),
        }
        assert_eq!(check_transfer::<S>(&p, &w), Err(violation));
        Rejected {
            public: p,
            witness: w,
            violation: format!("{violation:?}"),
        }
    })
}

fn poq_rejected<S: Suite>(seed: u64) -> [RejectedPoq<S::F>; 6] {
    use PoqViolation::*;
    let honest = generate::<S>(seed).poq;
    // Each with the role whose instance it changes, an index of `POQ_ROLES`.
    [
        (PublicOutOfRange, 0),
        (SlotOutOfWindow, 1),
        (IndexOverQuota, 0),
        (NotRegistered, 0),
        (NotLeader, 1),
        (PowNotWinning, 2),
    ]
    .map(|(violation, role)| {
        let (mut p, mut w) = (honest[role].public.clone(), honest[role].witness.clone());
        match violation {
            PublicOutOfRange => p.pol_t0 = vrf_order::<S>(),
            SlotOutOfWindow => {
                p.pol_window_first_slot = w.pol.pol_sl.wrapping_add(1);
                p.pol_window_last_slot = u64::MAX;
            }
            IndexOverQuota => w.index = p.core_quota,
            NotRegistered => last_changed(&mut p.core_root),
            NotLeader => last_changed(&mut p.pol_eligible_aged),
            PowNotWinning => p.pow_blend_difficulty = BigUint::ZERO,
        }
        assert_eq!(check_poq::<S>(&p, &w), Err(violation));
        Rejected {
            public: p,
            witness: w,
            violation: format!("{violation:?}"),
        }
    })
}

/// Writes the supplementary vectors of `S` for `seed` to
/// `dir/{transfer_inactive,pol_rejected,transfer_rejected,poq_rejected}.json`,
/// creating `dir` if needed.
pub fn write_supplement<S: Suite>(dir: &Path, seed: u64) -> io::Result<()> {
    let v = generate_supplement::<S>(seed);
    fs::create_dir_all(dir)?;
    write_file::<S, _>(dir, "transfer_inactive", seed, &v.transfer_inactive)?;
    write_file::<S, _>(dir, "pol_rejected", seed, &v.pol_rejected)?;
    write_file::<S, _>(dir, "transfer_rejected", seed, &v.transfer_rejected)?;
    write_file::<S, _>(dir, "poq_rejected", seed, &v.poq_rejected)
}

/// Reads the supplementary vectors of `S` from `dir`, with the refusals of
/// [`read_vectors`]. The violations are read as they are: the checkers
/// confirm them.
pub fn read_supplement<S: Suite>(dir: &Path) -> io::Result<Supplement<S::F>> {
    let (seed, transfer_inactive) = read_file::<S, _, 2>(dir, "transfer_inactive")?;
    let (pol_seed, pol_rejected) = read_file::<S, _, 6>(dir, "pol_rejected")?;
    let (transfer_seed, transfer_rejected) = read_file::<S, _, 5>(dir, "transfer_rejected")?;
    let (poq_seed, poq_rejected) = read_file::<S, _, 6>(dir, "poq_rejected")?;
    if [pol_seed, transfer_seed, poq_seed] != [seed; 3] {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("{}: the files have different seeds", dir.display()),
        ));
    }
    Ok(Supplement {
        seed,
        transfer_inactive,
        pol_rejected,
        transfer_rejected,
        poq_rejected,
    })
}

impl<P: Json, W: Json> Json for Rejected<P, W> {
    fn to_json(&self) -> Value {
        let mut m = Map::new();
        m.insert("public".into(), self.public.to_json());
        m.insert("witness".into(), self.witness.to_json());
        m.insert("violation".into(), Value::String(self.violation.clone()));
        Value::Object(m)
    }
    fn from_json(v: &Value) -> R<Self> {
        let m = object(v, &["public", "witness", "violation"])?;
        let get = |key: &str| field(m, key).map_err(|e| format!("{key}: {e}"));
        Ok(Self {
            public: P::from_json(get("public")?).map_err(|e| format!("public: {e}"))?,
            witness: W::from_json(get("witness")?).map_err(|e| format!("witness: {e}"))?,
            violation: get("violation")?
                .as_str()
                .ok_or("violation: expected a string")?
                .into(),
        })
    }
}
