//! Spec §2.6 N6 for prover B, FRI (spec §12.7), STIR (spec §12.8) and WHIR
//! (spec §12.9), on
//! the six suites: an honest proof verifies with its honest inputs, and
//! is rejected (an `Err`, never a panic) when verified with
//!
//! - any one public input or output element changed, each in turn;
//! - another statement ID (the same circuit and byte lengths), another
//!   suite of the field (the same statement), or another protocol string
//!   (the same proof under the other candidates' strings);
//! - any one field of the configuration changed (`BConfig`: the extension
//!   degree, the blowup, the queries, each proof-of-work site, the
//!   batching, the salt and the cap height; `FriParams`: the arity, the
//!   final length and the input coset leaves; `StirParams`: the first and
//!   the later folds' arity, the final length, the out-of-domain samples
//!   and each `t_i`, a change of the round count `M` made together with
//!   `round_queries` of the new `M`, so that a verifier exists;
//!   `WhirParams`: the same, with `t_0` following `num_queries`, which WHIR
//!   requires equal);
//! - another byte input (`msg`, `k_part_one`, `k_part_two`), or one a byte
//!   shorter (its last byte dropped) or longer (a zero byte appended): 31
//!   or 33 bytes, 15 or 17 bytes;
//! - a preprocessed commitment supplied with the proof (B's proof never
//!   carries one: the verifier's own key is the only one it reads).
//!
//! STIR's and WHIR's `round_queries` of another length than `M`, and WHIR's
//! `t_0` other than `num_queries` or `s = 0`, are configuration refusals:
//! `Prepared::new` returns an `Err`, without a panic.
//!
//! `fri_and_stir_proofs_do_not_cross`, `whir_and_other_proofs_do_not_cross`:
//! a proof of one candidate given to another's verifier, the same statement
//! and `BParams`, is rejected, for every pair.
//!
//! `fri_proofs_do_not_cross_extensions` and its STIR and WHIR twins: on the
//! KoalaBear suites (kb-p2 only in debug builds), a proof over KB⁵, KB⁶ or
//! KB⁸ given to the verifier of another of the three, the same statement and
//! parameters, is rejected.
//!
//! Release builds run every statement (ZKTransfer, PoL, PoQ in its three
//! roles); debug builds the gate circuit under a `msg`-like and the hash
//! circuit under a `k_part`-like statement ID. Prover A's proofs given to B
//! and B's given to A are in `pq-bench`'s `tests/cross.rs`, which depends
//! on both provers.

mod common;

use std::marker::PhantomData;
use std::panic::{AssertUnwindSafe, catch_unwind};

use common::{
    Instance, fri, gate, hash, log_degree_of, params, statements, stir_fit_first, whir_fit,
};
use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use p3_koala_bear::KoalaBear;
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover::{ProofRng, StatementId};
use pq_prover_b::encode::{DecodeError, Reader, Writer};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::iopp::stir::{Stir, StirParams};
use pq_prover_b::iopp::whir::{Whir, WhirParams};
use pq_prover_b::iopp::{Input, Iopp};
use pq_prover_b::stark::{BParams, Prepared, VerifyError};
use pq_prover_b::{Batching, Candidate, ConfigError, Fri, Transcript};

/// The gate circuit under a statement with one 32-byte input, the hash
/// circuit under one with two 16-byte inputs (debug fixtures).
const MSG: StatementId = StatementId::new("logos-pq/test/n6-msg/v1", &[32]);
const KPARTS: StatementId = StatementId::new("logos-pq/test/n6-kparts/v1", &[16, 16]);

/// The instances: every statement in release builds, the debug fixtures
/// otherwise.
fn instances<S: AirSuite>() -> Vec<Instance<S>> {
    if cfg!(debug_assertions) {
        let mut g = gate::<S>(3);
        g.id = MSG;
        g.bytes = vec![(0u8..32).map(|i| i.wrapping_mul(7) + 1).collect()];
        let mut h = hash::<S>();
        h.id = KPARTS;
        h.bytes = vec![vec![0x11; 16], [vec![0x22; 15], vec![0]].concat()];
        vec![g, h]
    } else {
        statements::<S>()
    }
}

/// A candidate under test: its honest configuration and its own
/// parameters changed.
trait Tested<S: AirSuite, EF: BExt<S::F>>: Iopp<S, EF>
where
    S::F: TwoAdicField + Ord,
{
    /// The candidate's name in the messages.
    const NAME: &'static str;

    /// The configuration of the honest proofs for the tested degree
    /// `2^log_degree`.
    fn config(log_degree: usize) -> (BParams, Self::Params);

    /// Every configuration of the candidate's own parameters one field away
    /// from `p`, each one the candidate accepts, named.
    fn changed(b: &BParams, p: &Self::Params, log_degree: usize) -> Vec<(String, Self::Params)>;

    /// Parameters the candidate refuses at configuration time, named.
    fn refused(p: &Self::Params) -> Vec<(String, Self::Params)>;

    /// The candidate's parameters under the changed `BParams` `b`: `p`
    /// itself, but for WHIR, whose `t_0` follows `num_queries`.
    fn follow(_b: &BParams, p: &Self::Params) -> Self::Params {
        p.clone()
    }
}

/// FRI: blowup 2, 16 queries, a few proof-of-work bits at every site,
/// independent batching, cap height 2; binary folds to 8 coefficients,
/// input coset leaves off.
impl<S: AirSuite, EF: BExt<S::F>> Tested<S, EF> for Fri
where
    S::F: TwoAdicField + Ord,
{
    const NAME: &'static str = "FRI";

    fn config(_: usize) -> (BParams, FriParams) {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        (b, fri(1, 3, false))
    }

    fn changed(_: &BParams, p: &FriParams, _: usize) -> Vec<(String, FriParams)> {
        let mut out = Vec::new();
        let mut with = |name: &str, f: &dyn Fn(&mut FriParams)| {
            let mut p = *p;
            f(&mut p);
            out.push((name.to_owned(), p));
        };
        with("log_arity + 1", &|p| p.log_arity += 1);
        with("log_final_len + 1", &|p| p.log_final_len += 1);
        with("log_final_len - 1", &|p| p.log_final_len -= 1);
        with("input_coset_leaves", &|p| {
            p.input_coset_leaves = !p.input_coset_leaves
        });
        out
    }

    fn refused(_: &FriParams) -> Vec<(String, FriParams)> {
        Vec::new()
    }
}

/// STIR's honest schedule shape: `(log_first_folding, log_folding,
/// log_final_len, ood_samples, t)`: a first fold of 4, later folds of 8 to
/// 8 coefficients, one out-of-domain sample, 8 queries per round (`t_0·k_0
/// = 32` input points, and 64 with the first fold of 8 among the changed
/// parameters, both within the hash smoke circuit's masks).
/// Every `d_i` is at least 16 on the tested circuits, so that `s + 1` is
/// accepted with the same `t_i`.
const STIR_SHAPE: (usize, usize, usize, usize, usize) = (2, 3, 3, 1, 8);

/// STIR's parameters `(log_first_folding, log_folding, log_final_len)` with
/// `round_queries` fitted to their round count (`stir_fit_first`), `t_0`
/// and `s` those of `b` and `p`.
fn stir_refit(
    b: &BParams,
    p: &StirParams,
    log_degree: usize,
    folds: (usize, usize, usize),
) -> StirParams {
    let mut b2 = b.clone();
    let (first, folding, final_len) = folds;
    let p2 = stir_fit_first(
        &mut b2,
        log_degree,
        first,
        folding,
        final_len,
        p.ood_samples,
        STIR_SHAPE.4,
    );
    assert_eq!(b2.num_queries, b.num_queries, "{p2:?}: t_0 kept");
    assert_eq!(p2.ood_samples, p.ood_samples, "{p2:?}: s kept");
    p2
}

impl<S: AirSuite, EF: BExt<S::F>> Tested<S, EF> for Stir
where
    S::F: TwoAdicField + Ord,
{
    const NAME: &'static str = "STIR";

    fn config(log_degree: usize) -> (BParams, StirParams) {
        let (first, folding, final_len, s, t) = STIR_SHAPE;
        let mut b = params::<S>(Batching::Independent, t);
        b.pow.commit = 1;
        let p = stir_fit_first(&mut b, log_degree, first, folding, final_len, s, t);
        assert!(p.round_queries.len() >= 2, "{p:?}: at least two rounds");
        (b, p)
    }

    fn changed(b: &BParams, p: &StirParams, log_degree: usize) -> Vec<(String, StirParams)> {
        let (first, folding, final_len) = (p.log_first_folding, p.log_folding, p.log_final_len);
        let mut out = Vec::new();
        // The fold arities and the final length: M may change, so
        // round_queries is refitted with them.
        for (name, folds) in [
            ("log_first_folding + 1", (first + 1, folding, final_len)),
            ("log_first_folding - 1", (first - 1, folding, final_len)),
            ("log_folding + 1", (first, folding + 1, final_len)),
            ("log_folding - 1", (first, folding - 1, final_len)),
            ("log_final_len + 1", (first, folding, final_len + 1)),
            ("log_final_len - 1", (first, folding, final_len - 1)),
        ] {
            let p2 = stir_refit(b, p, log_degree, folds);
            let m = p2.round_queries.len();
            out.push((format!("{name} (M = {m})"), p2));
        }
        for (name, s) in [
            ("ood_samples + 1", p.ood_samples + 1),
            ("ood_samples - 1", p.ood_samples - 1),
        ] {
            out.push((
                name.to_owned(),
                StirParams {
                    ood_samples: s,
                    ..p.clone()
                },
            ));
        }
        // Each t_i, i = 1, …, M (t_0 is BParams' num_queries).
        for i in 0..p.round_queries.len() {
            for (sign, delta) in [("+", 1isize), ("-", -1)] {
                let mut p2 = p.clone();
                p2.round_queries[i] = p2.round_queries[i].wrapping_add_signed(delta);
                out.push((format!("t_{} {sign} 1", i + 1), p2));
            }
        }
        out
    }

    fn refused(p: &StirParams) -> Vec<(String, StirParams)> {
        let mut longer = p.clone();
        longer.round_queries.push(STIR_SHAPE.4);
        let mut shorter = p.clone();
        shorter.round_queries.pop();
        vec![
            ("round_queries of M + 1 counts".to_owned(), longer),
            ("round_queries of M - 1 counts".to_owned(), shorter),
        ]
    }
}

/// WHIR's honest shape: `(log_first_folding, log_folding, log_final_len,
/// ood_samples, t)`: a first fold of 4, later folds of 8 to 8 coefficients,
/// two out-of-domain samples (so that `s − 1` is accepted), 8 queries per
/// round (`t_0·2^{k_0} = 32` input points, 64 with the first fold of 8).
const WHIR_SHAPE: (usize, usize, usize, usize, usize) = (2, 3, 3, 2, 8);

/// WHIR's parameters `(log_first_folding, log_folding, log_final_len)` with
/// `round_queries` fitted to their round count (`whir_fit`), `t_0` and `s`
/// those of `b` and `p`.
fn whir_refit(
    b: &BParams,
    p: &WhirParams,
    log_degree: usize,
    folds: (usize, usize, usize),
) -> WhirParams {
    let mut b2 = b.clone();
    let (first, folding, final_len) = folds;
    let p2 = whir_fit(
        &mut b2,
        log_degree,
        first,
        folding,
        final_len,
        p.ood_samples,
        WHIR_SHAPE.4,
    );
    assert_eq!(b2.num_queries, b.num_queries, "{p2:?}: t_0 kept");
    assert_eq!(p2.ood_samples, p.ood_samples, "{p2:?}: s kept");
    p2
}

impl<S: AirSuite, EF: BExt<S::F>> Tested<S, EF> for Whir
where
    S::F: TwoAdicField + Ord,
{
    const NAME: &'static str = "WHIR";

    fn config(log_degree: usize) -> (BParams, WhirParams) {
        let (first, folding, final_len, s, t) = WHIR_SHAPE;
        let mut b = params::<S>(Batching::Independent, t);
        b.pow.commit = 1;
        let p = whir_fit(&mut b, log_degree, first, folding, final_len, s, t);
        assert!(p.round_queries.len() >= 3, "{p:?}: at least two rounds");
        assert_eq!(p.ood_samples, s, "{p:?}");
        (b, p)
    }

    fn changed(b: &BParams, p: &WhirParams, log_degree: usize) -> Vec<(String, WhirParams)> {
        let (first, folding, final_len) = (p.log_first_folding, p.log_folding, p.log_final_len);
        let mut out = Vec::new();
        // The fold arities and the final length: M may change, so
        // round_queries is refitted with them.
        for (name, folds) in [
            ("log_first_folding + 1", (first + 1, folding, final_len)),
            ("log_first_folding - 1", (first - 1, folding, final_len)),
            ("log_folding + 1", (first, folding + 1, final_len)),
            ("log_folding - 1", (first, folding - 1, final_len)),
            ("log_final_len + 1", (first, folding, final_len + 1)),
            ("log_final_len - 1", (first, folding, final_len - 1)),
        ] {
            let p2 = whir_refit(b, p, log_degree, folds);
            let m = p2.round_queries.len();
            out.push((format!("{name} (M = {m})"), p2));
        }
        for (name, s) in [
            ("ood_samples + 1", p.ood_samples + 1),
            ("ood_samples - 1", p.ood_samples - 1),
        ] {
            out.push((
                name.to_owned(),
                WhirParams {
                    ood_samples: s,
                    ..p.clone()
                },
            ));
        }
        // Each t_i, i = 1, …, M − 1 (t_0 follows num_queries, changed with
        // BParams).
        for i in 1..p.round_queries.len() {
            for (sign, delta) in [("+", 1isize), ("-", -1)] {
                let mut p2 = p.clone();
                p2.round_queries[i] = p2.round_queries[i].wrapping_add_signed(delta);
                out.push((format!("t_{i} {sign} 1"), p2));
            }
        }
        out
    }

    fn refused(p: &WhirParams) -> Vec<(String, WhirParams)> {
        let mut longer = p.clone();
        longer.round_queries.push(WHIR_SHAPE.4);
        let mut shorter = p.clone();
        shorter.round_queries.pop();
        let mut t0 = p.clone();
        t0.round_queries[0] += 1;
        let no_sample = WhirParams {
            ood_samples: 0,
            ..p.clone()
        };
        vec![
            ("round_queries of M + 1 counts".to_owned(), longer),
            ("round_queries of M - 1 counts".to_owned(), shorter),
            ("t_0 other than num_queries".to_owned(), t0),
            ("no out-of-domain sample".to_owned(), no_sample),
        ]
    }

    fn follow(b: &BParams, p: &WhirParams) -> WhirParams {
        let mut p = p.clone();
        p.round_queries[0] = b.num_queries;
        p
    }
}

/// Asserts that `verify` returns an `Err` and does not panic.
fn rejected(what: &str, verify: impl FnOnce() -> Result<(), VerifyError>) {
    match catch_unwind(AssertUnwindSafe(verify)) {
        Ok(Err(_)) => {}
        Ok(Ok(())) => panic!("{what}: accepted"),
        Err(_) => panic!("{what}: the verifier panicked"),
    }
}

/// The candidate `I` under another candidate's protocol string: the same
/// proofs, the binding's protocol string and element those of
/// `Candidate::ALL[C]`.
#[derive(Clone, Copy, Debug)]
struct Relabelled<I, const C: usize>(PhantomData<I>);

impl<S: Suite, EF: BExt<S::F>, I: Iopp<S, EF>, const C: usize> Iopp<S, EF> for Relabelled<I, C>
where
    S::F: TwoAdicField + Ord,
{
    type Params = I::Params;
    type Proof = I::Proof;

    fn candidate() -> Candidate {
        Candidate::ALL[C]
    }

    fn config_elems(p: &I::Params) -> Vec<S::F> {
        I::config_elems(p)
    }

    fn input_leaf_arity(p: &I::Params) -> usize {
        I::input_leaf_arity(p)
    }

    fn check(
        b: &BParams,
        p: &I::Params,
        log_degree: usize,
        log_lde: usize,
    ) -> Result<(), ConfigError> {
        I::check(b, p, log_degree, log_lde)
    }

    fn revealed_functionals(b: &BParams, p: &I::Params, log_degree: usize) -> usize {
        I::revealed_functionals(b, p, log_degree)
    }

    fn tree_leaves(b: &BParams, p: &I::Params, log_degree: usize) -> Vec<usize> {
        I::tree_leaves(b, p, log_degree)
    }

    fn codeword_len(b: &BParams, p: &I::Params, log_degree: usize) -> usize {
        I::codeword_len(b, p, log_degree)
    }

    fn prove(
        b: &BParams,
        p: &I::Params,
        codeword: &[EF],
        log_degree: usize,
        transcript: &mut Transcript<S>,
        salts: &mut ProofRng<S>,
    ) -> (Self::Proof, Vec<usize>) {
        I::prove(b, p, codeword, log_degree, transcript, salts)
    }

    fn verify(
        b: &BParams,
        p: &I::Params,
        proof: &Self::Proof,
        log_degree: usize,
        transcript: &mut Transcript<S>,
        input: &mut Input<'_, EF>,
    ) -> Result<(), VerifyError> {
        I::verify(b, p, proof, log_degree, transcript, input)
    }

    fn encode(proof: &Self::Proof, w: &mut Writer<S>) {
        I::encode(proof, w);
    }

    fn decode(
        b: &BParams,
        p: &I::Params,
        log_degree: usize,
        r: &mut Reader<'_, S>,
    ) -> Result<Self::Proof, DecodeError> {
        I::decode(b, p, log_degree, r)
    }
}

/// Every `BParams` one field away from `b`, named.
fn changed_bparams(b: &BParams) -> Vec<(&'static str, BParams)> {
    let mut out = Vec::new();
    let mut with = |name, f: &dyn Fn(&mut BParams)| {
        let mut b = b.clone();
        f(&mut b);
        out.push((name, b));
    };
    with("log_blowup + 1", &|b| b.log_blowup += 1);
    with("num_queries + 1", &|b| b.num_queries += 1);
    with("num_queries - 1", &|b| b.num_queries -= 1);
    with("pow_lookup + 1", &|b| b.pow.lookup += 1);
    with("pow_ood + 1", &|b| b.pow.ood += 1);
    with("pow_batch + 1", &|b| b.pow.batch += 1);
    with("pow_commit + 1", &|b| b.pow.commit += 1);
    with("pow_query + 1", &|b| b.pow.query += 1);
    with("pow_query - 1", &|b| b.pow.query -= 1);
    with("batching", &|b| {
        b.batching = match b.batching {
            Batching::Powers => Batching::Independent,
            Batching::Independent => Batching::Powers,
        }
    });
    with("salt_elems + 1", &|b| b.salt_elems += 1);
    with("cap_height + 1", &|b| b.cap_height += 1);
    with("cap_height - 1", &|b| b.cap_height -= 1);
    out
}

/// The byte inputs with input `i` replaced by `bytes`.
fn replaced(inputs: &[Vec<u8>], i: usize, bytes: Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = inputs.to_vec();
    out[i] = bytes;
    out
}

fn slices(inputs: &[Vec<u8>]) -> Vec<&[u8]> {
    inputs.iter().map(Vec::as_slice).collect()
}

/// `inst`'s proof under the protocol string of `Candidate::ALL[C]` (unless
/// it is `I`'s own) is rejected.
fn relabelled_rejects<S, EF, I, const C: usize>(
    name: &str,
    inst: &Instance<S>,
    b: &BParams,
    p: &I::Params,
    proof: &[u8],
) where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    if Candidate::ALL[C] == I::candidate() {
        return;
    }
    let other =
        Prepared::<S, EF, Relabelled<I, C>>::new(inst.id, (inst.circuit)(), b.clone(), p.clone())
            .expect("configuration");
    assert_eq!(other.config().candidate, Candidate::ALL[C]);
    rejected(
        &format!("{name}: {:?}'s protocol string", Candidate::ALL[C]),
        || other.verify(&inst.publics, &slices(&inst.bytes), proof),
    );
}

/// N6 for the candidate `I` on `S` with the extension `EF` (and `EF2`,
/// another of the field), `S2` the other suite of the field.
fn n6<S, EF, EF2, S2, I>()
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    EF2: BExt<S::F>,
    S2: AirSuite,
    S2::F: TwoAdicField + Ord,
    EF: BExt<S2::F>,
    I: Tested<S, EF> + Tested<S, EF2, Params = <I as Iopp<S, EF>>::Params> + Tested<S2, EF>,
{
    let mut with_prep = 0;
    for (index, inst) in instances::<S>().into_iter().enumerate() {
        let name = format!("{} {} {}", <I as Tested<S, EF>>::NAME, S::NAME, inst.name);
        let log_degree = log_degree_of(&(inst.circuit)());
        let (b, p) = <I as Tested<S, EF>>::config(log_degree);
        let prepared = Prepared::<S, EF, I>::new(inst.id, (inst.circuit)(), b.clone(), p.clone())
            .unwrap_or_else(|e| panic!("{name}: configuration: {e}"));
        let bytes = inst.byte_inputs();
        let proof = prepared
            .prove(&inst.publics, &inst.witness, &bytes)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        // Accepted with the honest inputs.
        prepared
            .verify(&inst.publics, &bytes, &proof)
            .unwrap_or_else(|e| panic!("{name}: honest proof rejected: {e}"));

        // Each public element changed, in turn.
        for i in 0..inst.publics.len() {
            let mut publics = inst.publics.clone();
            publics[i] += S::F::ONE;
            rejected(&format!("{name}: public {i} changed"), || {
                prepared.verify(&publics, &bytes, &proof)
            });
        }

        // Another statement ID: the same circuit and byte lengths.
        let lengths = inst.id.byte_lengths();
        let mut others = vec![StatementId::new("logos-pq/test/n6-other/v1", lengths)];
        for id in [StatementId::ZK_TRANSFER, StatementId::POL, StatementId::POQ] {
            if id != inst.id && id.byte_lengths() == lengths {
                others.push(id);
            }
        }
        for id in others {
            let other = Prepared::<S, EF, I>::new(id, (inst.circuit)(), b.clone(), p.clone())
                .expect("configuration");
            rejected(&format!("{name}: statement {}", id.name()), || {
                other.verify(&inst.publics, &bytes, &proof)
            });
        }

        // Another suite of the field: the same statement, its own honest
        // instance and configuration (STIR's round queries follow the
        // circuit's degree). The proof hash differs too, so this rejection
        // does not isolate the suite name; `suite_name_binds`
        // (`tests/transcript.rs`) does, on the binding alone.
        let inst2 = instances::<S2>().swap_remove(index);
        assert_eq!(inst2.id, inst.id);
        let (b2, p2) = <I as Tested<S2, EF>>::config(log_degree_of(&(inst2.circuit)()));
        let other =
            Prepared::<S2, EF, I>::new(inst2.id, (inst2.circuit)(), b2, p2).expect("configuration");
        rejected(&format!("{name}: suite {}", S2::NAME), || {
            other.verify(&inst2.publics, &slices(&inst2.bytes), &proof)
        });

        // Another protocol string.
        relabelled_rejects::<S, EF, I, 0>(&name, &inst, &b, &p, &proof);
        relabelled_rejects::<S, EF, I, 1>(&name, &inst, &b, &p, &proof);
        relabelled_rejects::<S, EF, I, 2>(&name, &inst, &b, &p, &proof);

        // Each configuration field changed: the extension degree, then
        // every `BParams` field and every field of the candidate's own.
        let other = Prepared::<S, EF2, I>::new(inst.id, (inst.circuit)(), b.clone(), p.clone())
            .expect("configuration");
        rejected(&format!("{name}: k = {}", EF2::DIMENSION), || {
            other.verify(&inst.publics, &bytes, &proof)
        });
        let changed = changed_bparams(&b)
            .into_iter()
            .map(|(field, b2)| {
                let p2 = <I as Tested<S, EF>>::follow(&b2, &p);
                (field.to_owned(), b2, p2)
            })
            .chain(
                <I as Tested<S, EF>>::changed(&b, &p, log_degree)
                    .into_iter()
                    .map(|(field, p2)| (field, b.clone(), p2)),
            );
        for (field, b2, p2) in changed {
            let other = Prepared::<S, EF, I>::new(inst.id, (inst.circuit)(), b2, p2)
                .unwrap_or_else(|e| panic!("{name}: {field}: {e}"));
            assert_ne!(other.config(), prepared.config(), "{name}: {field}");
            rejected(&format!("{name}: {field}"), || {
                other.verify(&inst.publics, &bytes, &proof)
            });
        }
        // The candidate's configuration refusals: an `Err`, no panic.
        for (field, p2) in <I as Tested<S, EF>>::refused(&p) {
            let r = catch_unwind(AssertUnwindSafe(|| {
                Prepared::<S, EF, I>::new(inst.id, (inst.circuit)(), b.clone(), p2).map(|_| ())
            }));
            assert!(
                matches!(r, Ok(Err(ConfigError::Iopp(_)))),
                "{name}: {field}: {:?}",
                r.map_err(|_| "a panic")
            );
        }

        // Another byte input; one a trailing zero byte shorter or longer.
        for (i, input) in inst.bytes.iter().enumerate() {
            for at in [0, input.len() - 1] {
                let mut changed = input.clone();
                changed[at] ^= 1;
                let inputs = replaced(&inst.bytes, i, changed);
                rejected(
                    &format!("{name}: byte input {i}, byte {at} changed"),
                    || prepared.verify(&inst.publics, &slices(&inputs), &proof),
                );
            }
            let shorter = replaced(&inst.bytes, i, input[..input.len() - 1].to_vec());
            let longer = replaced(&inst.bytes, i, [input.as_slice(), &[0]].concat());
            for (what, inputs) in [("shorter", shorter), ("longer", longer)] {
                let r = prepared.verify(&inst.publics, &slices(&inputs), &proof);
                assert!(
                    matches!(r, Err(VerifyError::ByteInputs(_))),
                    "{name}: byte input {i} one byte {what}: {r:?}"
                );
            }
        }
        let mut fewer = inst.bytes.clone();
        fewer.pop();
        rejected(&format!("{name}: a byte input missing"), || {
            prepared.verify(&inst.publics, &slices(&fewer), &proof)
        });

        // A preprocessed commitment supplied with the proof: before it,
        // after the round-1 cap, in place of the round-1 cap, after it.
        if let Some(cap) = prepared.prep_cap() {
            with_prep += 1;
            let mut w = Writer::<S>::new();
            cap.iter().for_each(|d| w.digest(d));
            let cap_bytes = w.finish();
            let round1 = prepared.parts(&proof).expect("decode").caps[0].len()
                * S::DIGEST_LEN
                * pq_prover_b::encode::elem_bytes::<S::F>();
            let forged = [
                ("before the proof", [cap_bytes.as_slice(), &proof].concat()),
                (
                    "after the round-1 cap",
                    [&proof[..round1], cap_bytes.as_slice(), &proof[round1..]].concat(),
                ),
                (
                    "in place of the round-1 cap",
                    [cap_bytes.as_slice(), &proof[round1..]].concat(),
                ),
                ("after the proof", [proof.as_slice(), &cap_bytes].concat()),
            ];
            for (what, forged) in forged {
                rejected(&format!("{name}: preprocessed cap {what}"), || {
                    prepared.verify(&inst.publics, &bytes, &forged)
                });
            }
        }

        // Still accepted with the honest inputs.
        prepared
            .verify(&inst.publics, &bytes, &proof)
            .expect("honest proof");
    }
    assert!(with_prep > 0, "an instance with preprocessed columns");
}

/// A proof of one candidate given to another's verifier, the same
/// statement and `BParams` (STIR's, or WHIR's with `with_whir`), is
/// rejected, for every pair of FRI, STIR and (with `with_whir`) WHIR; each
/// verifies under its own candidate.
fn proofs_do_not_cross<S: AirSuite, EF: BExt<S::F>>(with_whir: bool)
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        let name = format!("{} {}", S::NAME, inst.name);
        let log_degree = log_degree_of(&(inst.circuit)());
        let (b, sp) = if with_whir {
            let (b, _) = <Whir as Tested<S, EF>>::config(log_degree);
            let (_, sp) = <Stir as Tested<S, EF>>::config(log_degree);
            (b, sp)
        } else {
            <Stir as Tested<S, EF>>::config(log_degree)
        };
        let (_, fp) = <Fri as Tested<S, EF>>::config(log_degree);
        let bytes = inst.byte_inputs();
        type Verify<'a> = Box<dyn Fn(&[u8]) -> Result<(), VerifyError> + 'a>;
        let mut provers: Vec<(&str, Vec<u8>, Verify<'_>)> = Vec::new();
        macro_rules! candidate {
            ($label:literal, $i:ty, $p:expr) => {{
                let prepared = Prepared::<S, EF, $i>::new(inst.id, (inst.circuit)(), b.clone(), $p)
                    .unwrap_or_else(|e| panic!("{name}: {} configuration: {e}", $label));
                let proof = prepared
                    .prove(&inst.publics, &inst.witness, &bytes)
                    .unwrap_or_else(|e| panic!("{name}: {} proves: {e}", $label));
                let publics = inst.publics.clone();
                let inputs = bytes.iter().map(|x| x.to_vec()).collect::<Vec<_>>();
                provers.push((
                    $label,
                    proof,
                    Box::new(move |proof: &[u8]| {
                        prepared.verify(&publics, &slices(&inputs), proof)
                    }),
                ));
            }};
        }
        candidate!("FRI", Fri, fp);
        candidate!("STIR", Stir, sp.clone());
        if with_whir {
            let (_, wp) = <Whir as Tested<S, EF>>::config(log_degree);
            candidate!("WHIR", Whir, wp);
        }
        for (label, proof, verify) in &provers {
            verify(proof).unwrap_or_else(|e| panic!("{name}: {label} verifies: {e}"));
        }
        for (from, proof, _) in &provers {
            for (to, _, verify) in &provers {
                if from != to {
                    rejected(&format!("{name}: a {from} proof to {to}"), || verify(proof));
                }
            }
        }
    }
}

/// Proofs of `I` over KB⁵, KB⁶ and KB⁸, the same statement and configuration
/// but for the extension: each verifies over its own and is rejected by the
/// verifiers of the two others.
fn extensions_do_not_cross<S, I>()
where
    S: AirSuite<F = KoalaBear>,
    I: Tested<S, Kb6>
        + Tested<S, Kb5, Params = <I as Iopp<S, Kb6>>::Params>
        + Tested<S, Kb8, Params = <I as Iopp<S, Kb6>>::Params>,
{
    for inst in instances::<S>() {
        let name = format!("{} {} {}", <I as Tested<S, Kb6>>::NAME, S::NAME, inst.name);
        let (b, p) = <I as Tested<S, Kb6>>::config(log_degree_of(&(inst.circuit)()));
        let (publics, bytes) = (&inst.publics, inst.byte_inputs());
        type Verify<'a> = Box<dyn Fn(&[u8]) -> Result<(), VerifyError> + 'a>;
        let mut provers: Vec<(&str, Vec<u8>, Verify<'_>)> = Vec::new();
        macro_rules! over {
            ($label:literal, $ef:ty) => {{
                let prepared =
                    Prepared::<S, $ef, I>::new(inst.id, (inst.circuit)(), b.clone(), p.clone())
                        .unwrap_or_else(|e| panic!("{name}: {} configuration: {e}", $label));
                let proof = prepared
                    .prove(publics, &inst.witness, &bytes)
                    .unwrap_or_else(|e| panic!("{name}: {} proves: {e}", $label));
                let bytes = &bytes;
                let verify = move |proof: &[u8]| prepared.verify(publics, bytes, proof);
                provers.push(($label, proof, Box::new(verify)));
            }};
        }
        over!("KB⁵", Kb5);
        over!("KB⁶", Kb6);
        over!("KB⁸", Kb8);
        for (from, proof, verify) in &provers {
            verify(proof).unwrap_or_else(|e| panic!("{name}: {from} verifies: {e}"));
            for (to, _, verify) in provers.iter().filter(|(to, ..)| to != from) {
                rejected(&format!("{name}: a {from} proof to {to}"), || verify(proof));
            }
        }
    }
}

macro_rules! extensions {
    ($name:ident, $i:ty) => {
        #[test]
        fn $name() {
            extensions_do_not_cross::<KbP2, $i>();
            if !cfg!(debug_assertions) {
                extensions_do_not_cross::<KbRpo, $i>();
                extensions_do_not_cross::<KbRpoP2, $i>();
            }
        }
    };
}

extensions!(fri_proofs_do_not_cross_extensions, Fri);
extensions!(stir_proofs_do_not_cross_extensions, Stir);
extensions!(whir_proofs_do_not_cross_extensions, Whir);

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty, $ef2:ty, $s2:ty) => {
        mod $module {
            use super::*;

            #[test]
            fn honest_proof_rejected_with_other_inputs() {
                n6::<$s, $ef, $ef2, $s2, Fri>();
            }

            #[test]
            fn stir_honest_proof_rejected_with_other_inputs() {
                n6::<$s, $ef, $ef2, $s2, Stir>();
            }

            #[test]
            fn whir_honest_proof_rejected_with_other_inputs() {
                n6::<$s, $ef, $ef2, $s2, Whir>();
            }

            #[test]
            fn fri_and_stir_proofs_do_not_cross() {
                proofs_do_not_cross::<$s, $ef>(false);
            }

            #[test]
            fn whir_and_other_proofs_do_not_cross() {
                proofs_do_not_cross::<$s, $ef>(true);
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, Gl5, GlRpo);
suite!(gl_rpo, GlRpo, Gl3, Gl5, GlP2);
suite!(kb_p2, KbP2, Kb5, Kb8, KbRpo);
suite!(kb_p2_kb6, KbP2, Kb6, Kb5, KbRpo);
suite!(kb_rpo, KbRpo, Kb5, Kb8, KbP2);
// The other suite of the field: the RPO parent, the same statements.
suite!(gl_rpo_p2, GlRpoP2, Gl3, Gl5, GlRpo);
suite!(kb_rpo_p2, KbRpoP2, Kb5, Kb8, KbRpo);
