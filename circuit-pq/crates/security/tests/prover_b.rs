//! Prover B's calculator (`pq_security::prover_b`, `pq_security::prover_b_size`)
//! against prover B itself (`pq-prover-b`) and against prover A's calculator.
//!
//! - `b_shape_maps_to_a_shape`: for every statement and suite, the
//!   calculator's mapping of B's proof shape to the shared calculator's
//!   instance has A's `log2 T` and LogUp counts.
//! - `independent_batching_credited_in_proven_udr`,
//!   `independent_batching_credited_in_conjectured`,
//!   `independent_batching_credited_in_goldilocks_proven_jb`: independent
//!   challenges are charged one linear form on ALI and one count on the
//!   batch term (BCIKS20, ePrint 2020/654, Thm 1.6), the search following.
//! - `independent_batching_charged_as_powers_on_koalabear_proven_jb`: on
//!   DKT26's bound they are charged as the powers (`C` on ALI, `N − 1` on
//!   the batch term).
//! - `b_zk_budget_agrees_with_prover`: over 200 configurations,
//!   `Prepared::new` refuses exactly those whose leakage budget the
//!   calculator marks failing, and the calculator's derived sizes are the
//!   prover's (`ProofShape`).
//! - `b_refusals_agree_with_prover`: every configuration the prover refuses
//!   for another reason, the calculator refuses too.
//! - `fold_schedule_matches_prover`: the calculator's layers, final length
//!   and fold arity come from `pq_prover_b::iopp::fri::fold_schedule`.
//! - `b_zk_terms`: the zero-knowledge terms of spec §12.6.
//! - `tune_fri_confirms`: a tuned configuration composes to 128 bits, one
//!   query fewer does not.
//! - `size_model_within_1_5_percent` (release): the size model against real
//!   PoL proofs on gl-p2 GL³, kb-p2 KB⁵ and kb-p2 KB⁶, 18 configurations, 8
//!   proofs each.

use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{Circuit, CircuitBuilder, Wire};
use pq_primitives::{Dst, GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::StatementId;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::fri::{FriParams, fold_schedule, layers};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::statements::BPol;
use pq_prover_b::{Batching, ConfigError, Fri, Prepared, ProofShape};
use pq_security::prover_b::{self, BTuneTarget, BTuned, Instance, ZkShape};
use pq_security::{
    ALI_LABEL, BATCH_LABEL, Extension, HashConfig, Regime, Report, TuneTarget, prover_b_size,
};

const GATE: StatementId = StatementId::new("logos-pq/test/gate/v1", &[]);
const HASH: StatementId = StatementId::new("logos-pq/test/hash/v1", &[]);

fn ext_of<S: Suite, EF: BExt<S::F>>() -> Extension {
    use p3_field::{BasedVectorSpace, PrimeField64};
    Extension::of(
        <S::F as PrimeField64>::ORDER_U64,
        <EF as BasedVectorSpace<S::F>>::DIMENSION,
    )
    .expect("a known extension")
}

fn salt<S: Suite>() -> usize {
    pq_prover_b::zk::salt_elems::<S::F>()
}

fn params<S: Suite>(batching: Batching, log_blowup: usize, num_queries: usize) -> BParams {
    BParams {
        log_blowup,
        num_queries,
        pow: PowSites::default(),
        batching,
        cap_height: 2,
        salt_elems: salt::<S>(),
    }
}

fn fri(log_arity: usize, log_final_len: usize, input_coset_leaves: bool) -> FriParams {
    FriParams {
        log_arity,
        log_final_len,
        input_coset_leaves,
    }
}

/// The gate circuit: `c = a·b`, `d = c + 5` (a tiny AIR).
fn gate_circuit<S: AirSuite>() -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let a = b.witness();
    let c = b.mul(a, publics[0]);
    let d = b.lin(&[(S::F::ONE, c)], S::F::from_u64(5));
    b.assert_eq(d, publics[1]);
    b.build()
}

/// A hash and a two-level Merkle path (preprocessed columns, the wire and
/// byte buses, periodic columns).
fn hash_circuit<S: AirSuite>() -> Circuit<S> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let root_pub = b.public(d);
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let siblings: Vec<Vec<Wire>> = (0..2)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..2).map(|_| b.witness()).collect();
    b.assert_bool(bits[0]);
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    for (&p, &r) in root_pub.iter().zip(&root.digest) {
        b.assert_eq(p, r);
    }
    b.build()
}

/// The prover's shape of `circuit` under `params` and `fri`.
fn prepared<S, EF>(
    id: StatementId,
    circuit: Circuit<S>,
    params: &BParams,
    fri: FriParams,
) -> Result<Prepared<S, EF, Fri>, ConfigError>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    Prepared::<S, EF, Fri>::new(id, circuit, params.clone(), fri)
}

fn shape_of<S, EF>(id: StatementId, circuit: Circuit<S>) -> ProofShape
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let p = prepared::<S, EF>(
        id,
        circuit,
        &params::<S>(Batching::Powers, 1, 1),
        fri(1, 0, false),
    )
    .expect("the baseline configuration");
    ProofShape::of(&p)
}

fn term(r: &Report, label: &str) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label)
        .unwrap_or_else(|| panic!("no {label} term"))
        .bits
}

// ---------------------------------------------------------------------------
// Batching.

/// A statement's name, ID and circuit.
type Named<S> = (&'static str, StatementId, fn() -> Circuit<S>);

/// Prover B's shape, as the calculator maps it to the shared calculator's
/// [`pq_security::Instance`], against prover A's mapping of the same
/// circuit: one trace of `T = 2·|H|` rows (A's zero-knowledge trace), and
/// the same LogUp counts (interactions, the widest tuple, the row-0
/// tuples, the count weight). The fraction columns are B's own: B groups
/// the fractions by its own degree bound (`LogUpLayout`), so their count
/// may differ from A's; the terms do not read it (B's batch count is
/// `Columns::Batched`), and it is checked against B's layout instead.
fn shape_maps_to_a<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let ext = ext_of::<S, EF>();
    let b = params::<S>(Batching::Powers, 1, 1);
    let f = fri(1, 0, false);
    let circuits: [Named<S>; 3] = [
        ("transfer", StatementId::ZK_TRANSFER, transfer_circuit::<S>),
        ("pol", StatementId::POL, pol_circuit::<S>),
        ("poq", StatementId::POQ, poq_circuit::<S>),
    ];
    for (name, id, circuit) in circuits {
        let at = format!("{} {name}", S::NAME);
        let p = prepared::<S, EF>(id, circuit(), &b, f).expect("configuration");
        let shape = ProofShape::of(&p);
        let inst = Instance::from_shape(&shape);
        let dims = inst.dims(&b, &f, ext).expect("dims");
        let mapped = inst.shape(&dims);
        let a = pq_security::Instance::from_circuit(&circuit(), true);
        assert_eq!(mapped.log_trace, a.log_trace, "{at}: log2 T");
        assert_eq!(mapped.heights, a.heights, "{at}: one height");
        let (bl, al) = (
            mapped.lookups.expect("B's LogUp"),
            a.lookups.expect("A's LogUp"),
        );
        assert_eq!(
            bl.columns,
            p.layout().fractions().len(),
            "{at}: B's fraction columns"
        );
        assert_eq!(bl.interactions, al.interactions, "{at}: interactions");
        assert_eq!(
            bl.max_message_width, al.max_message_width,
            "{at}: widest tuple"
        );
        assert_eq!(
            bl.row0_interactions, al.row0_interactions,
            "{at}: row-0 tuples"
        );
        assert_eq!(bl.count_weight, al.count_weight, "{at}: count weight");
    }
}

#[test]
fn b_shape_maps_to_a_shape() {
    shape_maps_to_a::<GlP2, Gl3>();
    shape_maps_to_a::<GlRpo, Gl5>();
    shape_maps_to_a::<KbP2, Kb5>();
    shape_maps_to_a::<KbRpo, Kb8>();
}

/// Prover B's reports with the powers and with independent challenges, on
/// PoL at a few configurations: `(log_blowup, dims, powers, independent)`.
#[allow(clippy::type_complexity)]
fn batchings<S: AirSuite, EF: BExt<S::F>>() -> Vec<(usize, prover_b::Dims, Vec<Report>, Vec<Report>)>
where
    S::F: TwoAdicField + Ord,
{
    let ext = ext_of::<S, EF>();
    let hash = HashConfig::of_suite::<S>();
    let inst = Instance::from_shape(&shape_of::<S, EF>(StatementId::POL, pol_circuit::<S>()));
    [(1, 100, 1), (3, 40, 3)]
        .into_iter()
        .map(|(lb, q, arity)| {
            let f = fri(arity, 2, false);
            let powers = params::<S>(Batching::Powers, lb, q);
            let independent = params::<S>(Batching::Independent, lb, q);
            let dims = inst.dims(&powers, &f, ext).expect("dims");
            let rp = prover_b::assess_fri(&inst, &powers, &f, ext, &hash).expect("powers");
            let ri =
                prover_b::assess_fri(&inst, &independent, &f, ext, &hash).expect("independent");
            (lb, dims, rp, ri)
        })
        .collect()
}

/// The report of `regime` in `reports`.
fn of(reports: &[Report], regime: Regime) -> &Report {
    reports
        .iter()
        .find(|r| r.regime == regime)
        .expect("a report per regime")
}

/// In unique decoding and the conjectured regime (list size 1), independent
/// challenges gain exactly `log2 C` on ALI (one uniform linear form) and
/// `log2(N − 1)` on the batch term (one count: BCIKS20, ePrint 2020/654,
/// Thm 1.6, correlated agreement over affine spaces at Thm 1.2's ε); every
/// other term is the powers'.
fn credited_at_list_size_1<S: AirSuite, EF: BExt<S::F>>(regime: Regime)
where
    S::F: TwoAdicField + Ord,
{
    let inst = Instance::from_shape(&shape_of::<S, EF>(StatementId::POL, pol_circuit::<S>()));
    let bits = ext_of::<S, EF>().modulus_bits() as f64;
    for (lb, dims, rp, ri) in batchings::<S, EF>() {
        let (p, i) = (of(&rp, regime), of(&ri, regime));
        let at = format!("{} {regime:?} lb{lb}", S::NAME);
        assert!((term(i, ALI_LABEL) - bits).abs() < 1e-9, "{at}: ALI");
        assert!(
            (term(i, BATCH_LABEL) - (bits - dims.log_lde as f64)).abs() < 1e-9,
            "{at}: batch, one count"
        );
        let c = inst.n_constraints as f64;
        let n = dims.n_batched as f64;
        assert!(
            (term(i, ALI_LABEL) - term(p, ALI_LABEL) - c.log2()).abs() < 1e-9,
            "{at}: ALI gains log2 C"
        );
        assert!(
            (term(i, BATCH_LABEL) - term(p, BATCH_LABEL) - (n - 1.0).log2()).abs() < 1e-9,
            "{at}: batch gains log2(N − 1)"
        );
        for (s, t) in p.terms.iter().zip(&i.terms) {
            if s.label != BATCH_LABEL && s.label != ALI_LABEL {
                assert!((s.bits - t.bits).abs() < 1e-12, "{at}: {}", s.label);
            }
        }
    }
}

/// The search takes the credit: with independent challenges it never needs
/// more queries or proof-of-work work than with the powers in a credited
/// regime, and finds the same configuration where none is credited.
fn search_follows_the_charge<S: AirSuite, EF: BExt<S::F>>(regime: Regime, credited: bool)
where
    S::F: TwoAdicField + Ord,
{
    let ext = ext_of::<S, EF>();
    let hash = HashConfig::of_suite::<S>();
    let inst = Instance::from_shape(&shape_of::<S, EF>(StatementId::POL, pol_circuit::<S>()));
    let zk = ZkShape {
        salt_elems: salt::<S>(),
    };
    let mut target = b_target(regime, 3, 3, 3);
    let i = prover_b::tune_fri(&inst, &target, ext, &hash, &zk).expect("tune");
    target.batching = Batching::Powers;
    let p = prover_b::tune_fri(&inst, &target, ext, &hash, &zk).expect("tune");
    match (i, p) {
        (BTuned::Feasible { params: a, .. }, BTuned::Feasible { params: b, .. }) => {
            let work = |x: &BParams| {
                let rounds = fold_schedule(inst.log_degree(), 3, 3).len();
                prover_b::grinding(&x.pow).work(rounds, true)
            };
            if credited {
                assert!(a.num_queries <= b.num_queries, "{} {regime:?}", S::NAME);
                assert!(work(&a) <= work(&b), "{} {regime:?}", S::NAME);
            } else {
                assert_eq!(
                    (a.num_queries, a.pow),
                    (b.num_queries, b.pow),
                    "{} {regime:?}",
                    S::NAME
                );
            }
        }
        (a, b) => panic!("{} {regime:?}: {a:?} vs {b:?}", S::NAME),
    }
}

#[test]
fn independent_batching_credited_in_proven_udr() {
    credited_at_list_size_1::<GlP2, Gl3>(Regime::ProvenUdr);
    credited_at_list_size_1::<GlRpo, Gl5>(Regime::ProvenUdr);
    credited_at_list_size_1::<KbP2, Kb5>(Regime::ProvenUdr);
    credited_at_list_size_1::<KbRpo, Kb8>(Regime::ProvenUdr);
    search_follows_the_charge::<GlP2, Gl3>(Regime::ProvenUdr, true);
    search_follows_the_charge::<KbP2, Kb5>(Regime::ProvenUdr, true);
}

#[test]
fn independent_batching_credited_in_conjectured() {
    credited_at_list_size_1::<GlP2, Gl3>(Regime::Conjectured);
    credited_at_list_size_1::<GlRpo, Gl5>(Regime::Conjectured);
    credited_at_list_size_1::<KbP2, Kb5>(Regime::Conjectured);
    credited_at_list_size_1::<KbRpo, Kb8>(Regime::Conjectured);
    search_follows_the_charge::<GlP2, Gl3>(Regime::Conjectured, true);
    search_follows_the_charge::<KbP2, Kb5>(Regime::Conjectured, true);
}

/// Goldilocks' proven-JB (BCIKS20's Johnson bound): at the report's own
/// multiplicity `m`, independent challenges are charged ALI `L/|F|` with
/// `L = (m + ½)/√ρ`, and the batch one count `BC/|F|`,
/// `BC = (m + ½)^7·|K|²/(3ρ^{3/2})` (Thm 1.6 at Thm 1.2's Johnson ε);
/// the level is never below the powers'.
fn credited_on_goldilocks_jb<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let bits = ext_of::<S, EF>().modulus_bits() as f64;
    for (lb, dims, rp, ri) in batchings::<S, EF>() {
        let (p, i) = (of(&rp, Regime::ProvenJb), of(&ri, Regime::ProvenJb));
        let at = format!("{} proven-JB lb{lb}", S::NAME);
        assert_eq!(
            i.jb_bound,
            Some(pq_security::JbBound::Bciks20Curves),
            "{at}"
        );
        let m = i.m.expect("a multiplicity") as f64;
        let list = (m + 0.5).log2() + lb as f64 / 2.0;
        assert!(
            (term(i, ALI_LABEL) - (bits - list)).abs() < 1e-9,
            "{at}: ALI"
        );
        let bc = 7.0 * (m + 0.5).log2() + 2.0 * dims.log_lde as f64 - 3f64.log2() + 1.5 * lb as f64;
        assert!(
            (term(i, BATCH_LABEL) - (bits - bc).max(0.0)).abs() < 1e-9,
            "{at}: batch, one count"
        );
        assert!(i.algebraic_bits >= p.algebraic_bits, "{at}");
    }
}

#[test]
fn independent_batching_credited_in_goldilocks_proven_jb() {
    credited_on_goldilocks_jb::<GlP2, Gl3>();
    credited_on_goldilocks_jb::<GlRpo, Gl5>();
    search_follows_the_charge::<GlP2, Gl3>(Regime::ProvenJb, true);
    search_follows_the_charge::<GlRpo, Gl5>(Regime::ProvenJb, true);
}

/// KoalaBear's proven-JB (DKT26's line count, which covers lines and curves
/// only): independent challenges are charged as the powers (`C` on ALI,
/// `N − 1` counts on the batch term). The BCIKS20 level reported next to it
/// is on BCIKS20's bound, where the credit applies.
fn as_powers_on_koalabear_jb<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for (lb, _, rp, ri) in batchings::<S, EF>() {
        let (p, i) = (of(&rp, Regime::ProvenJb), of(&ri, Regime::ProvenJb));
        let at = format!("{} proven-JB lb{lb}", S::NAME);
        assert_eq!(
            i.jb_bound,
            Some(pq_security::JbBound::Dkt26CurveExtension),
            "{at}"
        );
        assert_eq!(p.m, i.m, "{at}");
        assert_eq!(p.terms, i.terms, "{at}: charged as the powers");
        assert_eq!(p.composed_bits, i.composed_bits, "{at}");
        assert!(
            i.bciks20_bits.expect("BCIKS20's level") >= p.bciks20_bits.expect("BCIKS20's level"),
            "{at}: BCIKS20 credited"
        );
    }
}

#[test]
fn independent_batching_charged_as_powers_on_koalabear_proven_jb() {
    as_powers_on_koalabear_jb::<KbP2, Kb5>();
    as_powers_on_koalabear_jb::<KbRpo, Kb8>();
    search_follows_the_charge::<KbP2, Kb5>(Regime::ProvenJb, false);
    search_follows_the_charge::<KbRpo, Kb8>(Regime::ProvenJb, false);
}

// ---------------------------------------------------------------------------
// The prover's refusals and derived sizes.

/// The prover's verdict on a configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Accepted,
    Budget,
    Salt,
    Other,
}

fn prover_verdict<S, EF>(
    id: StatementId,
    circuit: Circuit<S>,
    b: &BParams,
    f: FriParams,
) -> (Verdict, Option<ProofShape>)
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    match prepared::<S, EF>(id, circuit, b, f) {
        Ok(p) => (Verdict::Accepted, Some(ProofShape::of(&p))),
        Err(ConfigError::LeakageBudget { .. }) => (Verdict::Budget, None),
        Err(ConfigError::Salt { .. }) => (Verdict::Salt, None),
        Err(_) => (Verdict::Other, None),
    }
}

fn calculator_verdict(inst: &Instance, b: &BParams, f: &FriParams, ext: Extension) -> Verdict {
    match prover_b::zk_terms(inst, b, f, ext) {
        Err(_) => Verdict::Other,
        Ok(z) if !z.budget_ok => Verdict::Budget,
        Ok(z) if !z.salts_ok => Verdict::Salt,
        Ok(_) => Verdict::Accepted,
    }
}

/// The calculator's derived sizes equal the prover's.
fn same_dims(inst: &Instance, b: &BParams, f: &FriParams, ext: Extension, shape: &ProofShape) {
    let d = inst.dims(b, f, ext).expect("dims");
    assert_eq!(d.log_degree, shape.log_degree);
    assert_eq!(d.log_lde, shape.log_committed);
    assert_eq!(d.arity, shape.input_leaf_arity);
    assert_eq!(d.revealed, shape.revealed_functionals);
    assert_eq!(d.trace_mask, shape.trace_mask);
    assert_eq!(d.quotient_mask, shape.quotient_mask);
    assert_eq!(d.chunk_span, shape.chunk_span);
    assert_eq!(d.chunks, shape.quotient_chunks);
    assert_eq!(d.n_batched, shape.n_batched);
    assert_eq!(d.private_leaves, shape.private_leaves);
    assert_eq!(
        Instance::from_shape(shape),
        *inst,
        "the instance is the configuration's"
    );
}

fn budget_grid<S, EF>(id: StatementId, circuit: fn() -> Circuit<S>, seen: &mut [usize; 4]) -> usize
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let inst = Instance::from_shape(&shape_of::<S, EF>(id, circuit()));
    let h = 1usize << inst.log_h;
    let mut count = 0;
    for (log_arity, coset) in [(1, false), (2, true), (3, true), (1, true), (2, false)] {
        let a = if coset { 1usize << log_arity } else { 1 };
        // The largest query count within the budget 2·(k + q·a) ≤ |H|.
        let q_max = (h / 2 - ext.degree) / a;
        for offset in [-2i64, -1, 0, 1, 3] {
            let q = (q_max as i64 + offset).max(1) as usize;
            let batching = if offset % 2 == 0 {
                Batching::Powers
            } else {
                Batching::Independent
            };
            let b = params::<S>(batching, 1 + (count % 2), q);
            let f = fri(log_arity, count % 3, coset);
            let (want, shape) = prover_verdict::<S, EF>(id, circuit(), &b, f);
            let got = calculator_verdict(&inst, &b, &f, ext);
            assert_eq!(
                got,
                want,
                "{} k={} |H|={h} q={q} a={a}: calculator {got:?}, prover {want:?}",
                S::NAME,
                ext.degree
            );
            if let Some(shape) = shape {
                same_dims(&inst, &b, &f, ext, &shape);
            }
            seen[want as usize] += 1;
            count += 1;
        }
    }
    count
}

#[test]
fn b_zk_budget_agrees_with_prover() {
    let mut seen = [0usize; 4];
    let mut n = 0;
    n += budget_grid::<GlP2, Gl3>(GATE, gate_circuit::<GlP2>, &mut seen);
    n += budget_grid::<GlP2, Gl5>(HASH, hash_circuit::<GlP2>, &mut seen);
    n += budget_grid::<GlRpo, Gl3>(HASH, hash_circuit::<GlRpo>, &mut seen);
    n += budget_grid::<GlRpo, Gl5>(GATE, gate_circuit::<GlRpo>, &mut seen);
    n += budget_grid::<KbP2, Kb5>(GATE, gate_circuit::<KbP2>, &mut seen);
    n += budget_grid::<KbP2, Kb8>(HASH, hash_circuit::<KbP2>, &mut seen);
    n += budget_grid::<KbRpo, Kb5>(HASH, hash_circuit::<KbRpo>, &mut seen);
    n += budget_grid::<KbRpo, Kb8>(GATE, gate_circuit::<KbRpo>, &mut seen);
    assert_eq!(n, 200);
    assert!(seen[Verdict::Accepted as usize] >= 50, "{seen:?}");
    assert!(seen[Verdict::Budget as usize] >= 50, "{seen:?}");
}

fn refusals<S, EF>()
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let inst = Instance::from_shape(&shape_of::<S, EF>(HASH, hash_circuit::<S>()));
    let base = params::<S>(Batching::Powers, 1, 4);
    let lt = inst.log_degree();
    let cap = pq_prover_b::zk::max_pow_bits::<S::F>();
    let with = |change: &dyn Fn(&mut BParams)| {
        let mut b = base.clone();
        change(&mut b);
        b
    };
    let two_adicity = S::F::TWO_ADICITY;
    let cases: Vec<(&str, BParams, FriParams)> = vec![
        ("baseline", base.clone(), fri(1, 0, false)),
        ("log_arity 0", base.clone(), fri(0, 0, false)),
        (
            "arity above the degree",
            base.clone(),
            fri(lt + 1, 0, false),
        ),
        ("arity at the degree", base.clone(), fri(lt, 0, false)),
        (
            "final length at the degree",
            base.clone(),
            fri(1, lt, false),
        ),
        ("final length below", base.clone(), fri(2, lt - 1, false)),
        ("partial coset fold", base.clone(), fri(3, lt - 2, true)),
        ("full coset fold", base.clone(), fri(2, lt - 2, true)),
        ("blowup 0", with(&|b| b.log_blowup = 0), fri(1, 0, false)),
        ("no query", with(&|b| b.num_queries = 0), fri(1, 0, false)),
        ("no salt", with(&|b| b.salt_elems = 0), fri(1, 0, false)),
        ("short salt", with(&|b| b.salt_elems = 1), fri(1, 0, false)),
        (
            "pow at the cap",
            with(&|b| b.pow.ood = cap),
            fri(1, 0, false),
        ),
        (
            "lookup pow above",
            with(&|b| b.pow.lookup = cap + 1),
            fri(1, 0, false),
        ),
        (
            "ood pow above",
            with(&|b| b.pow.ood = cap + 1),
            fri(1, 0, false),
        ),
        (
            "batch pow above",
            with(&|b| b.pow.batch = cap + 1),
            fri(1, 0, false),
        ),
        (
            "commit pow above",
            with(&|b| b.pow.commit = cap + 1),
            fri(1, 0, false),
        ),
        (
            "query pow above",
            with(&|b| b.pow.query = cap + 1),
            fri(1, 0, false),
        ),
        (
            "LDE beyond the two-adicity",
            with(&|b| b.log_blowup = two_adicity - lt + 1),
            fri(1, 0, false),
        ),
        (
            "cap above the tree",
            with(&|b| b.cap_height = 40),
            fri(1, 0, false),
        ),
        (
            // `num_queries·a` = 2^65 saturates; `2·(k + n_D)` must not wrap.
            "queries overflowing the budget",
            with(&|b| b.num_queries = 1 << 61),
            fri(4, 0, true),
        ),
    ];
    for (what, b, f) in cases {
        let (want, _) = prover_verdict::<S, EF>(HASH, hash_circuit::<S>(), &b, f);
        let got = calculator_verdict(&inst, &b, &f, ext);
        assert_eq!(got, want, "{} k={}: {what}", S::NAME, ext.degree);
        let hash = HashConfig::of_suite::<S>();
        assert_eq!(
            prover_b::assess_fri(&inst, &b, &f, ext, &hash).is_err(),
            want == Verdict::Other,
            "{} {what}: assess_fri",
            S::NAME
        );
    }
}

#[test]
fn b_refusals_agree_with_prover() {
    refusals::<GlP2, Gl3>();
    refusals::<GlRpo, Gl5>();
    refusals::<KbP2, Kb5>();
    refusals::<KbRpo, Kb8>();
    // Prover B takes GL³, GL⁵, KB⁵, KB⁶ and KB⁸ only.
    let inst = Instance::from_shape(&shape_of::<GlP2, Gl3>(GATE, gate_circuit::<GlP2>()));
    let b = params::<GlP2>(Batching::Powers, 1, 4);
    for ext in [Extension::GL2, Extension::KB4] {
        assert!(prover_b::zk_terms(&inst, &b, &fri(1, 0, false), ext).is_err());
    }
}

// ---------------------------------------------------------------------------
// The fold schedule.

fn schedule_matches<S, EF>()
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let shape = shape_of::<S, EF>(HASH, hash_circuit::<S>());
    let inst = Instance::from_shape(&shape);
    for lb in [1, 3] {
        for log_arity in 1..=4 {
            for lf in [0, 2, 5] {
                for coset in [false, true] {
                    let b = params::<S>(Batching::Independent, lb, 8);
                    let f = fri(log_arity, lf, coset);
                    let (verdict, shape) =
                        prover_verdict::<S, EF>(HASH, hash_circuit::<S>(), &b, f);
                    assert_eq!(calculator_verdict(&inst, &b, &f, ext), verdict);
                    let Some(shape) = shape else {
                        continue;
                    };
                    let d = inst.dims(&b, &f, ext).expect("dims");
                    // The input of FRI: f on K, degree below T.
                    assert_eq!(d.log_lde, shape.log_committed);
                    assert_eq!(d.log_degree, shape.log_degree);
                    let schedule = fold_schedule(shape.log_degree, log_arity, lf);
                    assert_eq!(
                        d.layers,
                        layers(shape.log_committed, shape.log_degree, &f),
                        "the prover's layers"
                    );
                    assert_eq!(
                        d.layers.iter().map(|l| l.log_arity).collect::<Vec<_>>(),
                        schedule
                    );
                    // The final polynomial: 2^lf coefficients on the last layer.
                    let sum: usize = schedule.iter().sum();
                    assert_eq!(shape.log_degree - sum, lf);
                    // The fold term is charged at the largest fold.
                    let fs = prover_b::fri_shape(&b, &f, shape.log_degree);
                    assert_eq!(fs.log_folding_factor, *schedule.iter().max().unwrap());
                    assert_eq!(fs.log_final_poly_len, lf);
                    assert_eq!(fs.log_blowup, lb);
                }
            }
        }
    }
}

#[test]
fn fold_schedule_matches_prover() {
    schedule_matches::<GlP2, Gl3>();
    schedule_matches::<KbRpo, Kb5>();
}

// ---------------------------------------------------------------------------
// Zero knowledge.

#[test]
fn b_zk_terms() {
    type S = KbP2;
    let ext = Extension::KB5;
    let shape = shape_of::<S, Kb5>(StatementId::POL, pol_circuit::<S>());
    let inst = Instance::from_shape(&shape);
    let b = params::<S>(Batching::Independent, 2, 30);
    let f = fri(3, 2, true);
    let p = prepared::<S, Kb5>(StatementId::POL, pol_circuit::<S>(), &b, f).expect("accepted");
    let shape = ProofShape::of(&p);
    let z = prover_b::zk_terms(&inst, &b, &f, ext).expect("terms");
    assert_eq!(
        z.chacha12_keys, 0,
        "no ChaCha12 key inside a PCS (spec §12.5)"
    );
    assert!(z.retry_mitigated);
    assert_eq!(
        z.alpha_subfield,
        f64::INFINITY,
        "a genuine extension randomizer"
    );
    assert_eq!(
        z.hvzk,
        f64::INFINITY,
        "within the budget, HAK masks perfectly"
    );
    assert!(z.budget_ok && z.salts_ok && z.passes_128, "{z:?}");
    // L: every private leaf, FRI's layers included.
    assert_eq!(z.log2_leaves, (shape.private_leaves as f64).log2());
    assert_eq!(z.salt_bits, (5.0 * (0x7f00_0001u64 as f64).log2()).floor());
    // ζ ∈ H′ ∪ K: (T + |K|)/|EF| on the floored field size.
    let t = (shape.log_degree as f64).exp2();
    let k = (shape.log_committed as f64).exp2();
    assert!((z.zeta_domain - (ext.modulus_bits() as f64 - (t + k).log2())).abs() < 1e-9);
    // LogUp's zero fingerprint: |H|·max(Σ w_i, I)/|EF|.
    let l = shape.logup.as_ref().expect("PoL has bus interactions");
    let w = (l.count_weight as f64).max(l.interactions as f64);
    let want = ext.exact_bits() - shape.log_h as f64 - w.log2();
    assert!((z.logup_zero_denominator - want).abs() < 1e-9);
    // The abort: both restart events, eight times.
    let bad = -((-z.zeta_domain).exp2() + (-want).exp2()).log2();
    assert!((z.abort - 8.0 * bad).abs() < 1e-6);
    // The total: salts, abort and LogUp.
    let total =
        -((-z.salts).exp2() + (-z.abort).exp2() + (-z.logup_zero_denominator).exp2()).log2();
    assert!((z.total - total).abs() < 1e-9);
}

// ---------------------------------------------------------------------------
// Tuning.

fn b_target(regime: Regime, lb: usize, log_arity: usize, lf: usize) -> BTuneTarget {
    BTuneTarget {
        base: TuneTarget {
            regime,
            log_blowup: lb,
            log_folding_factor: log_arity,
            log_final_poly_len: lf,
            cap_height: 2,
            query_pow: 16,
            max_grinding: 16,
        },
        batching: Batching::Independent,
        coset_leaves: false,
    }
}

fn tunes<S, EF>()
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let hash = HashConfig::of_suite::<S>();
    let inst = Instance::from_shape(&shape_of::<S, EF>(StatementId::POL, pol_circuit::<S>()));
    let zk = ZkShape {
        salt_elems: salt::<S>(),
    };
    for regime in Regime::ALL {
        let target = b_target(regime, 3, 3, 3);
        let BTuned::Feasible {
            params,
            fri,
            report,
        } = prover_b::tune_fri(&inst, &target, ext, &hash, &zk).expect("tune")
        else {
            panic!("{} {regime:?}: infeasible", S::NAME);
        };
        assert!(report.passes_128 && report.zk.passes_128, "{report:?}");
        assert_eq!(params.pow.query, 16);
        assert!(prover_b::grinding(&params.pow).max() <= 16);
        let again = prover_b::assess_fri(&inst, &params, &fri, ext, &hash).expect("assess");
        let r = again.iter().find(|r| r.regime == regime).unwrap();
        assert_eq!(r.composed_bits, report.composed_bits);
        let fewer = BParams {
            num_queries: params.num_queries - 1,
            ..params.clone()
        };
        let worse = prover_b::assess_fri(&inst, &fewer, &fri, ext, &hash).expect("assess");
        assert!(
            !worse
                .iter()
                .find(|r| r.regime == regime)
                .unwrap()
                .passes_128,
            "{} {regime:?}: one query fewer still passes",
            S::NAME
        );
        // The prover takes it.
        prepared::<S, EF>(StatementId::POL, pol_circuit::<S>(), &params, fri)
            .expect("the prover accepts the tuned configuration");
    }
    // Proven-UDR at rate 1/2 needs about 270 queries: with coset leaves of
    // 16 points they open more input points than PoL's masks cover.
    let mut wide = b_target(Regime::ProvenUdr, 1, 4, 0);
    wide.coset_leaves = true;
    match prover_b::tune_fri(&inst, &wide, ext, &hash, &zk).expect("tune") {
        BTuned::Infeasible { reason } => assert!(reason.contains("leakage budget"), "{reason}"),
        BTuned::Feasible { params, .. } => panic!("feasible at {} queries", params.num_queries),
    }
}

#[test]
fn tune_fri_confirms() {
    tunes::<GlP2, Gl3>();
    tunes::<KbP2, Kb5>();
    tunes::<KbP2, Kb6>();
    tunes::<KbRpo, Kb6>();
}

// ---------------------------------------------------------------------------
// The size model against real proofs.

fn measure<S, EF>(b: &BParams, f: FriParams) -> (f64, f64, usize, usize)
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let hash = HashConfig::of_suite::<S>();
    let pol = BPol::<S, EF>::new(b.clone(), f).expect("configuration");
    let inst = Instance::from_shape(&ProofShape::of(pol.prepared()));
    let model = prover_b_size::size(&inst, b, &f, ext, &hash)
        .expect("size")
        .total();
    let (_, public, witness) = mutations::pol::instance::<S>(1);
    let lens: Vec<usize> = (0..8)
        .map(|_| pol.prove(&public, &witness).expect("proof").0.len())
        .collect();
    let mean = lens.iter().sum::<usize>() as f64 / lens.len() as f64;
    (
        model,
        mean,
        *lens.iter().min().unwrap(),
        *lens.iter().max().unwrap(),
    )
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves PoL 144 times")]
fn size_model_within_1_5_percent() {
    println!(
        "{:<8} {:>5} {:>4} {:>5} {:>10} {:>10} {:>8} {:>8} {:>7}",
        "suite", "arity", "cap", "coset", "model", "mean", "min", "max", "err %"
    );
    let mut worst = 0f64;
    for (field, log_arity) in [0, 1, 2]
        .into_iter()
        .flat_map(|f| [1, 3, 4].map(|a| (f, a)))
    {
        for (cap, coset) in [(0, false), (2, true)] {
            let f = fri(log_arity, 2, coset);
            let (name, (model, mean, min, max)) = if field == 0 {
                let mut b = params::<GlP2>(Batching::Independent, 2, 30);
                b.cap_height = cap;
                ("gl-p2", measure::<GlP2, Gl3>(&b, f))
            } else {
                let mut b = params::<KbP2>(Batching::Independent, 2, 30);
                b.cap_height = cap;
                if field == 1 {
                    ("kb-p2 k5", measure::<KbP2, Kb5>(&b, f))
                } else {
                    ("kb-p2 k6", measure::<KbP2, Kb6>(&b, f))
                }
            };
            let err = 100.0 * (model - mean) / mean;
            println!(
                "{name:<8} {:>5} {cap:>4} {coset:>5} {model:>10.0} {mean:>10.1} {min:>8} {max:>8} \
                 {err:>7.3}",
                1 << log_arity
            );
            worst = worst.max(err.abs());
        }
    }
    assert!(worst <= 1.5, "worst model error {worst:.3} %");
}
