//! The six-prover cross-check (design §Verification): prover A
//! (`pq-prover`, and the circuit it proves), prover A2 (`pq-prover-a2`),
//! prover B (`pq-prover-b`) with each of its candidates, FRI, STIR and WHIR,
//! and prover C (`pq-prover-c`) accept the same witnesses and reject the
//! same mutations, on the six suites.
//!
//! - `honest_vectors_agree_and_proofs_not_interchangeable`: the committed
//!   test vectors (`vectors/<suite>`: ZKTransfer, PoL, PoQ in its three
//!   roles) prove and verify under A's, A2's, B-FRI's, B-STIR's, B-WHIR's
//!   and C's zero-knowledge provers, with the vectors' outputs; one exchange
//!   per statement: every prover's proof given to every other prover's
//!   verifier (A's as its `postcard` bytes, the others' decoded as A's proof
//!   by A) is rejected, never with a panic (spec §2.6 N6). Each prover has an
//!   encoding of its own, so such a proof may be refused when it is decoded,
//!   before the transcript's binding is tested: the test prints which check
//!   refused it. The B candidates' proofs given to one another on every
//!   statement are also `whir_and_other_proofs_do_not_cross`
//!   (`pq-prover-b`'s `tests/negative.rs`).
//! - `inventory_verdicts_agree`: the circuit's mutation inventory
//!   (`pq_circuit::mutations::inventory`: Link, Hold, byte-range, the
//!   single-wire sweeps, the statement negatives, with their honest
//!   controls). A's verdict is the circuit's own check (`Circuit::check`,
//!   which A's prover runs before proving and whose constraints and buses
//!   A's verifier enforces), and on every case but the rejected sweep cells
//!   A's trace path too: Plonky3's proof of the trace under the Keccak test
//!   configuration, unchecked (`Circuit::prove_trace`), then A's verifier;
//!   a panic of A's prover fails the test. A2's, B-FRI's, B-STIR's and
//!   B-WHIR's verdicts are each prover's verifier on its proof of the same
//!   trace, unchecked (`A2Config::prove_trace`, `Prepared::prove_trace`,
//!   which must return a proof: an error is a prover fault and fails the
//!   test). The verdicts must be equal on every case, accepted ones included
//!   (a sweep cell off the bus may be changed honestly). In the statements'
//!   sweeps A's check runs on every cell and A2 and B prove every cell the
//!   check accepts and a fixed-seed random sample of about one rejected cell
//!   in 32 (not a stride, which could alias with a gadget's wire period),
//!   each candidate the same cells; debug builds run Link, Hold, byte-range
//!   and the path circuit's sweep only.
//! - `inventory_verdicts_agree_full_sweep` (ignored, release): the same
//!   with every sweep cell.
//! - `b_inventory_verdicts_agree_on_kb6`: B's three candidates over KB⁶,
//!   which is prover B's alone, on the kb-p2 inventory, with the verdicts of
//!   `inventory_verdicts_agree`.
//! - `b_inventory_verdicts_agree_on_kb6_full_sweep` (ignored, release): the
//!   same with every sweep cell.
//! - `c_inventory_verdicts_agree`: C's verdict, its verifier's on its proof
//!   of the case's assignment, unchecked (`CConfig::prove_unchecked`), is the
//!   circuit's own check on every case of the inventory that is public
//!   values, witness values and replaced wires, and on an honest control. It
//!   refuses each time at the base case, where a false statement ends. The
//!   other cases edit the trace, which C does not have: the sweeps, Link and
//!   Hold among them. No case is left to a full sweep; debug builds run the
//!   control and the byte-range cases only.
//! - `c_proofs_do_not_cross_extensions`: a proof of C over one extension
//!   given to C's verifier over another of the same field is rejected.
//! - `mixed_suite_proofs_do_not_cross`: a PoL proof under a mixed suite
//!   (`gl-rpo-p2`, `kb-rpo-p2`) given to the same prover's verifier under
//!   its RPO parent (`gl-rpo`, `kb-rpo`), and the other way round, is
//!   rejected, never with a panic, for A, A2, B-FRI, B-STIR and B-WHIR; the
//!   two suites share the statement, its vectors and the encoding, so each
//!   proof must decode and be refused by a check on its content. C's proofs
//!   under another suite are in `pq-prover-c`'s `tests/prove.rs`
//!   (`another_binding_is_rejected`).
//!
//! Every test but those on KB⁶ (kb-p2 alone) and on C's extensions (gl-p2 and
//! kb-p2) runs on the six suites; the mixed suites read their parent's
//! vectors.

use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations::{
    Case, CircuitRef, Mutation, Verdict, inventory, path_circuit, path_io, path_witness,
    range_circuit,
};
use pq_circuit::statements::encoding::{
    PublicEncodingError, pol_public_values, pol_witness, poq_public_values, poq_witness,
    transfer_public_values, transfer_witness,
};
use pq_circuit::statements::pol::{PolVerifyError, pol_circuit};
use pq_circuit::statements::poq::{PoqVerifyError, poq_circuit};
use pq_circuit::statements::transfer::{TransferVerifyError, transfer_circuit};
use pq_circuit::{Circuit, R1cs, TestConfigSuite, VerifyError as AVerifyError, test_config};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite, path_root};
use pq_prover::statements::{ZkPol, ZkPoq, ZkTransfer};
use pq_prover::{StatementId, ZkParams};
use pq_prover_a2::{A2Key, A2Params, GlA2Config, KbA2Config, VerifyError};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::iopp::stir::{self, Stir, StirParams};
use pq_prover_b::iopp::whir::{self, Whir, WhirParams};
use pq_prover_b::stark::{BParams, PowSites, Prepared};
use pq_prover_b::{BPol, BPoq, BTransfer, Batching, Fri, ProofShape, StatementVerifyError};
use pq_prover_c::{
    CConfig, CParams, VerifyError as CVerifyError, config::PowSites as CPowSites, iopp,
};
use pq_security::prover_c::{self as c_calculator, CPow, CShape};
use pq_security::{BaseField, Extension, Grinding, HashConfig};
use pq_statements::vectors::{PolCase, PoqCase, TransferCase, read_vectors};
use rayon::prelude::*;

/// The statement ID A2 and B prove inventory traces under: none of the
/// statements' (a case's circuit may be a test circuit), no byte input.
const CROSS: StatementId = StatementId::new("logos-pq/test/cross/v1", &[]);

/// B's configuration of the cross-check: blowup 2, 8 queries, no proof of
/// work, binary folds to 8 coefficients, the root as the cap. Not a secure
/// configuration: a trace that does not satisfy the AIR is rejected at the
/// out-of-domain check, whatever the queries.
fn b_params<S: Suite>() -> (BParams, FriParams) {
    (
        BParams {
            log_blowup: 1,
            num_queries: 8,
            pow: PowSites::default(),
            batching: Batching::Powers,
            cap_height: 0,
            salt_elems: pq_prover_b::zk::salt_elems::<S::F>(),
        },
        FriParams {
            log_arity: 1,
            log_final_len: 3,
            input_coset_leaves: false,
        },
    )
}

/// B-STIR's parameters of the cross-check for the tested degree
/// `2^log_degree`, with `b`'s blowup and `t_0`: a first fold of 2, later
/// folds of 4 to 8 coefficients, one out-of-domain sample, `t_i = min(t,
/// d_{i+1} − 2)` (spec §12.8: `t_i + s < d_{i+1}`) and `t_M = t`, `t` =
/// `b.num_queries`. Not a secure configuration either.
fn stir_params(b: &BParams, log_degree: usize) -> StirParams {
    let t = b.num_queries;
    let mut p = StirParams {
        log_first_folding: 1,
        log_folding: 2,
        log_final_len: 3,
        ood_samples: 1,
        round_queries: Vec::new(),
    };
    let rounds = stir::rounds(log_degree + b.log_blowup, log_degree, &p);
    p.round_queries = rounds
        .iter()
        .skip(2)
        .map(|r| t.min((1 << r.log_degree) - 2))
        .chain([t])
        .collect();
    p
}

/// B-STIR's parameters for the circuit of B-FRI's `prepared` (its tested
/// degree), with the same `BParams`.
fn stir_like<S: AirSuite, EF: BExt<S::F>, I: Iopp<S, EF>>(
    prepared: &Prepared<S, EF, I>,
    b: &BParams,
) -> StirParams
where
    S::F: TwoAdicField + Ord,
{
    stir_params(b, ProofShape::of(prepared).log_degree)
}

/// B-WHIR's parameters of the cross-check for the tested degree
/// `2^log_degree`, with `b`'s blowup and `t_0 = b.num_queries`: a first fold
/// of 2, later folds of 4 to 8 coefficients, one out-of-domain sample,
/// `t_{i−1} = min(t, 2^{m_i} − 2)` in the rounds that commit (fewer
/// constraints than coefficients, which §12.9 allows but does not require)
/// and `t_{M−1} = t`, `t` = `b.num_queries`. Not a secure configuration
/// either.
fn whir_params(b: &BParams, log_degree: usize) -> WhirParams {
    let t = b.num_queries;
    let mut p = WhirParams {
        log_first_folding: 1,
        log_folding: 2,
        log_final_len: 3,
        ood_samples: 1,
        round_queries: Vec::new(),
    };
    let rounds = whir::rounds(log_degree + b.log_blowup, log_degree, &p);
    p.round_queries = rounds
        .iter()
        .skip(1)
        .map(|r| t.min((1 << r.log_degree) - 2))
        .chain([t])
        .collect();
    p
}

/// B-WHIR's parameters for the circuit of B-FRI's `prepared`, with the
/// same `BParams`.
fn whir_like<S: AirSuite, EF: BExt<S::F>, I: Iopp<S, EF>>(
    prepared: &Prepared<S, EF, I>,
    b: &BParams,
) -> WhirParams
where
    S::F: TwoAdicField + Ord,
{
    whir_params(b, ProofShape::of(prepared).log_degree)
}

/// A2's configuration of the cross-check: blowup 2, `num_queries` queries,
/// no proof of work, binary folds to 8 coefficients, cap height
/// `cap_height`, over the field's first extension. Not a secure
/// configuration either.
fn a2_params<S: AirSuite>(num_queries: usize, cap_height: usize) -> A2Params {
    A2Params {
        ext: match HashConfig::of_suite::<S>().field {
            BaseField::Goldilocks => Extension::GL3,
            BaseField::KoalaBear => Extension::KB5,
        },
        log_blowup: 1,
        num_queries,
        grinding: Grinding::NONE,
        log_arity: 1,
        log_final_len: 3,
        cap_height,
        salt_elems: pq_prover::salt_elems::<S>(),
    }
}

/// C's configuration of the cross-check: blowup 2, 8 queries a stage, no
/// proof of work, two stages or, from `2^14` variables on, three, their
/// lengths the calculator's. Not a secure configuration either: a false
/// statement is rejected at the base case, whatever the queries.
fn c_config<S: AirSuite, EF: BExt<S::F>>(id: StatementId, circuit: &Circuit<S>) -> CConfig<S, EF>
where
    S::F: TwoAdicField + Ord,
{
    let shape = CShape::from_r1cs(&circuit.r1cs());
    let foldings = if shape.log_witness < 14 {
        vec![2, 2]
    } else {
        vec![5, 4, 3]
    };
    let queries = vec![8; foldings.len()];
    let (cap_height, salt_elems) = (2, pq_prover_b::zk::salt_elems::<S::F>());
    let hash = HashConfig::of_suite::<S>();
    let ext = Extension {
        field: hash.field,
        degree: EF::DIMENSION,
    };
    let sized = c_calculator::CParams {
        log_blowup: 1,
        foldings: foldings.clone(),
        queries: queries.clone(),
        pow: CPow::default(),
        cap_height,
        salt: salt_elems,
    };
    let dims = c_calculator::dims_for(&shape, &sized, ext, &hash).expect("C's lengths");
    let params = CParams {
        aux: dims.stages[0].aux,
        foldings,
        log_domains: dims.stages.iter().map(|s| s.log_domain).collect(),
        queries,
        pow: CPowSites::default(),
        cap_height,
        salt_elems,
    };
    CConfig::new(id, circuit, params).expect("C's configuration")
}

/// A circuit shared by the provers of a case.
type SharedCircuit<S> = Arc<dyn AsRef<Circuit<S>> + Send + Sync>;

/// Prover A2 on a suite, over the extension of [`a2_params`].
trait A2Suite: AirSuite {
    /// A configuration and its key.
    type A2: Send + Sync;

    /// A2 on `circuit` under the statement `id`.
    fn a2(id: StatementId, circuit: SharedCircuit<Self>, params: A2Params) -> Self::A2;

    /// A proof of `witness`.
    fn a2_prove(
        a2: &Self::A2,
        publics: &[Self::F],
        witness: &[Self::F],
        inputs: &[&[u8]],
    ) -> Vec<u8>;

    /// A2's verdict on `proof`.
    fn a2_verify(
        a2: &Self::A2,
        publics: &[Self::F],
        inputs: &[&[u8]],
        proof: &[u8],
    ) -> Result<(), VerifyError>;

    /// A2's verdict on `case`: its verifier on its unchecked proof of the
    /// case's trace, as [`b_accepts`].
    fn a2_accepts(a2: &Self::A2, case: &Case<Self>, what: &str) -> bool;
}

macro_rules! a2_suite {
    ($s:ty, $cfg:ident, $ef:ty, $d:literal) => {
        impl A2Suite for $s {
            type A2 = ($cfg<$s, $ef>, A2Key<<$s as Suite>::F, $d>);

            fn a2(id: StatementId, circuit: SharedCircuit<Self>, params: A2Params) -> Self::A2 {
                let cfg = <$cfg<$s, $ef>>::new_shared(id, circuit, params)
                    .unwrap_or_else(|e| panic!("{}: A2 configuration: {e}", <$s>::NAME));
                let key = cfg.setup();
                (cfg, key)
            }

            fn a2_prove(
                (cfg, key): &Self::A2,
                publics: &[Self::F],
                witness: &[Self::F],
                inputs: &[&[u8]],
            ) -> Vec<u8> {
                cfg.prove(key, publics, witness, inputs).expect("A2 proves")
            }

            fn a2_verify(
                (cfg, key): &Self::A2,
                publics: &[Self::F],
                inputs: &[&[u8]],
                proof: &[u8],
            ) -> Result<(), VerifyError> {
                cfg.verify(&key.verifier_key(), publics, inputs, proof)
            }

            fn a2_accepts(a2: &Self::A2, case: &Case<Self>, what: &str) -> bool {
                let (cfg, key) = a2;
                let proof = cfg
                    .prove_trace(key, &case.publics, &case.trace(), &[], entropy(1))
                    .unwrap_or_else(|e| panic!("{what}: A2's unchecked prover failed: {e}"));
                Self::a2_verify(a2, &case.publics, &[], &proof).is_ok()
            }
        }
    };
}

a2_suite!(GlP2, GlA2Config, Gl3, 4);
a2_suite!(GlRpo, GlA2Config, Gl3, 4);
a2_suite!(KbP2, KbA2Config, Kb5, 9);
a2_suite!(KbRpo, KbA2Config, Kb5, 9);
a2_suite!(GlRpoP2, GlA2Config, Gl3, 4);
a2_suite!(KbRpoP2, KbA2Config, Kb5, 9);

/// A statement case as A2 takes it: the public values, the witness and the
/// byte inputs.
type A2Io<'c, F> = (Vec<F>, Vec<F>, Vec<&'c [u8]>);

/// Fixed entropy number `i`.
fn entropy(i: u64) -> [u8; 32] {
    let mut e = [0u8; 32];
    e[..8].copy_from_slice(&i.to_le_bytes());
    e
}

/// The committed vectors of `S`: its statement suite's.
fn vectors_dir<S: Suite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

// ---------------------------------------------------------------------------
// The mutation inventory.

/// The provers' verdicts on one case.
struct Verdicts {
    check: bool,
    /// `None`: not run; `Some(Err(_))`: A's prover panicked.
    a_trace: Option<Result<bool, String>>,
    /// A2's, B-FRI's, B-STIR's and B-WHIR's; `None`: a sweep cell they do
    /// not prove in a sampled run.
    others: Option<[bool; 4]>,
}

/// B's verdict on `case` (B-FRI, B-STIR or B-WHIR, `I`): its verifier on B's proof
/// of the case's trace. `prove_trace` does not check the trace, so it
/// proves every trace of the circuit's shape: an error is a fault of B's
/// prover and fails the test.
fn b_accepts<S: AirSuite, EF: BExt<S::F>, I: Iopp<S, EF>>(
    prepared: &Prepared<S, EF, I>,
    case: &Case<S>,
    what: &str,
) -> bool
where
    S::F: TwoAdicField + Ord,
{
    let trace = case.trace();
    let proof = prepared
        .prove_trace(&case.publics, &trace, &[], entropy(1))
        .unwrap_or_else(|e| panic!("{what}: B's unchecked prover failed: {e}"));
    prepared.verify(&case.publics, &[], &proof).is_ok()
}

/// B's three candidates on one circuit: B-FRI, B-STIR and B-WHIR.
type BAll<S, EF> = (
    Prepared<S, EF, Fri>,
    Prepared<S, EF, Stir>,
    Prepared<S, EF, Whir>,
);

/// [`BAll`] on `circuit`, under [`b_params`] and the STIR and WHIR
/// parameters that follow the circuit's degree; `at` names it.
fn b_prepare<S: AirSuite, EF: BExt<S::F>>(circuit: &SharedCircuit<S>, at: &str) -> BAll<S, EF>
where
    S::F: TwoAdicField + Ord,
{
    let (b, fri) = b_params::<S>();
    let by_fri = Prepared::new_shared(CROSS, Arc::clone(circuit), b.clone(), fri)
        .unwrap_or_else(|e| panic!("{at}: B-FRI configuration: {e}"));
    let p = stir_like(&by_fri, &b);
    let by_stir = Prepared::new_shared(CROSS, Arc::clone(circuit), b.clone(), p)
        .unwrap_or_else(|e| panic!("{at}: B-STIR configuration: {e}"));
    let p = whir_like(&by_fri, &b);
    let by_whir = Prepared::new_shared(CROSS, Arc::clone(circuit), b, p)
        .unwrap_or_else(|e| panic!("{at}: B-WHIR configuration: {e}"));
    (by_fri, by_stir, by_whir)
}

/// The verdicts of B's three candidates on `case`, in [`BAll`]'s order.
fn b_verdicts<S: AirSuite, EF: BExt<S::F>>(
    (by_fri, by_stir, by_whir): &BAll<S, EF>,
    case: &Case<S>,
    what: &str,
) -> [bool; 3]
where
    S::F: TwoAdicField + Ord,
{
    [
        b_accepts(by_fri, case, &format!("{what} (FRI)")),
        b_accepts(by_stir, case, &format!("{what} (STIR)")),
        b_accepts(by_whir, case, &format!("{what} (WHIR)")),
    ]
}

/// A's trace path on `case`: Plonky3's proof of the trace under the Keccak
/// test configuration, unchecked, then A's verifier. `Err` if A's setup or
/// prover panicked (counted, and the test fails on any); an error A's
/// prover returns is a rejection.
fn a_trace_accepts<S: AirSuite + TestConfigSuite>(case: &Case<S>) -> Result<bool, String>
where
    S::TestConfig: pq_circuit::CircuitConfig<S>,
{
    let circuit = case.circuit();
    let config = test_config::<S>();
    let trace = case.trace();
    let proved = catch_unwind(AssertUnwindSafe(|| {
        let data = circuit.setup(&config).expect("setup");
        circuit.prove_trace(&config, &data, &case.publics, &trace)
    }));
    match proved {
        Ok(Ok(proof)) => Ok(circuit.verify(&config, &case.publics, &proof).is_ok()),
        Ok(Err(_)) => Ok(false),
        Err(payload) => Err(payload
            .downcast_ref::<&str>()
            .map(|s| (*s).to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "a panic".into())),
    }
}

/// Which statement sweep cells A2 and B prove (A's check runs on every
/// cell).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sweep {
    /// Every cell the circuit's check accepts (an honest alternative
    /// witness) and the rejected cells [`sampled`] picks.
    Sampled,
    /// Every cell.
    Full,
}

/// About one rejected statement sweep cell in this many is proven by A2 and B in
/// a sampled sweep.
const SWEEP_RATE: u64 = 32;

/// The sample's fixed seed.
const SWEEP_SEED: u64 = 0x5eed_c805_5c4e_c001;

/// Whether a sampled sweep proves rejected cell `i`: a fixed-seed
/// pseudorandom choice (SplitMix64 of the seed and `i`) of about one cell
/// in [`SWEEP_RATE`]. Not a stride: the sweeps emit cells in wire order, and
/// a stride sharing a factor with a gadget's wire period (a hash state of
/// width 16, say) would prove the same lane every time.
fn sampled(i: usize) -> bool {
    let mut z = SWEEP_SEED.wrapping_add((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^= z >> 31;
    z.is_multiple_of(SWEEP_RATE)
}

/// The parts of the inventory that debug builds run.
fn in_debug(name: &str) -> bool {
    matches!(name, "link" | "hold" | "byte-range" | "sweep/path")
}

fn inventory_agree<S: A2Suite + TestConfigSuite, EF: BExt<S::F>>(sweep_mode: Sweep)
where
    S::F: TwoAdicField + Ord,
    S::TestConfig: pq_circuit::CircuitConfig<S>,
{
    let release = !cfg!(debug_assertions);
    let mut total = 0;
    let mut accepted = 0;
    for m in inventory::<S>() {
        if !release && !in_debug(m.name) {
            continue;
        }
        let t = Instant::now();
        let sweep = m.name.starts_with("sweep/");
        let cases = (m.cases)();
        let every = !sweep || sweep_mode == Sweep::Full || m.name == "sweep/path";
        // One prepared statement per distinct circuit and candidate.
        let mut prepared: HashMap<usize, (S::A2, BAll<S, EF>)> = HashMap::new();
        for case in &cases {
            let key = Arc::as_ptr(case.circuit_ref()) as *const () as usize;
            prepared.entry(key).or_insert_with(|| {
                let circuit = case.circuit_ref();
                let by_a2 = S::a2(CROSS, Arc::clone(circuit), a2_params::<S>(8, 0));
                (
                    by_a2,
                    b_prepare(circuit, &format!("{} {}", S::NAME, m.name)),
                )
            });
        }
        let verdicts: Vec<Verdicts> = cases
            .par_iter()
            .enumerate()
            .map(|(i, case)| {
                let key = Arc::as_ptr(case.circuit_ref()) as *const () as usize;
                let r = case.circuit().check(&case.trace(), &case.publics);
                assert!(
                    case.check.matches(&r),
                    "{} {} {}: check returned {r:?}, expected {:?}",
                    S::NAME,
                    m.name,
                    case.label,
                    case.check
                );
                let proven = every || r.is_ok() || sampled(i);
                let what = format!("{} {} {}", S::NAME, m.name, case.label);
                Verdicts {
                    check: r.is_ok(),
                    a_trace: (release && (!sweep || r.is_ok())).then(|| a_trace_accepts(case)),
                    others: proven.then(|| {
                        let (by_a2, by_b) = &prepared[&key];
                        let [fri, stir, whir] = b_verdicts(by_b, case, &what);
                        [S::a2_accepts(by_a2, case, &what), fri, stir, whir]
                    }),
                }
            })
            .collect();
        for (case, v) in cases.iter().zip(&verdicts) {
            for (prover, accepts) in ["A2", "B-FRI", "B-STIR", "B-WHIR"]
                .into_iter()
                .zip(v.others.into_iter().flatten())
            {
                assert_eq!(
                    accepts,
                    v.check,
                    "{} {} {}: {prover} {} what the circuit's check {}",
                    S::NAME,
                    m.name,
                    case.label,
                    if accepts { "accepts" } else { "rejects" },
                    if v.check { "accepts" } else { "rejects" },
                );
            }
            if let Some(Ok(a)) = v.a_trace {
                assert_eq!(
                    a,
                    v.check,
                    "{} {} {}: A's trace path {} what the circuit's check {}",
                    S::NAME,
                    m.name,
                    case.label,
                    if a { "accepts" } else { "rejects" },
                    if v.check { "accepts" } else { "rejects" },
                );
            }
        }
        let panics: Vec<String> = cases
            .iter()
            .zip(&verdicts)
            .filter_map(|(case, v)| match &v.a_trace {
                Some(Err(msg)) => Some(format!("{}: {msg}", case.label)),
                _ => None,
            })
            .collect();
        assert!(
            panics.is_empty(),
            "{} {}: A's prover panicked on {} case(s): {}",
            S::NAME,
            m.name,
            panics.len(),
            panics.join("; ")
        );
        let ok = verdicts.iter().filter(|v| v.check).count();
        let by_others = verdicts.iter().filter(|v| v.others.is_some()).count();
        let by_a = verdicts.iter().filter(|v| v.a_trace.is_some()).count();
        total += by_others;
        accepted += ok;
        println!(
            "{} {}: {} cases, {by_others} proven by A2 and each B candidate, {by_a} by A's \
             trace path (no panic), {ok} accepted by every prover, {:.1} s",
            S::NAME,
            m.name,
            cases.len(),
            t.elapsed().as_secs_f64()
        );
    }
    println!(
        "{}: {total} cases proven by A2 and each B candidate, {accepted} accepted by every prover",
        S::NAME
    );
    // Rejections, and in release builds honest controls accepted (debug
    // runs only the path and range circuits' cases, all rejected).
    assert!(total > accepted && (accepted > 0 || !release));
}

/// B's three candidates over KB⁶, which provers A and A2 do not take, on the
/// kb-p2 inventory that `kb_p2::inventory_verdicts_agree` runs over KB⁵: the
/// same cases, the same sweep cells, and each verdict the circuit's own
/// check, which is also every verdict asked of KB⁵ there.
fn b_inventory_agree_on_kb6(sweep_mode: Sweep) {
    type S = KbP2;
    let release = !cfg!(debug_assertions);
    let (mut total, mut accepted) = (0, 0);
    for m in inventory::<S>() {
        if !release && !in_debug(m.name) {
            continue;
        }
        let t = Instant::now();
        let cases = (m.cases)();
        let every =
            !m.name.starts_with("sweep/") || sweep_mode == Sweep::Full || m.name == "sweep/path";
        let mut prepared: HashMap<usize, BAll<S, Kb6>> = HashMap::new();
        for case in &cases {
            let key = Arc::as_ptr(case.circuit_ref()) as *const () as usize;
            prepared
                .entry(key)
                .or_insert_with(|| b_prepare(case.circuit_ref(), &format!("KB⁶ {}", m.name)));
        }
        let proven: Vec<bool> = cases
            .par_iter()
            .enumerate()
            .filter_map(|(i, case)| {
                let check = case.circuit().check(&case.trace(), &case.publics).is_ok();
                (every || check || sampled(i)).then(|| {
                    let key = Arc::as_ptr(case.circuit_ref()) as *const () as usize;
                    let what = format!("{} KB⁶ {} {}", S::NAME, m.name, case.label);
                    let verdicts = b_verdicts(&prepared[&key], case, &what);
                    assert_eq!(
                        verdicts, [check; 3],
                        "{what}: B-FRI's, B-STIR's and B-WHIR's verdicts, the circuit's check"
                    );
                    check
                })
            })
            .collect();
        total += proven.len();
        accepted += proven.iter().filter(|&&ok| ok).count();
        println!(
            "{} KB⁶ {}: {} cases, {} proven by each B candidate, {:.1} s",
            S::NAME,
            m.name,
            cases.len(),
            proven.len(),
            t.elapsed().as_secs_f64()
        );
    }
    println!("{} KB⁶: {total} cases proven, {accepted} accepted", S::NAME);
    assert!(total > accepted && (accepted > 0 || !release));
}

#[test]
fn b_inventory_verdicts_agree_on_kb6() {
    b_inventory_agree_on_kb6(Sweep::Sampled);
}

#[test]
#[ignore = "every sweep cell proven (10 to 100 min per suite on 32 threads): run on demand"]
fn b_inventory_verdicts_agree_on_kb6_full_sweep() {
    b_inventory_agree_on_kb6(Sweep::Full);
}

/// A case's constraint system, and C on it.
type Compiled<S, EF> = (R1cs<<S as Suite>::F>, CConfig<S, EF>);

/// The control of [`c_inventory_agree`]: a byte, on the circuit of the
/// inventory's byte-range cases.
fn a_byte<S: AirSuite>() -> Vec<Case<S>> {
    let circuit: CircuitRef<S> = Arc::new(range_circuit::<S>(None));
    let byte = S::F::from_u64(255);
    let case = Case::with_overrides("255", &circuit, &[], &[byte], &[], Verdict::Accepted);
    vec![case]
}

/// C on every inventory case that has a counterpart without a trace: its
/// verdict is the circuit's own check, which is A's, A2's and B's verdict in
/// [`inventory_agree`], and its reason the base case.
fn c_inventory_agree<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let release = !cfg!(debug_assertions);
    let (mut total, mut accepted, mut edited) = (0, 0, 0);
    let control = Mutation {
        name: "a byte",
        statement: "range",
        cases: a_byte::<S>,
    };
    let inventory = inventory::<S>()
        .into_iter()
        .filter(|m| release || in_debug(m.name));
    for m in std::iter::once(control).chain(inventory) {
        let t = Instant::now();
        let cases = (m.cases)();
        let (proven, others): (Vec<_>, Vec<_>) =
            cases.iter().partition(|case| case.wire_inputs().is_some());
        edited += others.len();
        let mut prepared: HashMap<usize, Compiled<S, EF>> = HashMap::new();
        let key = |c: &CircuitRef<S>| Arc::as_ptr(c) as *const () as usize;
        for case in &proven {
            prepared
                .entry(key(case.circuit_ref()))
                .or_insert_with(|| (case.circuit().r1cs(), c_config(CROSS, case.circuit())));
        }
        let ok = proven
            .par_iter()
            .filter(|case| {
                let what = format!("{} {} {}", S::NAME, m.name, case.label);
                let check = case.circuit().check(&case.trace(), &case.publics).is_ok();
                let (r1cs, by_c) = &prepared[&key(case.circuit_ref())];
                let (witness, overrides) = case.wire_inputs().expect("no trace edited");
                let variables = r1cs
                    .assign(&case.publics, witness, overrides)
                    .expect("lengths");
                let proof = by_c
                    .prove_unchecked(&case.publics, &variables, &[], || Ok(entropy(1)), None)
                    .unwrap_or_else(|e| panic!("{what}: C's unchecked prover failed: {e}"))
                    .bytes;
                let base_case = CVerifyError::Stages(iopp::VerifyError::BaseCase);
                assert_eq!(
                    by_c.verify(&case.publics, &[], &proof),
                    if check { Ok(()) } else { Err(base_case) },
                    "{what}: C's verdict, the circuit's check"
                );
                check
            })
            .count();
        total += proven.len();
        accepted += ok;
        if !proven.is_empty() {
            println!(
                "{} {}: {} cases proven by C, {ok} accepted, {} edit the trace, {:.1} s",
                S::NAME,
                m.name,
                proven.len(),
                others.len(),
                t.elapsed().as_secs_f64()
            );
        }
    }
    println!(
        "{}: {total} cases proven by C, {accepted} accepted, {edited} edit the trace",
        S::NAME
    );
    assert!(total > accepted && accepted > 0);
}

// ---------------------------------------------------------------------------
// Honest vectors, and proofs of one prover given to the other.

/// A's zero-knowledge parameters of the cross-check: the baseline's blowup
/// and folding, 16 queries, no proof of work. Not a secure configuration.
fn a_params(extension_degree: usize) -> ZkParams {
    ZkParams {
        num_queries: 16,
        query_pow_bits: 0,
        ..ZkParams::baseline(extension_degree)
    }
}

/// B's zero-knowledge parameters of the honest vectors: blowup 2, 16
/// queries, binary folds to 8 coefficients. Not a secure configuration.
fn b_zk_params<S: Suite>() -> (BParams, FriParams) {
    let (mut b, p) = b_params::<S>();
    b.num_queries = 16;
    b.cap_height = 2;
    (b, p)
}

/// Which check refused a proof, with the verifier's words.
enum Refusal {
    /// A check of the instance or the key, before the proof is read.
    Instance(String),
    /// The bytes are not an encoding of the verifier's proof.
    Decode(String),
    /// A check of the decoded proof.
    Proof(String),
}

impl core::fmt::Display for Refusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Instance(e) => write!(f, "before the proof is read ({e})"),
            Self::Decode(e) => write!(f, "not decoded ({e})"),
            Self::Proof(e) => write!(f, "decoded, then refused ({e})"),
        }
    }
}

impl From<AVerifyError> for Refusal {
    fn from(e: AVerifyError) -> Self {
        let words = format!("{e:?}");
        match e {
            AVerifyError::PublicLength { .. }
            | AVerifyError::ByteInputs { .. }
            | AVerifyError::Configuration(_) => Self::Instance(words),
            AVerifyError::Shape | AVerifyError::ZkMismatch { .. } | AVerifyError::Rejected(_) => {
                Self::Proof(words)
            }
        }
    }
}

/// The refusals of A's statement verifiers, each with an error of its own.
macro_rules! a_statement_refusal {
    ($($error:ident),*) => {$(
        impl From<$error> for Refusal {
            fn from(e: $error) -> Self {
                match e {
                    $error::Malformed(e) => Self::Instance(e.to_string()),
                    $error::Verify(e) => e.into(),
                }
            }
        }
    )*};
}

a_statement_refusal!(TransferVerifyError, PolVerifyError, PoqVerifyError);

impl From<VerifyError> for Refusal {
    fn from(e: VerifyError) -> Self {
        let words = e.to_string();
        match e {
            VerifyError::Publics { .. } | VerifyError::ByteInputs(_) | VerifyError::Key => {
                Self::Instance(words)
            }
            VerifyError::Decode(_) => Self::Decode(words),
            VerifyError::Pow(_)
            | VerifyError::Zeta
            | VerifyError::Constraints
            | VerifyError::InputOpening(_)
            | VerifyError::LayerOpening(_)
            | VerifyError::FinalPoly
            | VerifyError::Pcs(_) => Self::Proof(words),
        }
    }
}

impl From<StatementVerifyError> for Refusal {
    fn from(e: StatementVerifyError) -> Self {
        use pq_prover_b::stark::VerifyError as B;
        let words = e.to_string();
        match e {
            StatementVerifyError::Malformed(_) => Self::Instance(words),
            StatementVerifyError::Verify(e) => match e {
                B::Publics { .. } | B::ByteInputs(_) => Self::Instance(words),
                B::Decode(_) => Self::Decode(words),
                B::Pow(_) | B::Zeta | B::Constraints | B::Merkle(..) | B::Input(_) | B::Iopp(_) => {
                    Self::Proof(words)
                }
            },
        }
    }
}

impl From<CVerifyError> for Refusal {
    fn from(e: CVerifyError) -> Self {
        let words = e.to_string();
        match e {
            CVerifyError::Publics { .. } | CVerifyError::ByteInputs(_) => Self::Instance(words),
            CVerifyError::Decode(_) => Self::Decode(words),
            CVerifyError::Pow(_) | CVerifyError::OutOfDraws | CVerifyError::Stages(_) => {
                Self::Proof(words)
            }
        }
    }
}

/// The refusal of `verify`, which must be an `Err` and not panic.
fn rejected<E: Into<Refusal>>(what: &str, verify: impl FnOnce() -> Result<(), E>) -> Refusal {
    match catch_unwind(AssertUnwindSafe(verify)) {
        Ok(Err(e)) => e.into(),
        Ok(Ok(())) => panic!("{what}: accepted"),
        Err(_) => panic!("{what}: the verifier panicked"),
    }
}

/// [`rejected`] for a proof of another encoding: prints the check that
/// refused it, which must not be one of the instance.
fn rejects_foreign<E: Into<Refusal>>(what: &str, verify: impl FnOnce() -> Result<(), E>) {
    let refusal = rejected(what, verify);
    assert!(
        !matches!(refusal, Refusal::Instance(_)),
        "{what}: {refusal}"
    );
    println!("{what}: {refusal}");
}

/// [`rejected`] for a proof of the verifier's own encoding: it must decode,
/// and a check on its content refuse it.
fn rejects_content<E: Into<Refusal>>(what: &str, verify: impl FnOnce() -> Result<(), E>) {
    let refusal = rejected(what, verify);
    assert!(matches!(refusal, Refusal::Proof(_)), "{what}: {refusal}");
    println!("{what}: {refusal}");
}

/// A's verdict on proof bytes: decoded as A's proof, then `verify`, A's
/// statement verifier.
fn a_verdict<P: serde::de::DeserializeOwned, E: Into<Refusal>>(
    bytes: &[u8],
    verify: impl FnOnce(&P) -> Result<(), E>,
) -> Result<(), Refusal> {
    let proof = postcard::from_bytes::<P>(bytes).map_err(|e| Refusal::Decode(e.to_string()))?;
    verify(&proof).map_err(Into::into)
}

/// [`a_verdict`] tells an error of the instance from a check on the proof,
/// as A2's and B's verdicts do: an instance error is not a refusal of the
/// proof given.
#[test]
fn a_verdict_tells_the_instance_from_the_proof() {
    let verdict = |e: PolVerifyError| {
        let mut e = Some(e);
        a_verdict::<u8, _>(&[0], |_| Err(e.take().expect("one call"))).expect_err("a refusal")
    };
    for e in [
        PolVerifyError::Malformed(PublicEncodingError::SlotCount {
            field: "nullifiers",
            expected: 4,
            got: 3,
        }),
        PolVerifyError::Verify(AVerifyError::PublicLength {
            expected: 2,
            got: 1,
        }),
        PolVerifyError::Verify(AVerifyError::ByteInputs {
            expected: vec![32],
            got: vec![],
        }),
    ] {
        let refusal = verdict(e);
        assert!(matches!(refusal, Refusal::Instance(_)), "{refusal}");
    }
    for e in [
        AVerifyError::Shape,
        AVerifyError::ZkMismatch { verifier_zk: true },
        AVerifyError::Rejected("the constraints".into()),
    ] {
        let refusal = verdict(PolVerifyError::Verify(e));
        assert!(matches!(refusal, Refusal::Proof(_)), "{refusal}");
    }
    let refusal = a_verdict::<u8, PolVerifyError>(&[], |_| Ok(())).expect_err("no byte");
    assert!(matches!(refusal, Refusal::Decode(_)), "{refusal}");
}

/// One statement case `c`: A (`a`), A2 (`a2`, with the case's public values,
/// witness and byte inputs `io`, the outputs among the public values), B-FRI
/// (`bf`), B-STIR (`bs`), B-WHIR (`bw`) and C (`pc`, with `io` too) each prove
/// and verify it, agree on its outputs, and each rejects the others' proofs
/// (`label` names the case).
macro_rules! exchange {
    ($a:expr, $a2:expr, $io:expr, $bf:expr, $bs:expr, $bw:expr, $pc:expr, $c:expr, $label:expr) => {{
        let (a, bf, bs, bw, c, label) = (&$a, &$bf, &$bs, &$bw, $c, $label);
        let (pa, out_a) = a.prove(&c.public, &c.witness).expect("A proves");
        a.verify(&c.public, &out_a, &pa).expect("A verifies");
        assert_eq!(out_a, c.outputs);
        let a_bytes = postcard::to_allocvec(&pa).expect("serialize");
        let (pf, out_f) = bf.prove(&c.public, &c.witness).expect("B-FRI proves");
        let (ps, out_s) = bs.prove(&c.public, &c.witness).expect("B-STIR proves");
        let (pw, out_w) = bw.prove(&c.public, &c.witness).expect("B-WHIR proves");
        bf.verify(&c.public, &out_f, &pf).expect("B-FRI verifies");
        bs.verify(&c.public, &out_s, &ps).expect("B-STIR verifies");
        bw.verify(&c.public, &out_w, &pw).expect("B-WHIR verifies");
        assert_eq!(out_f, c.outputs);
        assert_eq!(out_s, c.outputs);
        assert_eq!(out_w, c.outputs);
        let a2 = &$a2;
        let (publics, witness, inputs): A2Io<'_, <S as Suite>::F> = $io;
        let p2 = S::a2_prove(a2, &publics, &witness, &inputs);
        S::a2_verify(a2, &publics, &inputs, &p2).expect("A2 verifies");
        let c_config: &CConfig<S, EF> = &$pc;
        let pc = c_config
            .prove_with_entropy(&publics, &witness, &inputs, || Ok(entropy(1)))
            .expect("C proves")
            .bytes;
        let c_verify = |proof: &[u8]| c_config.verify(&publics, &inputs, proof);
        c_verify(&pc).expect("C verifies");
        for (from, proof) in [
            ("A", &a_bytes),
            ("A2", &p2),
            ("B-FRI", &pf),
            ("B-STIR", &ps),
            ("B-WHIR", &pw),
        ] {
            rejects_foreign(&format!("{label}: {from}'s proof to C"), || c_verify(proof));
        }
        for (from, proof) in [
            ("A", &a_bytes),
            ("B-FRI", &pf),
            ("B-STIR", &ps),
            ("B-WHIR", &pw),
            ("C", &pc),
        ] {
            rejects_foreign(&format!("{label}: {from}'s proof to A2"), || {
                S::a2_verify(a2, &publics, &inputs, proof)
            });
        }
        for (from, proof) in [("A2", &p2), ("C", &pc)] {
            rejects_foreign(&format!("{label}: {from}'s proof to A"), || {
                a_verdict(proof, |p| a.verify(&c.public, &c.outputs, p))
            });
        }
        let b_proofs: [(&str, &[u8]); 3] = [("B-FRI", &pf), ("B-STIR", &ps), ("B-WHIR", &pw)];
        let b_verify = |to: &str, proof: &[u8]| match to {
            "B-FRI" => bf.verify(&c.public, &c.outputs, proof),
            "B-STIR" => bs.verify(&c.public, &c.outputs, proof),
            _ => bw.verify(&c.public, &c.outputs, proof),
        };
        for (to, _) in b_proofs {
            rejects_foreign(&format!("{label}: A's proof to {to}"), || {
                b_verify(to, &a_bytes)
            });
            rejects_foreign(&format!("{label}: A2's proof to {to}"), || {
                b_verify(to, &p2)
            });
            rejects_foreign(&format!("{label}: C's proof to {to}"), || b_verify(to, &pc));
        }
        for (from, proof) in b_proofs {
            rejects_foreign(&format!("{label}: {from}'s proof to A"), || {
                a_verdict(proof, |p| a.verify(&c.public, &c.outputs, p))
            });
            for (to, _) in b_proofs {
                if to != from {
                    rejects_foreign(&format!("{label}: {from}'s proof to {to}"), || {
                        b_verify(to, proof)
                    });
                }
            }
        }
    }};
}

fn transfer_io<S: AirSuite>(c: &TransferCase<S::F>) -> A2Io<'_, S::F> {
    (
        transfer_public_values::<S>(&c.public, &c.outputs).expect("public values"),
        transfer_witness::<S>(&c.witness),
        vec![c.public.msg.as_slice()],
    )
}

fn pol_io<S: AirSuite>(c: &PolCase<S::F>) -> A2Io<'_, S::F> {
    (
        pol_public_values::<S>(&c.public, &c.outputs).expect("public values"),
        pol_witness::<S>(&c.witness),
        vec![c.public.msg.as_slice()],
    )
}

fn poq_io<S: AirSuite>(c: &PoqCase<S::F>) -> A2Io<'_, S::F> {
    (
        poq_public_values::<S>(&c.public, &c.outputs).expect("public values"),
        poq_witness::<S>(&c.witness),
        vec![
            c.public.k_part_one.as_slice(),
            c.public.k_part_two.as_slice(),
        ],
    )
}

macro_rules! vectors_tests {
    ($s:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {
        type S = $s;
        type EF = $ef;

        fn honest_and_exchanged() {
            let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
            let k = <EF as p3_field::BasedVectorSpace<<S as Suite>::F>>::DIMENSION;
            let (b, p) = b_zk_params::<S>();
            let name = S::NAME;
            let a2 = |id: StatementId, circuit: Circuit<S>| {
                S::a2(id, Arc::new(circuit), a2_params::<S>(16, 2))
            };

            // B-STIR's and B-WHIR's parameters follow each statement's
            // tested degree.
            let bf = BTransfer::<S, EF>::new(b.clone(), p).expect("B-FRI");
            let (sp, wp) = (stir_like(bf.prepared(), &b), whir_like(bf.prepared(), &b));
            exchange!(
                ZkTransfer::<S, EF, $w, $d, $salt>::new(a_params(k)).expect("A"),
                a2(StatementId::ZK_TRANSFER, transfer_circuit::<S>()),
                transfer_io::<S>(&v.transfer),
                bf,
                BTransfer::<S, EF, Stir>::new(b.clone(), sp).expect("B-STIR"),
                BTransfer::<S, EF, Whir>::new(b.clone(), wp).expect("B-WHIR"),
                c_config::<S, EF>(StatementId::ZK_TRANSFER, &transfer_circuit::<S>()),
                &v.transfer,
                format!("{name} transfer")
            );
            let bf = BPol::<S, EF>::new(b.clone(), p).expect("B-FRI");
            let (sp, wp) = (stir_like(bf.prepared(), &b), whir_like(bf.prepared(), &b));
            exchange!(
                ZkPol::<S, EF, $w, $d, $salt>::new(a_params(k)).expect("A"),
                a2(StatementId::POL, pol_circuit::<S>()),
                pol_io::<S>(&v.pol),
                bf,
                BPol::<S, EF, Stir>::new(b.clone(), sp).expect("B-STIR"),
                BPol::<S, EF, Whir>::new(b.clone(), wp).expect("B-WHIR"),
                c_config::<S, EF>(StatementId::POL, &pol_circuit::<S>()),
                &v.pol,
                format!("{name} pol")
            );
            // PoQ, every role.
            let a = ZkPoq::<S, EF, $w, $d, $salt>::new(a_params(k)).expect("A");
            let bf = BPoq::<S, EF>::new(b.clone(), p).expect("B-FRI");
            let (sp, wp) = (stir_like(bf.prepared(), &b), whir_like(bf.prepared(), &b));
            let bs = BPoq::<S, EF, Stir>::new(b.clone(), sp).expect("B-STIR");
            let bw = BPoq::<S, EF, Whir>::new(b, wp).expect("B-WHIR");
            let a2 = a2(StatementId::POQ, poq_circuit::<S>());
            let pc = c_config::<S, EF>(StatementId::POQ, &poq_circuit::<S>());
            for (role, c) in v.poq.iter().enumerate() {
                let io = poq_io::<S>(c);
                exchange!(a, a2, io, bf, bs, bw, pc, c, format!("{name} poq {role}"));
            }
        }
    };
}

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {
        mod $module {
            use super::*;

            vectors_tests!($s, $ef, $w, $d, $salt);

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving statements: release builds only")]
            fn honest_vectors_agree_and_proofs_not_interchangeable() {
                honest_and_exchanged();
            }

            #[test]
            fn inventory_verdicts_agree() {
                inventory_agree::<$s, $ef>(Sweep::Sampled);
            }

            #[test]
            #[ignore = "every sweep cell proven (10 to 100 min per suite on 32 threads): run on demand"]
            fn inventory_verdicts_agree_full_sweep() {
                inventory_agree::<$s, $ef>(Sweep::Full);
            }

            #[test]
            fn c_inventory_verdicts_agree() {
                c_inventory_agree::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, 12, 4, 3);
suite!(gl_rpo, GlRpo, Gl3, 12, 4, 3);
suite!(kb_p2, KbP2, Kb5, 24, 9, 5);
suite!(kb_rpo, KbRpo, Kb5, 24, 9, 5);
suite!(gl_rpo_p2, GlRpoP2, Gl3, 12, 4, 3);
suite!(kb_rpo_p2, KbRpoP2, Kb5, 24, 9, 5);

// ---------------------------------------------------------------------------
// C over two extensions of one field.

/// C's proof over `Src` of a Merkle path, and its verifier over `Target`: the
/// proof verifies over `Src` and is rejected over `Target`.
fn c_extension_does_not_cross<S: AirSuite, Src: BExt<S::F>, Target: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let circuit = path_circuit::<S>(1).circuit;
    let (sk, path, leaf) = path_io::<S>(1, 1, &[]);
    let publics = path_root::<S>(&leaf, &path).0;
    let witness = path_witness::<S>(&sk, &path);
    let from = c_config::<S, Src>(CROSS, &circuit);
    let to = c_config::<S, Target>(CROSS, &circuit);
    let proof = from
        .prove_with_entropy(&publics, &witness, &[], || Ok(entropy(1)))
        .expect("C proves")
        .bytes;
    from.verify(&publics, &[], &proof).expect("C verifies");
    let what = format!(
        "{} path: C's proof of degree {} to C of degree {}",
        S::NAME,
        Src::DIMENSION,
        Target::DIMENSION
    );
    rejects_foreign(&what, || to.verify(&publics, &[], &proof));
}

#[test]
fn c_proofs_do_not_cross_extensions() {
    c_extension_does_not_cross::<GlP2, Gl3, Gl5>();
    c_extension_does_not_cross::<GlP2, Gl5, Gl3>();
    c_extension_does_not_cross::<KbP2, Kb5, Kb6>();
    c_extension_does_not_cross::<KbP2, Kb5, Kb8>();
    c_extension_does_not_cross::<KbP2, Kb6, Kb5>();
    c_extension_does_not_cross::<KbP2, Kb6, Kb8>();
    c_extension_does_not_cross::<KbP2, Kb8, Kb5>();
    c_extension_does_not_cross::<KbP2, Kb8, Kb6>();
}

// ---------------------------------------------------------------------------
// A mixed suite and its RPO parent.

/// A PoL proof of `Src` given to the verifier of `Target`, the same prover
/// and configuration, the same instance (the two suites share the statement):
/// rejected by a check on its content, never with a panic, for A, A2, B-FRI,
/// B-STIR and B-WHIR. Each proof first verifies under its own suite.
macro_rules! pol_does_not_cross {
    ($from:ty => $to:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {{
        type Src = $from;
        type Target = $to;
        type EF = $ef;
        let v = read_vectors::<Src>(&vectors_dir::<Src>()).expect("vectors");
        let c = &v.pol;
        let k = <EF as p3_field::BasedVectorSpace<<Src as Suite>::F>>::DIMENSION;
        let what =
            |prover: &str| format!("{} PoL: {prover}'s proof to {}", Src::NAME, Target::NAME);

        let a = ZkPol::<Src, EF, $w, $d, $salt>::new(a_params(k)).expect("A");
        let (proof, outputs) = a.prove(&c.public, &c.witness).expect("A proves");
        a.verify(&c.public, &outputs, &proof).expect("A verifies");
        let bytes = postcard::to_allocvec(&proof).expect("serialize");
        let a_to = ZkPol::<Target, EF, $w, $d, $salt>::new(a_params(k)).expect("A");
        rejects_content(&what("A"), || {
            a_verdict(&bytes, |p| a_to.verify(&c.public, &c.outputs, p))
        });

        // The two suites share the statement: the same public values and
        // witness.
        let (publics, witness, inputs) = pol_io::<Src>(c);
        let a2 = Src::a2(
            StatementId::POL,
            Arc::new(pol_circuit::<Src>()),
            a2_params::<Src>(16, 2),
        );
        let proof = Src::a2_prove(&a2, &publics, &witness, &inputs);
        Src::a2_verify(&a2, &publics, &inputs, &proof).expect("A2 verifies");
        let a2_to = Target::a2(
            StatementId::POL,
            Arc::new(pol_circuit::<Target>()),
            a2_params::<Target>(16, 2),
        );
        rejects_content(&what("A2"), || {
            Target::a2_verify(&a2_to, &publics, &inputs, &proof)
        });

        let (b, p) = b_zk_params::<Src>();
        let bf = BPol::<Src, EF>::new(b.clone(), p).expect("B-FRI");
        let bf_to = BPol::<Target, EF>::new(b.clone(), p).expect("B-FRI");
        let (sp, wp) = (stir_like(bf.prepared(), &b), whir_like(bf.prepared(), &b));
        let bs = BPol::<Src, EF, Stir>::new(b.clone(), sp.clone()).expect("B-STIR");
        let bs_to = BPol::<Target, EF, Stir>::new(b.clone(), sp).expect("B-STIR");
        let bw = BPol::<Src, EF, Whir>::new(b.clone(), wp.clone()).expect("B-WHIR");
        let bw_to = BPol::<Target, EF, Whir>::new(b, wp).expect("B-WHIR");
        macro_rules! b_case {
            ($label:literal, $from_prover:expr, $to_prover:expr) => {{
                let (proof, outputs) = $from_prover
                    .prove(&c.public, &c.witness)
                    .expect(concat!($label, " proves"));
                $from_prover
                    .verify(&c.public, &outputs, &proof)
                    .expect(concat!($label, " verifies"));
                rejects_content(&what($label), || {
                    $to_prover.verify(&c.public, &c.outputs, &proof)
                });
            }};
        }
        b_case!("B-FRI", bf, bf_to);
        b_case!("B-STIR", bs, bs_to);
        b_case!("B-WHIR", bw, bw_to);
    }};
}

#[test]
#[cfg_attr(debug_assertions, ignore = "proving statements: release builds only")]
fn mixed_suite_proofs_do_not_cross() {
    pol_does_not_cross!(GlRpoP2 => GlRpo, Gl3, 12, 4, 3);
    pol_does_not_cross!(GlRpo => GlRpoP2, Gl3, 12, 4, 3);
    pol_does_not_cross!(KbRpoP2 => KbRpo, Kb5, 24, 9, 5);
    pol_does_not_cross!(KbRpo => KbRpoP2, Kb5, 24, 9, 5);
}
