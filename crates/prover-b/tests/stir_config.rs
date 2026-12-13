//! Tests of STIR's configuration (spec §12.8): its rounds, domains, checks,
//! counts and binding elements.
//!
//! - `rounds` reproduces §12.8's examples table: the fold schedule `r_0, …,
//!   r_M`, the round count `M` and the degrees `d_1, …, d_M`, on `L_i` of
//!   `|K|/2^i` points, first folds of 2 and 4 included; with
//!   `log_first_folding = log_folding` it is FRI's schedule with
//!   `log_arity = log_folding`, refusals included;
//! - `check` refuses `log_first_folding = 0`, `log_first_folding +
//!   log_final_len ≥ log_degree`, `log_folding < 2`, `M = 0`, a query list
//!   of another length than `M`, a zero or oversized `t_i`, `t_{i−1} + s ≥
//!   d_i` (`d_1 = d_0/k_0`), a fold larger than the tested degree, a blowup
//!   of 1, and an LDE coset other than the blowup's; the configuration one
//!   step inside each limit is accepted;
//! - every `L_i` (`i ≥ 1`) is disjoint from `L_{i−1}^{k_{i−1}}`, has
//!   `|K|/2^i` points and avoids `0`, by enumeration on Goldilocks and
//!   KoalaBear, first folds of 2, 4 and 8 included;
//! - the configuration elements are `[log_first_folding, log_folding,
//!   log_final_len, ood_samples, t_1, …, t_M]`, and STIR's binding parts
//!   from FRI's at the protocol string;
//! - `revealed_functionals = t_0·k_0`, the input leaf arity is `k_0` and
//!   the round trees have `|L_i|/k_i` leaves.

use std::collections::HashSet;

use p3_field::{PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_primitives::{GlP2, KbRpo, Suite, bytes_to_elems};
use pq_prover::StatementId;
use pq_prover_b::iopp::fri::fold_schedule;
use pq_prover_b::iopp::stir::{self, RoundDims};
use pq_prover_b::{
    BConfig, BParams, Batching, Candidate, ConfigError, Coset, PowSites, StirParams, binding, ntt,
};

/// STIR's parameters with a first fold equal to the later ones.
fn stir_params(
    log_folding: usize,
    log_final_len: usize,
    ood_samples: usize,
    round_queries: Vec<usize>,
) -> StirParams {
    first_fold(
        log_folding,
        log_folding,
        log_final_len,
        ood_samples,
        round_queries,
    )
}

/// STIR's parameters with a first fold of `2^log_first_folding`.
fn first_fold(
    log_first_folding: usize,
    log_folding: usize,
    log_final_len: usize,
    ood_samples: usize,
    round_queries: Vec<usize>,
) -> StirParams {
    StirParams {
        log_first_folding,
        log_folding,
        log_final_len,
        ood_samples,
        round_queries,
    }
}

/// Shared parameters with blowup `2^log_blowup` and `t_0 = num_queries`.
fn bparams(log_blowup: usize, num_queries: usize) -> BParams {
    BParams {
        log_blowup,
        num_queries,
        pow: PowSites {
            lookup: 1,
            ood: 2,
            batch: 3,
            commit: 4,
            query: 5,
        },
        batching: Batching::Independent,
        cap_height: 2,
        salt_elems: 3,
    }
}

/// A row of §12.8's examples table: `(log_degree, log_first_folding,
/// log_folding, log_final_len, r_0 … r_M, log2 d_1 … d_M)`.
type Row = (
    usize,
    usize,
    usize,
    usize,
    &'static [usize],
    &'static [usize],
);

/// §12.8's examples table, its accepted rows.
const TABLE: [Row; 9] = [
    (14, 4, 4, 6, &[4, 4], &[10]),
    (17, 4, 4, 6, &[4, 4, 3], &[13, 9]),
    (17, 4, 4, 0, &[4, 4, 4, 4, 1], &[13, 9, 5, 1]),
    (17, 3, 3, 6, &[3, 3, 3, 2], &[14, 11, 8]),
    (12, 2, 2, 4, &[2, 2, 2, 2], &[10, 8, 6]),
    (14, 1, 4, 6, &[1, 4, 3], &[13, 9]),
    (14, 2, 4, 6, &[2, 4, 2], &[12, 8]),
    (17, 1, 4, 6, &[1, 4, 4, 2], &[16, 12, 8]),
    (17, 2, 4, 6, &[2, 4, 4, 1], &[15, 11, 7]),
];

#[test]
fn stir_rounds_match_spec_table() {
    for (log_degree, log_first_folding, log_folding, log_final_len, r, d) in TABLE {
        let log_lde = log_degree + 3;
        let m = r.len() - 1;
        assert_eq!(d.len(), m, "table row {log_degree}/{log_folding}");
        let p = first_fold(log_first_folding, log_folding, log_final_len, 0, vec![1; m]);
        let rounds = stir::rounds(log_lde, log_degree, &p);
        let expected: Vec<RoundDims> = (0..=m)
            .map(|i| RoundDims {
                log_n: log_lde - i,
                log_fold: r[i],
                log_degree: if i == 0 { log_degree } else { d[i - 1] },
            })
            .collect();
        assert_eq!(rounds, expected, "table row {log_degree}/{log_folding}");
        // The final polynomial has d_M / k_M = 2^log_final_len coefficients.
        let last = rounds.last().expect("M + 1 entries");
        assert_eq!(last.log_degree - last.log_fold, log_final_len);
        // Each row is a configuration STIR accepts (t_i = 1, s = 0).
        assert_eq!(stir::check(&bparams(3, 1), &p, log_degree, log_lde), Ok(()));
    }

    // log_degree 10, log_folding 4, log_final_len 6: one fold, M = 0.
    let p = stir_params(4, 6, 0, vec![]);
    let rounds = stir::rounds(13, 10, &p);
    assert_eq!(
        rounds,
        vec![RoundDims {
            log_n: 13,
            log_fold: 4,
            log_degree: 10
        }]
    );
    assert!(matches!(
        stir::check(&bparams(3, 1), &p, 10, 13),
        Err(ConfigError::Iopp(_))
    ));

    // log_degree 10, log_folding 1: no schedule, refused.
    let p = stir_params(1, 0, 0, vec![1; 9]);
    assert!(stir::rounds(13, 10, &p).is_empty());
    assert!(matches!(
        stir::check(&bparams(3, 1), &p, 10, 13),
        Err(ConfigError::Iopp(_))
    ));

    // log_degree 10, log_first_folding 4, log_folding 4, log_final_len 6:
    // log_first_folding + log_final_len = log_degree, no later fold.
    let p = first_fold(4, 4, 6, 0, vec![]);
    assert_eq!(stir::rounds(13, 10, &p).len(), 1);
    assert_eq!(
        stir::check(&bparams(3, 1), &p, 10, 13),
        Err(ConfigError::Iopp(NO_ROUND))
    );
}

/// With `log_first_folding = log_folding`, `rounds` is the schedule STIR
/// had before the first fold was its own parameter: FRI's
/// [`fold_schedule`] with `log_arity = log_folding` (empty for
/// `log_folding < 2`), on `L_i` of `|K|/2^i` points, refusals included.
#[test]
fn stir_first_fold_equal_reproduces_the_old_schedule() {
    let mut accepted = 0;
    for log_degree in 8..=18 {
        for log_folding in [2, 3, 4] {
            for log_final_len in 0..=6 {
                let log_lde = log_degree + 2;
                let old = fold_schedule(log_degree, log_folding, log_final_len);
                let m = old.len().saturating_sub(1);
                let p = first_fold(log_folding, log_folding, log_final_len, 0, vec![1; m]);
                let at = format!("{log_degree}/{log_folding}/{log_final_len}");
                let rounds = stir::rounds(log_lde, log_degree, &p);
                let mut log_d = log_degree;
                let expected: Vec<RoundDims> = old
                    .iter()
                    .enumerate()
                    .map(|(i, &r)| {
                        let dims = RoundDims {
                            log_n: log_lde - i,
                            log_fold: r,
                            log_degree: log_d,
                        };
                        log_d -= r;
                        dims
                    })
                    .collect();
                assert_eq!(rounds, expected, "{at}");
                // Accepted exactly when the old schedule has a round.
                let ok = stir::check(&bparams(2, 1), &p, log_degree, log_lde).is_ok();
                assert_eq!(ok, m >= 1, "{at}");
                accepted += usize::from(ok);
            }
        }
    }
    assert!(accepted > 150, "{accepted}");
}

/// Asserts that `p` (with `t_0 = t0`) is refused, as STIR's own refusal.
fn refused(t0: usize, p: &StirParams, log_degree: usize, log_lde: usize) {
    let b = bparams(log_lde - log_degree, t0);
    let got = stir::check(&b, p, log_degree, log_lde);
    assert!(
        matches!(got, Err(ConfigError::Iopp(_))),
        "{p:?} (t_0 = {t0}, log_degree {log_degree}, log_lde {log_lde}): {got:?}"
    );
}

/// Asserts that `p` (with `t_0 = t0`) is refused with the message `why`.
fn refused_with(t0: usize, p: &StirParams, log_degree: usize, log_lde: usize, why: &'static str) {
    let b = bparams(log_lde - log_degree, t0);
    assert_eq!(
        stir::check(&b, p, log_degree, log_lde),
        Err(ConfigError::Iopp(why)),
        "{p:?} (t_0 = {t0}, log_degree {log_degree}, log_lde {log_lde})"
    );
}

/// `check`'s refusal of `log_first_folding = 0`.
const FIRST_FOLD_ZERO: &str = "STIR's log_first_folding must be at least 1";
/// `check`'s refusal of `log_first_folding + log_final_len ≥ log_degree`.
const NO_ROUND: &str =
    "STIR needs at least one round: log_first_folding + log_final_len below log_degree";

/// Asserts that `p` (with `t_0 = t0`) is accepted.
fn accepted(t0: usize, p: &StirParams, log_degree: usize, log_lde: usize) {
    let b = bparams(log_lde - log_degree, t0);
    assert_eq!(
        stir::check(&b, p, log_degree, log_lde),
        Ok(()),
        "{p:?} (t_0 = {t0}, log_degree {log_degree}, log_lde {log_lde})"
    );
}

#[test]
fn stir_configuration_refused() {
    // log_degree 6, log_folding 2, log_final_len 2: r = 2, 2, M = 1,
    // d_1 = 2^4.
    let (ld, lde) = (6, 8);
    let base = stir_params(2, 2, 1, vec![3]);
    accepted(4, &base, ld, lde);

    // log_first_folding = 0 refused, 1 accepted (r = 1, 2, 1: d_1 = 2^5,
    // d_2 = 2^3).
    // Each by its own check, not by the `M = 0` or round-count checks
    // that follow.
    refused_with(
        4,
        &first_fold(0, 2, 2, 1, vec![3]),
        ld,
        lde,
        FIRST_FOLD_ZERO,
    );
    refused_with(
        4,
        &first_fold(0, 2, 2, 1, vec![3, 3]),
        ld,
        lde,
        FIRST_FOLD_ZERO,
    );
    accepted(4, &first_fold(1, 2, 2, 1, vec![3, 3]), ld, lde);
    // log_first_folding + log_final_len ≥ log_degree refused, one below
    // accepted (r = 3, 1: a binary last fold).
    refused_with(4, &first_fold(4, 2, 2, 1, vec![]), ld, lde, NO_ROUND);
    refused_with(4, &first_fold(4, 2, 2, 1, vec![3]), ld, lde, NO_ROUND);
    refused_with(4, &first_fold(5, 2, 2, 1, vec![]), ld, lde, NO_ROUND);
    refused_with(
        4,
        &first_fold(usize::MAX, 2, 2, 1, vec![3]),
        ld,
        lde,
        NO_ROUND,
    );
    accepted(4, &first_fold(3, 2, 2, 1, vec![3]), ld, lde);
    // t_0 + s < d_1 with d_1 = d_0/k_0: k_0 = 2 gives d_1 = 2^5, so
    // t_0 + s = 32 refused, 31 accepted.
    refused(31, &first_fold(1, 2, 2, 1, vec![3, 3]), ld, lde);
    accepted(30, &first_fold(1, 2, 2, 1, vec![3, 3]), ld, lde);

    // log_folding = 1 refused, 2 accepted (the base).
    refused(4, &stir_params(1, 2, 1, vec![3, 3, 3]), ld, lde);
    refused(4, &stir_params(1, 2, 1, vec![3]), ld, lde);
    refused(4, &stir_params(0, 2, 1, vec![]), ld, lde);

    // M = 0 (log_final_len 4: r = 2) refused; log_final_len 3 (r = 2, 1,
    // a binary last fold) accepted.
    refused(4, &stir_params(2, 4, 1, vec![]), ld, lde);
    accepted(4, &stir_params(2, 3, 1, vec![3]), ld, lde);

    // round_queries of length M ± 1.
    refused(4, &stir_params(2, 2, 1, vec![]), ld, lde);
    refused(4, &stir_params(2, 2, 1, vec![3, 3]), ld, lde);

    // t_1 = 0 refused, 1 accepted; t_0 = 0 refused, 1 accepted.
    refused(4, &stir_params(2, 2, 1, vec![0]), ld, lde);
    accepted(4, &stir_params(2, 2, 1, vec![1]), ld, lde);
    refused(0, &base, ld, lde);
    accepted(1, &base, ld, lde);

    // t_M (no d bounds it) at most 2^24.
    accepted(4, &stir_params(2, 2, 1, vec![1 << 24]), ld, lde);
    refused(4, &stir_params(2, 2, 1, vec![(1 << 24) + 1]), ld, lde);

    // t_0 + s = d_1 = 16 refused, 15 accepted; in either summand.
    refused(15, &base, ld, lde);
    accepted(14, &base, ld, lde);
    refused(14, &stir_params(2, 2, 2, vec![3]), ld, lde);
    accepted(13, &stir_params(2, 2, 2, vec![3]), ld, lde);
    refused(16, &stir_params(2, 2, 0, vec![3]), ld, lde);
    accepted(15, &stir_params(2, 2, 0, vec![3]), ld, lde);
    // A later round: log_degree 8, r = 2, 2, 2, d_2 = 2^4; t_1 + s = 16.
    refused(4, &stir_params(2, 2, 1, vec![15, 3]), 8, 10);
    accepted(4, &stir_params(2, 2, 1, vec![14, 3]), 8, 10);
    // No overflow on t + s: s = usize::MAX is refused by the round rule;
    // t_0 = usize::MAX by the cap of 2^24 queries, before any sum.
    refused_with(
        4,
        &stir_params(2, 2, usize::MAX, vec![3]),
        ld,
        lde,
        "STIR needs t_{i-1} + s below d_i in every round",
    );
    refused_with(
        usize::MAX,
        &base,
        ld,
        lde,
        "STIR's query counts must be at most 2^24",
    );

    // A fold larger than the tested degree refused; the largest fold with
    // a round (log_folding = log_degree − log_final_len − 1: r = 5, 1,
    // d_1 = 2) accepted.
    refused(4, &stir_params(7, 0, 1, vec![]), ld, lde);
    refused(4, &stir_params(7, 0, 1, vec![3]), ld, lde);
    refused(4, &stir_params(usize::MAX, 0, 1, vec![3]), ld, lde);
    accepted(1, &stir_params(5, 0, 0, vec![1]), ld, lde);

    // log_final_len ≥ log_degree refused.
    refused(4, &stir_params(2, 6, 1, vec![]), ld, lde);

    // The blowup is at least 2 (§12.6): log_lde = log_degree refused.
    refused(4, &base, ld, ld);
    accepted(4, &base, ld, ld + 1);

    // The LDE coset is the one the blowup gives (`tree_leaves` and the
    // proofs read log_degree + log_blowup): another log_lde is refused.
    for (log_blowup, log_lde) in [(2, lde + 1), (2, lde - 1), (1, lde + 1), (3, lde)] {
        let b = bparams(log_blowup, 4);
        assert!(
            matches!(
                stir::check(&b, &base, ld, log_lde),
                Err(ConfigError::Iopp(_))
            ),
            "log_blowup {log_blowup}, log_lde {log_lde}"
        );
    }
    assert_eq!(stir::check(&bparams(2, 4), &base, ld, ld + 2), Ok(()));
}

/// `L_i` against `L_{i−1}^{k_{i−1}}`, by enumeration, for every round of
/// every configuration below on LDE cosets of `2^log_lde` points.
fn domains<F: TwoAdicField + PrimeField64>() {
    for log_lde in [8, 10] {
        for log_blowup in [1, 3] {
            let log_degree = log_lde - log_blowup;
            for (log_first_folding, log_folding, log_final_len) in [
                (2, 2, 0),
                (2, 2, 1),
                (3, 3, 0),
                (3, 3, 2),
                (4, 4, 0),
                (4, 4, 1),
                (1, 2, 0),
                (1, 4, 1),
                (2, 4, 0),
                (3, 4, 1),
                (1, 3, 2),
                (2, 3, 0),
            ] {
                let p = first_fold(log_first_folding, log_folding, log_final_len, 0, vec![]);
                let rounds = stir::rounds(log_lde, log_degree, &p);
                let l0: Coset<F> = stir::domain(log_lde, 0, &rounds);
                assert_eq!(l0, Coset::new(log_lde, ntt::default_shift::<F>()));
                for i in 1..rounds.len() {
                    let prev: Coset<F> = stir::domain(log_lde, i - 1, &rounds);
                    let li: Coset<F> = stir::domain(log_lde, i, &rounds);
                    assert_eq!(li.size(), (1 << log_lde) >> i);
                    assert_eq!(li.log_n(), rounds[i].log_n);
                    // s_i = s_{i−1}^{k_{i−1}} · ω_{N_{i−1}}, ω_{N_i} = ω_{N_{i−1}}².
                    let k = 1u64 << rounds[i - 1].log_fold;
                    assert_eq!(li.shift(), prev.shift().exp_u64(k) * prev.generator());
                    assert_eq!(li.generator(), prev.generator().square());
                    let folded: HashSet<u64> = prev
                        .elements()
                        .iter()
                        .map(|x| x.exp_u64(k).as_canonical_u64())
                        .collect();
                    assert_eq!(folded.len(), prev.size() >> rounds[i - 1].log_fold);
                    let points = li.elements();
                    assert_eq!(points.len(), li.size());
                    for x in points {
                        assert!(!x.is_zero(), "0 in L_{i}");
                        assert!(
                            !folded.contains(&x.as_canonical_u64()),
                            "L_{i} meets the folded L_{} (log_lde {log_lde}, {p:?})",
                            i - 1
                        );
                        assert!(li.contains(x));
                    }
                }
            }
        }
    }
}

#[test]
fn stir_domains_are_disjoint_from_the_folded_previous() {
    domains::<Goldilocks>();
    domains::<KoalaBear>();
}

#[test]
fn stir_config_elems_layout() {
    let p = first_fold(1, 4, 6, 1, vec![30, 20, 10]);
    assert_eq!(stir::config_elems_u64(&p), vec![1, 4, 6, 1, 30, 20, 10]);

    // In B's list: protocol 2, n_iopp = 4 + M, 13 + n_iopp elements.
    let config = config_of(
        &bparams(3, 38),
        Candidate::Stir,
        &stir::config_elems_u64(&p),
    );
    let values = config.values();
    assert_eq!(values.len(), BConfig::FIXED_LEN + 4 + 3);
    assert_eq!(values[0], 2);
    assert_eq!(values[3], 38);
    assert_eq!(values[12], 7);
    assert_eq!(&values[13..], &[1, 4, 6, 1, 30, 20, 10]);

    // The first fold is bound: two configurations that differ only in it
    // have different lists.
    let equal = first_fold(4, 4, 6, 1, vec![30, 20]);
    assert_eq!(stir::config_elems_u64(&equal), vec![4, 4, 6, 1, 30, 20]);
    assert_ne!(
        stir::config_elems_u64(&equal),
        stir::config_elems_u64(&first_fold(2, 4, 6, 1, vec![30, 20]))
    );

    // At least 18 elements: M ≥ 1.
    let one = stir_params(2, 0, 0, vec![7]);
    let config = config_of(
        &bparams(1, 9),
        Candidate::Stir,
        &stir::config_elems_u64(&one),
    );
    assert_eq!(config.values().len(), 18);
}

/// B's configuration list for the shared `b` and the candidate's elements
/// (extension degree 3).
fn config_of(b: &BParams, candidate: Candidate, iopp: &[u64]) -> BConfig {
    BConfig {
        candidate,
        k: 3,
        log_blowup: b.log_blowup,
        num_queries: b.num_queries,
        pow_lookup: b.pow.lookup,
        pow_ood: b.pow.ood,
        pow_batch: b.pow.batch,
        pow_commit: b.pow.commit,
        pow_query: b.pow.query,
        batching: b.batching,
        salt_elems: b.salt_elems,
        cap_height: b.cap_height,
        iopp_params: iopp.iter().map(|&x| x as usize).collect(),
    }
}

/// The index of the protocol string's length element: after items 1 and 2.
fn protocol_index<S: Suite>(id: StatementId) -> usize {
    1 + bytes_to_elems::<S::F>(id.name().as_bytes()).len()
        + 1
        + bytes_to_elems::<S::F>(S::NAME.as_bytes()).len()
}

fn binding_differs<S: Suite>()
where
    S::F: PrimeField64,
{
    let b = bparams(3, 38);
    let fri = config_of(&b, Candidate::Fri, &[4, 6, 1]);
    let stir = config_of(
        &b,
        Candidate::Stir,
        &stir::config_elems_u64(&stir_params(4, 6, 1, vec![38])),
    );
    let digest: Vec<S::F> = (0..S::DIGEST_LEN as u64).map(S::F::from_u64).collect();
    let msg = [7u8; 32];
    let id = StatementId::POL;
    let of = |c: &BConfig| binding::<S>(id, c, &digest, &[&msg]).expect("binding");
    let (f, s) = (of(&fri), of(&stir));
    let first = f
        .iter()
        .zip(&s)
        .position(|(x, y)| x != y)
        .expect("the bindings differ");
    let at = protocol_index::<S>(id);
    assert_eq!(first, at, "{}", S::NAME);
    // 24 bytes for FRI's protocol string, 25 for STIR's.
    assert_eq!(f[at], S::F::from_u64(24));
    assert_eq!(s[at], S::F::from_u64(25));
}

#[test]
fn stir_binding_differs_from_fri() {
    binding_differs::<GlP2>();
    binding_differs::<KbRpo>();
}

#[test]
fn stir_counts() {
    // log_degree 17, blowup 8: r = 4, 4, 3; |L_1| = 2^19, |L_2| = 2^18.
    let b = bparams(3, 38);
    let p = stir_params(4, 6, 1, vec![30, 20]);
    assert_eq!(stir::revealed_functionals(&b, &p, 17), 38 * 16);
    assert_eq!(stir::tree_leaves(&b, &p, 17), vec![1 << 15, 1 << 15]);

    // A first fold of 2: n_D = t_0·2.
    let p = first_fold(1, 4, 6, 1, vec![30, 20, 10]);
    assert_eq!(stir::revealed_functionals(&b, &p, 17), 38 * 2);
    assert_eq!(stir::input_leaf_arity(&p), 2);

    for (log_degree, log_first_folding, log_folding, log_final_len, r, _) in TABLE {
        for log_blowup in [1, 2, 3] {
            let m = r.len() - 1;
            let b = bparams(log_blowup, 11);
            let p = first_fold(log_first_folding, log_folding, log_final_len, 0, vec![1; m]);
            let log_lde = log_degree + log_blowup;
            assert_eq!(
                stir::revealed_functionals(&b, &p, log_degree),
                11 << r[0],
                "t_0·k_0"
            );
            assert_eq!(stir::input_leaf_arity(&p), 1 << r[0], "k_0");
            let expected: Vec<usize> = (1..=m).map(|i| 1 << (log_lde - i - r[i])).collect();
            assert_eq!(stir::tree_leaves(&b, &p, log_degree), expected);
        }
    }
}
