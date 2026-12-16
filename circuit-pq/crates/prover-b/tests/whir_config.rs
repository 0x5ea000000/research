//! Tests of WHIR's configuration (spec §12.9): its rounds, domains, checks,
//! contract values and binding elements.
//!
//! - `rounds` halves the domain each round and cuts the last fold so that
//!   the final polynomial has `2^log_final_len` coefficients;
//! - every `L_i` (`i ≥ 1`) is disjoint from `L_{i−1}^{2^{k_{i−1}}}`, by
//!   enumeration on Goldilocks and KoalaBear;
//! - `check` refuses each broken rule with `Err`, never a panic, and
//!   accepts the configuration one step inside each limit; it accepts
//!   `t_{i−1} + s ≥ d_i`, which WHIR, unlike STIR, does not refuse;
//! - `input_leaf_arity = 2^{k_0}`, `revealed_functionals = t_0·2^{k_0}`,
//!   and the round trees have `|L_i|/2^{k_i}` leaves, `i = 1, …, M − 1`;
//! - the configuration elements are `[k_0, k, log_final_len, s, t_0, …,
//!   t_{M−1}]`.

use std::collections::HashSet;

use p3_field::{PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_prover_b::iopp::whir::{self, MAX_QUERIES, RoundDims, WhirParams};
use pq_prover_b::{BParams, Batching, ConfigError, PowSites};

/// WHIR's parameters.
fn params(
    log_first_folding: usize,
    log_folding: usize,
    log_final_len: usize,
    ood_samples: usize,
    round_queries: Vec<usize>,
) -> WhirParams {
    WhirParams {
        log_first_folding,
        log_folding,
        log_final_len,
        ood_samples,
        round_queries,
    }
}

/// Shared parameters with blowup `2^log_blowup` and `num_queries = t_0`.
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

#[test]
fn whir_rounds_halve_the_domain() {
    let p = params(1, 4, 6, 1, vec![20, 20, 20]);
    let rounds = whir::rounds(17, 13, &p);
    let dims = |log_domain, log_degree, log_fold| RoundDims {
        log_domain,
        log_degree,
        log_fold,
    };
    assert_eq!(
        rounds,
        vec![dims(17, 13, 1), dims(16, 12, 4), dims(15, 8, 2)]
    );
    // 13 − 1 − 4 − 2 = 6 = log_final_len.
    let last = rounds.last().expect("three folds");
    assert_eq!(last.log_degree - last.log_fold, 6);
    assert_eq!(whir::check(&bparams(4, 20), &p, 13, 17), Ok(()));

    // More shapes: the first fold is its own, the later ones full but the
    // last, every round's domain half the previous one.
    for log_degree in 4..=18 {
        for k0 in 1..=4 {
            for k in 1..=4 {
                for lfl in 0..=7 {
                    let p = params(k0, k, lfl, 1, vec![]);
                    let rounds = whir::rounds(log_degree + 3, log_degree, &p);
                    if k0 + lfl > log_degree {
                        assert!(rounds.is_empty(), "{log_degree}/{k0}/{k}/{lfl}");
                        continue;
                    }
                    assert_eq!(rounds[0].log_fold, k0);
                    let mut log_d = log_degree;
                    for (i, r) in rounds.iter().enumerate() {
                        assert_eq!(r.log_domain, log_degree + 3 - i);
                        assert_eq!(r.log_degree, log_d);
                        assert!(r.log_fold >= 1);
                        if i > 0 && i + 1 < rounds.len() {
                            assert_eq!(r.log_fold, k);
                        }
                        log_d -= r.log_fold;
                    }
                    assert_eq!(log_d, lfl, "{log_degree}/{k0}/{k}/{lfl}");
                }
            }
        }
    }
}

/// Enumerates `L_i` and `L_{i−1}^{2^{k_{i−1}}}` and asserts that they are
/// disjoint and that `L_i` has `|K|/2^i` points, none of them `0`.
fn disjoint<F: TwoAdicField + PrimeField64>(log_lde: usize, log_degree: usize, p: &WhirParams) {
    let rounds = whir::rounds(log_lde, log_degree, p);
    assert!(!rounds.is_empty());
    let points = |i: usize| -> Vec<F> { whir::domain::<F>(log_lde, i, &rounds).elements() };
    for i in 1..rounds.len() {
        let here: Vec<F> = points(i);
        assert_eq!(here.len(), 1 << (log_lde - i));
        assert!(here.iter().all(|x| !x.is_zero()));
        let here: HashSet<u64> = here.iter().map(PrimeField64::as_canonical_u64).collect();
        let folded: HashSet<u64> = points(i - 1)
            .into_iter()
            .map(|x| x.exp_power_of_2(rounds[i - 1].log_fold).as_canonical_u64())
            .collect();
        assert_eq!(
            folded.len(),
            1 << (log_lde - (i - 1) - rounds[i - 1].log_fold)
        );
        assert!(
            here.is_disjoint(&folded),
            "L_{i} meets the folded L_{} ({p:?})",
            i - 1
        );
    }
}

#[test]
fn whir_domains_are_disjoint_from_the_folded_domain() {
    for (k0, k, lfl) in [(1, 4, 2), (2, 3, 1), (3, 1, 0), (4, 2, 3), (1, 1, 0)] {
        let p = params(k0, k, lfl, 1, vec![]);
        disjoint::<Goldilocks>(12, 9, &p);
        disjoint::<KoalaBear>(12, 9, &p);
    }
    // L_0 is K, the LDE coset of §12.6.
    let p = params(1, 4, 6, 1, vec![]);
    let rounds = whir::rounds(17, 13, &p);
    let l0 = whir::domain::<Goldilocks>(17, 0, &rounds);
    assert_eq!(l0.size(), 1 << 17);
    assert_eq!(l0.shift(), pq_prover_b::ntt::default_shift::<Goldilocks>());
}

/// Asserts that `check` refuses `p` with a WHIR refusal, without panicking.
fn refused(b: &BParams, p: &WhirParams, log_degree: usize, log_lde: usize) {
    let got = std::panic::catch_unwind(|| whir::check(b, p, log_degree, log_lde));
    assert!(
        matches!(got, Ok(Err(ConfigError::Iopp(_)))),
        "{p:?} ({b:?}, log_degree {log_degree}, log_lde {log_lde}): {got:?}"
    );
}

#[test]
fn whir_configuration_refused() {
    // log_degree 13 on 2^17 points: folds 1, 4, 2 (M = 3), degrees
    // d_1 = 2^12, d_2 = 2^8.
    let (ld, lde) = (13, 17);
    let b = bparams(4, 20);
    let ok = params(1, 4, 6, 1, vec![20, 20, 20]);
    assert_eq!(whir::check(&b, &ok, ld, lde), Ok(()));

    // log_first_folding = 0, log_folding = 0.
    refused(&b, &params(0, 4, 6, 1, vec![20, 20, 20]), ld, lde);
    refused(&b, &params(1, 0, 6, 1, vec![20, 20, 20]), ld, lde);
    // log_final_len > log_degree; a first fold past the final length.
    refused(&b, &params(1, 4, 14, 1, vec![20]), ld, lde);
    refused(&b, &params(4, 4, 10, 1, vec![20]), ld, lde);
    assert_eq!(
        whir::check(&b, &params(3, 4, 10, 1, vec![20]), ld, lde),
        Ok(()),
        "one fold, the final polynomial at once (M = 1)"
    );
    // No out-of-domain sample.
    refused(&b, &params(1, 4, 6, 0, vec![20, 20, 20]), ld, lde);
    // round_queries of another length than M.
    refused(&b, &params(1, 4, 6, 1, vec![20, 20]), ld, lde);
    refused(&b, &params(1, 4, 6, 1, vec![20, 20, 20, 20]), ld, lde);
    // t_0 other than num_queries.
    refused(&b, &params(1, 4, 6, 1, vec![21, 20, 20]), ld, lde);
    // A zero query count, a t_i above MAX_QUERIES, usize::MAX queries.
    refused(&b, &params(1, 4, 6, 1, vec![20, 0, 20]), ld, lde);
    refused(
        &b,
        &params(1, 4, 6, 1, vec![20, MAX_QUERIES + 1, 20]),
        ld,
        lde,
    );
    refused(&b, &params(1, 4, 6, 1, vec![20, 20, usize::MAX]), ld, lde);
    refused(
        &bparams(4, usize::MAX),
        &params(1, 4, 6, 1, vec![usize::MAX, 20, 20]),
        ld,
        lde,
    );
    refused(&b, &params(1, 4, 6, usize::MAX, vec![20, 20, 20]), ld, lde);
    // t_{i−1} + s at or above d_i is accepted: WHIR has no quotient (STIR's
    // rule, §12.8), so a round may carry more constraints than f̂_i has
    // coefficients. Round 2 has d_2 = 2^8: t_1 + s at d_2 − 1, d_2 and far
    // above, through t_1 and through s.
    for (s, t1) in [(1, 254), (1, 255), (1, 4096), (236, 20), (4096, 20)] {
        assert_eq!(
            whir::check(&b, &params(1, 4, 6, s, vec![20, t1, 20]), ld, lde),
            Ok(()),
            "s = {s}, t_1 = {t1}"
        );
    }
    // Both counts at their 2^24 limit.
    assert_eq!(
        whir::check(
            &b,
            &params(1, 4, 6, MAX_QUERIES, vec![20, MAX_QUERIES, 20]),
            ld,
            lde
        ),
        Ok(())
    );
    // A small instance: log_degree 6, folds 1, 4, 1 (M = 3), d_2 = 2, so
    // t_1 + s = 2 = d_2.
    let small = params(1, 4, 0, 1, vec![1, 1, 1]);
    assert_eq!(whir::rounds(9, 6, &small).len(), 3);
    assert_eq!(whir::check(&bparams(3, 1), &small, 6, 9), Ok(()));
    // An LDE size that disagrees with the blowup; a blowup of 1.
    refused(&b, &ok, ld, lde + 1);
    refused(&bparams(0, 20), &ok, ld, ld);
    // A fold larger than the tested degree.
    refused(&b, &params(1, 14, 6, 1, vec![20, 20]), ld, lde);
    // Extreme values never panic.
    refused(&b, &params(usize::MAX, 4, 6, 1, vec![20]), ld, lde);
    refused(&b, &params(1, usize::MAX, 6, 1, vec![20]), ld, lde);
    refused(&b, &params(1, 4, usize::MAX, 1, vec![20]), ld, lde);
    refused(&bparams(usize::MAX, 20), &ok, ld, lde);
    refused(&b, &ok, usize::MAX, lde);
}

#[test]
fn whir_configuration_refused_by_field() {
    let p = params(1, 4, 6, 1, vec![20, 20, 20]);
    // KoalaBear: 2^24 points at most (two-adicity 24), so every index has
    // at most 24 bits; an LDE coset beyond it is refused.
    let b = bparams(11, 20);
    assert_eq!(whir::check_for::<KoalaBear>(&b, &p, 13, 24), Ok(()));
    let b = bparams(12, 20);
    assert!(matches!(
        whir::check(&b, &p, 13, 25),
        Ok(()) | Err(ConfigError::Iopp(_))
    ));
    assert!(matches!(
        whir::check_for::<KoalaBear>(&b, &p, 13, 25),
        Err(ConfigError::Domain { .. })
    ));
    assert_eq!(whir::check_for::<Goldilocks>(&b, &p, 13, 25), Ok(()));
    // A KoalaBear round tree of more index bits than the input trees, and
    // of 24 at most.
    let p = params(4, 1, 3, 1, vec![10; 7]);
    let rounds = whir::rounds(24, 13, &p);
    assert_eq!(rounds.len(), 7);
    assert!(rounds[1].log_domain - rounds[1].log_fold > 24 - 4);
    assert_eq!(
        whir::check_for::<KoalaBear>(&bparams(11, 10), &p, 13, 24),
        Ok(())
    );
}

#[test]
fn whir_contract_values() {
    let b = bparams(4, 20);
    for (k0, k, lfl) in [(1, 4, 6), (2, 4, 6), (3, 2, 5), (4, 1, 5)] {
        let p = params(k0, k, lfl, 1, vec![20; 32]);
        let rounds = whir::rounds(17, 13, &p);
        let m = rounds.len();
        let p = params(k0, k, lfl, 1, vec![20; m]);
        assert_eq!(whir::check(&b, &p, 13, 17), Ok(()), "{p:?}");
        assert_eq!(whir::input_leaf_arity(&p), 1 << k0);
        assert_eq!(whir::revealed_functionals(&b, &p, 13), 20 << k0);
        let leaves = whir::tree_leaves(&b, &p, 13);
        assert_eq!(leaves.len(), m - 1);
        for (i, &l) in leaves.iter().enumerate() {
            let r = rounds[i + 1];
            assert_eq!(l, 1 << (r.log_domain - r.log_fold), "{p:?}, tree {i}");
        }
    }
    // The main shape at log_degree 13, blowup 16.
    let p = params(1, 4, 6, 1, vec![20, 20, 20]);
    assert_eq!(whir::tree_leaves(&b, &p, 13), vec![1 << 12, 1 << 13]);
    // Saturating: a first fold that does not fit.
    let p = params(usize::MAX, 4, 6, 1, vec![20]);
    assert_eq!(whir::input_leaf_arity(&p), 0);
    assert_eq!(whir::revealed_functionals(&b, &p, 13), usize::MAX);
}

#[test]
fn whir_config_elems_layout() {
    let p = params(1, 4, 6, 2, vec![38, 21, 17]);
    assert_eq!(whir::config_elems_u64(&p), vec![1, 4, 6, 2, 38, 21, 17]);
    let p = params(3, 2, 0, 1, vec![5]);
    assert_eq!(whir::config_elems_u64(&p), vec![3, 2, 0, 1, 5]);
    // Every element of an accepted configuration is far below both primes.
    let elems = whir::config_elems_u64(&params(4, 4, 7, 1, vec![MAX_QUERIES; 3]));
    assert!(elems.iter().all(|&e| e < KoalaBear::ORDER_U64));
    assert!(elems.iter().all(|&e| e < Goldilocks::ORDER_U64));
    let _ = Goldilocks::ONE;
}
