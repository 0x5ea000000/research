//! The expected size of a prover-A proof: Plonky3's batch-STARK proof under
//! the hiding FRI PCS, serialized with `postcard` (field elements at fixed
//! width: 8 bytes on Goldilocks, 4 on KoalaBear; lengths as varints), part by
//! part as the proof structs lay it out.
//!
//! The only random quantity is the number of Merkle digests a pruned
//! multi-opening sends: for `q` uniform queries into a binary tree of height
//! `t` with a cap of height `c`, a digest is sent at level `ℓ` for each parent
//! with exactly one queried child, whose expected number is
//! `Σ_{ℓ<t−c} 2^{t−ℓ}·((1 − 2^{ℓ−t})^q − (1 − 2^{ℓ+1−t})^q)`. Every other
//! part is exact for the shape.
//!
//! Opening rounds of a zero-knowledge proof, in order: the randomizer
//! (`D + r` columns), the main trace (`w + r`), the quotient chunks (each
//! `D + r`), the preprocessed trace (`w_p`, public salts, no random columns)
//! and the LogUp permutation trace (`(lookups + 1)·D + r`), `r` the random
//! codewords. The FRI layers commit `arity` extension elements per leaf.

use crate::hash::HashConfig;
use crate::zk::ZkShape;
use crate::{Columns, Error, Extension, FriShape, Instance};

/// The expected bytes of a proof, by part.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ProofSize {
    /// The commitments: main, permutation, quotient, randomizer caps.
    pub commitments: f64,
    /// The out-of-domain openings (at `ζ`, and `ζ·g` where read) and the
    /// LogUp terminal.
    pub ood: f64,
    /// The random codewords' openings (the hiding PCS's first proof part).
    pub random_openings: f64,
    /// The opened rows of the committed matrices, every query.
    pub input_values: f64,
    /// Their salts, every query and matrix.
    pub input_salts: f64,
    /// Their pruned Merkle multi-proofs.
    pub input_merkle: f64,
    /// The FRI layer commitments.
    pub fri_commits: f64,
    /// The FRI sibling values, every query and layer.
    pub fri_siblings: f64,
    /// The FRI layers' salts.
    pub fri_salts: f64,
    /// The FRI layers' pruned Merkle multi-proofs.
    pub fri_merkle: f64,
    /// The final polynomial.
    pub final_poly: f64,
    /// The proof-of-work witnesses.
    pub pow: f64,
    /// Container lengths and the degree bits.
    pub other: f64,
    /// The expected number of Merkle digests in all pruned multi-proofs (the
    /// input trees' and the FRI layers'), the only random count.
    pub merkle_digests: f64,
}

impl ProofSize {
    /// The whole proof, in expected bytes.
    pub fn total(&self) -> f64 {
        self.commitments
            + self.ood
            + self.random_openings
            + self.input_values
            + self.input_salts
            + self.input_merkle
            + self.fri_commits
            + self.fri_siblings
            + self.fri_salts
            + self.fri_merkle
            + self.final_poly
            + self.pow
            + self.other
    }
}

/// Bytes of a varint (`postcard` lengths), the same count as a minimal
/// LEB128 length (prover B's lengths).
pub(crate) fn varint(n: usize) -> f64 {
    let mut bytes = 1;
    let mut v = n >> 7;
    while v > 0 {
        bytes += 1;
        v >>= 7;
    }
    bytes as f64
}

/// The expected distinct leaves of `q` uniform indices into `2^log_leaves`:
/// `L·(1 − (1 − 1/L)^q)`, the one formula of the size models that deduplicate
/// opened leaves (prover B's and prover C's).
pub(crate) fn distinct(log_leaves: usize, q: usize) -> f64 {
    let l = (log_leaves as f64).exp2();
    l * (1.0 - (1.0 - 1.0 / l).powf(q as f64))
}

/// The expected number of digests of a pruned multi-opening of `q` uniform
/// queries in a binary tree of height `t` below a cap of height `cap`:
/// [`pq_prover_b::merkle::expected_siblings`], the one formula of both
/// provers' size models.
pub fn expected_digests(t: usize, q: usize, cap: usize) -> f64 {
    pq_prover_b::merkle::expected_siblings(t, cap, q)
}

/// The expected serialized size of a zero-knowledge proof of `instance` under
/// `fri`, `ext`, `hash` and `zk`.
///
/// # Errors
///
/// [`Error::InvalidShape`] for an instance known only by its batch count
/// ([`Columns::Batched`]), and every error of [`super::assess`] (the same
/// checks: the hash configuration and its field, the instance, the FRI
/// shape, the salts and random codewords).
pub fn size(
    instance: &Instance,
    fri: &FriShape,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<ProofSize, Error> {
    crate::regimes::validate(instance, fri, ext, hash, zk)?;
    let Columns::Committed {
        main,
        main_next,
        prep,
        prep_next,
    } = instance.columns
    else {
        return Err(Error::InvalidShape(
            "the size needs the committed columns".into(),
        ));
    };
    let e = ext.field.element_bytes() as f64;
    let ee = ext.element_bytes() as f64;
    let d = ext.degree;
    let digest = hash.digest as f64 * e;
    let r = zk.num_random_codewords;
    let salt = zk.salt_elems;
    let q = fri.num_queries;
    let qf = q as f64;
    let lookups = instance.lookups.map(|l| l.columns);
    let perm_ext = lookups.map_or(0, |l| l + 1);
    let chunks = instance.quotient_chunks;
    let log_lde = instance.log_trace + fri.log_blowup;
    let cap = |tree: usize| {
        let n = 1usize << fri.cap_height.min(tree);
        varint(n) + n as f64 * digest
    };
    let ext_vec = |n: usize| varint(n) + n as f64 * ee;
    let option = |some: bool, inner: f64| 1.0 + if some { inner } else { 0.0 };
    let mut s = ProofSize {
        // BatchCommitments: main, Option<permutation>, quotient, Option<random>.
        commitments: 3.0 * cap(log_lde) + option(lookups.is_some(), cap(log_lde)) + 1.0,
        // BatchOpenedValues: one instance; trace, preprocessed, quotient
        // chunks, randomizer, permutation at both points; then the LogUp
        // terminal.
        ood: varint(1)
            + ext_vec(main)
            + option(main_next, ext_vec(main))
            + option(prep > 0, ext_vec(prep) + option(prep_next, ext_vec(prep)))
            + varint(chunks)
            + chunks as f64 * ext_vec(d)
            + option(true, ext_vec(d))
            + 2.0 * ext_vec(perm_ext * d)
            + varint(1)
            + option(lookups.is_some(), ee),
        ..ProofSize::default()
    };

    // The opening rounds: (matrix widths, points per matrix, random values
    // per point, salted).
    let mut rounds: Vec<(Vec<usize>, usize, usize)> = vec![
        (vec![d + r], 1, r),
        (vec![main + r], if main_next { 2 } else { 1 }, r),
        (vec![d + r; chunks], 1, r),
    ];
    if prep > 0 {
        rounds.push((vec![prep], if prep_next { 2 } else { 1 }, 0));
    }
    if lookups.is_some() {
        rounds.push((vec![perm_ext * d + r], 2, r));
    }

    // The hiding PCS's random openings: per round, matrix and point.
    s.random_openings = varint(rounds.len())
        + rounds
            .iter()
            .map(|(widths, points, values)| {
                varint(widths.len())
                    + widths.len() as f64 * (varint(*points) + *points as f64 * ext_vec(*values))
            })
            .sum::<f64>();

    // FRI input openings: per round, the opened rows and the multi-proof
    // (salts per query and matrix, pruned digests).
    let input_digests = expected_digests(log_lde, q, fri.cap_height);
    s.other += varint(rounds.len());
    for (widths, _, _) in &rounds {
        let m = widths.len();
        let row: f64 = widths.iter().map(|&w| varint(w) + w as f64 * e).sum();
        s.input_values += varint(q) + qf * (varint(m) + row);
        s.input_salts += varint(q) + qf * (varint(m) + m as f64 * (varint(salt) + salt as f64 * e));
        s.input_merkle += varint(input_digests.round() as usize) + input_digests * digest;
        s.merkle_digests += input_digests;
    }

    // The commit phase: one layer per fold round.
    let schedule = fri.fold_schedule(log_lde);
    let mut height = log_lde;
    s.fri_commits = varint(schedule.len());
    s.other += varint(schedule.len());
    for &log_arity in &schedule {
        height -= log_arity;
        let siblings = (1usize << log_arity) - 1;
        s.fri_commits += cap(height);
        s.fri_siblings += varint(q) + qf * ext_vec(siblings);
        s.fri_salts += varint(q) + qf * (varint(1) + varint(salt) + salt as f64 * e);
        let k = expected_digests(height, q, fri.cap_height);
        s.fri_merkle += varint(k.round() as usize) + k * digest;
        s.merkle_digests += k;
    }
    s.final_poly = ext_vec(1 << fri.log_final_poly_len);

    // Witnesses: FRI batch, one per fold round (and its length), query; the
    // batch STARK's lookup (an option) and out-of-domain.
    s.pow = e * (2.0 + schedule.len() as f64)
        + varint(schedule.len())
        + option(lookups.is_some(), e)
        + e;
    // The degree bits.
    s.other += varint(1) + varint(instance.log_trace);
    Ok(s)
}
