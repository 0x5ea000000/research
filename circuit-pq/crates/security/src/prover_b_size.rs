//! The expected size of a prover-B proof with FRI, part by part as spec
//! §12.4, §12.6 (*the proof*) and §12.7 (*Proof*) lay it out: base elements
//! at a fixed width (8 bytes on Goldilocks, 4 on KoalaBear), an extension
//! element its `k` coordinates, a digest its `D` elements, and the only
//! variable lengths, a multi-opening's leaf and sibling counts, as minimal
//! LEB128.
//!
//! - **Exact for the shape:** the caps (`2^{c'}` digests each: round 1, the
//!   LogUp trace if any, the quotient; each committed FRI layer), the proof
//!   of work (lookup, ood, batch, one per fold, query), the `N` openings at
//!   `ζ` and `ζ·g`, the final polynomial's `2^{log_final_len}` coefficients.
//! - **Expected:** a multi-opening of `q` uniform leaf indices of a tree of
//!   `L` leaves opens `L·(1 − (1 − 1/L)^q)` distinct leaves (each its
//!   contents and, in a private tree, its salt) and
//!   [`pq_prover_b::merkle::expected_siblings`] siblings, the one formula of
//!   both provers' size models. FRI's query `j` opens leaf `j mod (N_i/a_i)`
//!   of layer `i`, uniform too.
//!
//! The multi-openings are those of the input trees (the preprocessed tree
//! without salts, round 1 with the randomizer's `k` columns, the LogUp
//! trace, the quotient chunks; `a` rows per leaf) and of FRI's committed
//! layers (`a_i` points of `k` coordinates per leaf).
//!
//! With STIR ([`size_stir`], spec §12.8, *Openings and proof*) the IOPP's
//! parts are its round trees' (`ProofSize`'s `fri_*` fields): round `i`'s
//! cap (`2^{c'_i}` digests), its multi-opening at `t_i` uniform indices of
//! its `|L_i|/k_i` leaves (round `i + 1`'s shift queries, the final
//! queries for round `M`), each leaf `k_i` points of `k` coordinates and a
//! salt; the `s·M` out-of-domain replies; the proof of work at lookup, ood,
//! batch, the first fold, each round and the queries; the final polynomial's
//! `2^{log_final_len}` coefficients. The input trees are opened at `t_0`
//! uniform indices of `|K|/k_0` coset leaves.
//!
//! With WHIR ([`size_whir`], spec §12.9, *Openings and proof*) likewise: round
//! `i`'s tree (`i = 1, …, M − 1`) has its cap and a multi-opening at `t_i`
//! uniform indices of its `|L_i|/2^{k_i}` leaves (round `i + 1`'s shift
//! queries, the final queries for round `M − 1`), each leaf `2^{k_i}`
//! points of `k` coordinates and a salt; the replies are the `s·(M − 1)`
//! out-of-domain replies and the `2·(k_1 + … + k_{M−1})` sumcheck values;
//! the proof of work is lookup, ood, batch, the `k_0` witnesses of round 0,
//! `1 + k_i` per round, the queries. The input trees are opened at `t_0`
//! uniform indices of `|K|/2^{k_0}` coset leaves.

use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::iopp::stir::{self, StirParams};
use pq_prover_b::iopp::whir::{self, WhirParams};
use pq_prover_b::merkle::expected_siblings;
use pq_prover_b::stark::BParams;

use crate::prover_b::{self, Instance, IoppChoice};
use crate::size::varint;
use crate::{Error, Extension, HashConfig};

/// The expected bytes of a prover-B proof, by part.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ProofSize {
    /// The input trees' caps.
    pub caps: f64,
    /// The proof-of-work witnesses.
    pub pow: f64,
    /// The openings at `ζ` and `ζ·g`.
    pub ood: f64,
    /// The opened input leaves' contents.
    pub input_values: f64,
    /// Their salts.
    pub input_salts: f64,
    /// The input trees' sibling digests.
    pub input_merkle: f64,
    /// FRI's layer caps (STIR's round trees' with [`size_stir`]).
    pub fri_caps: f64,
    /// The opened layer (or round-tree) leaves' contents.
    pub fri_values: f64,
    /// Their salts.
    pub fri_salts: f64,
    /// The layers' (or round trees') sibling digests.
    pub fri_merkle: f64,
    /// The final polynomial.
    pub final_poly: f64,
    /// STIR's and WHIR's out-of-domain replies, and WHIR's sumcheck values
    /// (0 with FRI).
    pub iopp_replies: f64,
    /// The multi-openings' LEB128 counts.
    pub lengths: f64,
    /// The expected number of sibling digests of every multi-opening.
    pub merkle_digests: f64,
    /// The expected number of opened leaves of every multi-opening.
    pub opened_leaves: f64,
}

impl ProofSize {
    /// The whole proof, in expected bytes.
    pub fn total(&self) -> f64 {
        self.caps
            + self.pow
            + self.ood
            + self.input_values
            + self.input_salts
            + self.input_merkle
            + self.fri_caps
            + self.fri_values
            + self.fri_salts
            + self.fri_merkle
            + self.final_poly
            + self.lengths
            + self.iopp_replies
    }

    /// Adds one multi-opening of the IOPP's trees.
    fn add_iopp(&mut self, o: &Opening) {
        self.fri_values += o.values;
        self.fri_salts += o.salts;
        self.fri_merkle += o.merkle;
        self.add_counts(o);
    }

    /// Adds one multi-opening of the input trees.
    fn add_input(&mut self, o: &Opening) {
        self.input_values += o.values;
        self.input_salts += o.salts;
        self.input_merkle += o.merkle;
        self.add_counts(o);
    }

    fn add_counts(&mut self, o: &Opening) {
        self.lengths += o.lengths;
        self.merkle_digests += o.siblings;
        self.opened_leaves += o.leaves;
    }
}

/// The expected distinct leaves of `q` uniform indices into `2^log_leaves`.
fn distinct(log_leaves: usize, q: usize) -> f64 {
    let l = (log_leaves as f64).exp2();
    l * (1.0 - (1.0 - 1.0 / l).powf(q as f64))
}

/// One multi-opening's expected parts: (values, salts, siblings, lengths,
/// sibling count, leaf count), in bytes but the counts.
struct Opening {
    values: f64,
    salts: f64,
    merkle: f64,
    lengths: f64,
    siblings: f64,
    leaves: f64,
}

/// A multi-opening of `q` queries in a tree of `2^log_leaves` leaves of
/// `leaf_elems` base elements and `salt_elems` salt elements, cap `cap`.
fn opening(
    log_leaves: usize,
    cap: usize,
    q: usize,
    leaf_elems: usize,
    salt_elems: usize,
    elem: f64,
    digest: f64,
) -> Opening {
    let leaves = distinct(log_leaves, q);
    let siblings = expected_siblings(log_leaves, cap, q);
    Opening {
        values: leaves * leaf_elems as f64 * elem,
        salts: leaves * salt_elems as f64 * elem,
        merkle: siblings * digest,
        lengths: varint(leaves.round() as usize) + varint(siblings.round() as usize),
        siblings,
        leaves,
    }
}

/// The expected size of a proof of `instance` under `params` and `fri`,
/// with `ext` and the proof hash `hash` (its digest length).
///
/// # Errors
///
/// [`Error::NoHashTerm`] for a hash configuration without a hash term or
/// over another field, and the errors of [`Instance::dims`].
pub fn size(
    instance: &Instance,
    params: &BParams,
    fri: &FriParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<ProofSize, Error> {
    prover_b::hash_term(hash, ext)?;
    let d = instance.dims(params, fri, ext)?;
    let e = ext.field.element_bytes() as f64;
    let k = ext.degree;
    let ee = ext.element_bytes() as f64;
    let digest = hash.digest as f64 * e;
    let q = params.num_queries;
    let salt = params.salt_elems;
    let trees = instance.input_trees(k, d.chunks, salt);
    // The private trees' caps (the preprocessed cap is the verifier's).
    let private = trees.iter().filter(|t| t.salt_elems > 0).count();
    let mut s = ProofSize {
        caps: private as f64 * (d.cap_height as f64).exp2() * digest,
        // Lookup, ood, batch, one per fold, query.
        pow: (4 + d.layers.len()) as f64 * e,
        ood: d.n_batched as f64 * ee,
        final_poly: (fri.log_final_len as f64).exp2() * ee,
        ..ProofSize::default()
    };

    // The input trees (§12.6, step 14): base elements per row, salted.
    for tree in trees {
        let o = opening(
            d.log_leaves,
            d.cap_height,
            q,
            d.arity * tree.width,
            tree.salt_elems,
            e,
            digest,
        );
        s.add_input(&o);
    }

    // FRI's committed layers (§12.7): leaves of a_i points of k coordinates.
    for layer in d.layers.iter().filter(|l| l.committed) {
        let log_leaves = layer.log_leaves();
        let cap = layer.cap_height(params.cap_height);
        s.fri_caps += (cap as f64).exp2() * digest;
        let o = opening(log_leaves, cap, q, k << layer.log_arity, salt, e, digest);
        s.add_iopp(&o);
    }
    Ok(s)
}

/// The expected size of a proof of `instance` under `params` and STIR's
/// `stir` (module documentation), with `ext` and the proof hash `hash`.
///
/// # Errors
///
/// As [`size`], with [`Instance::dims_for`]'s errors.
pub fn size_stir(
    instance: &Instance,
    params: &BParams,
    stir: &StirParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<ProofSize, Error> {
    prover_b::hash_term(hash, ext)?;
    let d = instance.dims_for(params, &IoppChoice::Stir(stir.clone()), ext)?;
    let e = ext.field.element_bytes() as f64;
    let k = ext.degree;
    let ee = ext.element_bytes() as f64;
    let digest = hash.digest as f64 * e;
    let salt = params.salt_elems;
    let rounds = stir::rounds(d.log_lde, d.log_degree, stir);
    let m = rounds.len() - 1;
    let trees = instance.input_trees(k, d.chunks, salt);
    let private = trees.iter().filter(|t| t.salt_elems > 0).count();
    let mut s = ProofSize {
        caps: private as f64 * (d.cap_height as f64).exp2() * digest,
        // Lookup, ood, batch, the first fold, each round, the queries.
        pow: (m + 5) as f64 * e,
        ood: d.n_batched as f64 * ee,
        final_poly: (stir.log_final_len as f64).exp2() * ee,
        iopp_replies: (stir.ood_samples * m) as f64 * ee,
        ..ProofSize::default()
    };
    for tree in trees {
        let o = opening(
            d.log_leaves,
            d.cap_height,
            params.num_queries,
            d.arity * tree.width,
            tree.salt_elems,
            e,
            digest,
        );
        s.add_input(&o);
    }
    // Round i's tree, opened at t_i indices (round i + 1's shift queries,
    // the final queries for round M).
    for (r, &t) in rounds[1..].iter().zip(&stir.round_queries) {
        let cap = r.cap_height(params.cap_height);
        s.fri_caps += (cap as f64).exp2() * digest;
        let o = opening(r.log_leaves(), cap, t, k << r.log_fold, salt, e, digest);
        s.add_iopp(&o);
    }
    Ok(s)
}

/// The expected size of a proof of `instance` under `params` and WHIR's
/// `whir` (module documentation), with `ext` and the proof hash `hash`.
///
/// # Errors
///
/// As [`size`], with [`Instance::dims_for`]'s errors.
pub fn size_whir(
    instance: &Instance,
    params: &BParams,
    whir: &WhirParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<ProofSize, Error> {
    prover_b::hash_term(hash, ext)?;
    let d = instance.dims_for(params, &IoppChoice::Whir(whir.clone()), ext)?;
    let e = ext.field.element_bytes() as f64;
    let k = ext.degree;
    let ee = ext.element_bytes() as f64;
    let digest = hash.digest as f64 * e;
    let salt = params.salt_elems;
    let rounds = whir::rounds(d.log_lde, d.log_degree, whir);
    let later = &rounds[1..];
    let sumcheck: usize = later.iter().map(|r| r.log_fold).sum();
    let commit_pows = rounds[0].log_fold + later.len() + sumcheck;
    let trees = instance.input_trees(k, d.chunks, salt);
    let private = trees.iter().filter(|t| t.salt_elems > 0).count();
    let mut s = ProofSize {
        caps: private as f64 * (d.cap_height as f64).exp2() * digest,
        // Lookup, ood, batch, the commit witnesses, the queries.
        pow: (4 + commit_pows) as f64 * e,
        ood: d.n_batched as f64 * ee,
        final_poly: (whir.log_final_len as f64).exp2() * ee,
        iopp_replies: (whir.ood_samples * later.len() + 2 * sumcheck) as f64 * ee,
        ..ProofSize::default()
    };
    for tree in trees {
        let o = opening(
            d.log_leaves,
            d.cap_height,
            params.num_queries,
            d.arity * tree.width,
            tree.salt_elems,
            e,
            digest,
        );
        s.add_input(&o);
    }
    // Round i's tree, opened at t_i indices (round i + 1's shift queries,
    // the final queries for round M − 1).
    for (r, &t) in later.iter().zip(&whir.round_queries[1..]) {
        let cap = r.cap_height(params.cap_height);
        s.fri_caps += (cap as f64).exp2() * digest;
        let o = opening(r.log_leaves(), cap, t, k << r.log_fold, salt, e, digest);
        s.add_iopp(&o);
    }
    Ok(s)
}
