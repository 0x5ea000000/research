//! The low-degree test of the DEEP polynomial (spec §12.6, *The IOPP
//! contract*): each candidate of prover B (§12.7 FRI, §12.8 STIR, §12.9
//! WHIR) is one [`Iopp`].
//!
//! The STARK layer hands the IOPP the DEEP polynomial `f` as its values on
//! the LDE coset `K = s·⟨ω⟩` (`s` = [`crate::ntt::default_shift`]), in the
//! NTT's stored (bit-reversed) row order, with the degree bound
//! `2^log_degree`, `|K| = 2^{log_degree + log_blowup}`. The IOPP returns its
//! proof and the query positions: leaf indices of the input trees (§12.3
//! numbering), each leaf `a` = [`Iopp::input_leaf_arity`] points. The
//! verifier asks the STARK layer for `f` at those positions through a
//! callback, which opens the input trees and returns `a` values per
//! position, in leaf order (position `u` of leaf `j` is the point of
//! natural index `j + rev(u)·|K|/a`).

use pq_primitives::Suite;
use pq_prover::ProofRng;

use crate::encode::{DecodeError, Reader, Writer};
use crate::field::BExt;
use crate::stark::{BParams, VerifyError};
use crate::{Candidate, ConfigError, Transcript};

#[doc(hidden)]
pub mod fold;
pub mod fri;
pub mod stir;
pub mod whir;

/// The verifier's input callback: `f` at the points of the positions given
/// (`a` values per position, in leaf order), from the input openings.
pub type Input<'a, EF> = dyn FnMut(&[usize]) -> Result<Vec<EF>, VerifyError> + 'a;

/// A low-degree test of prover B (module documentation), over the suite `S`
/// and the challenge field `EF`. `BParams` holds the parameters every
/// candidate shares (blowup, queries, proof-of-work sites, cap height,
/// salts); `Params` the candidate's own.
pub trait Iopp<S: Suite, EF: BExt<S::F>> {
    /// The candidate's own parameters.
    type Params: Clone + core::fmt::Debug + Send + Sync;
    /// The candidate's proof.
    type Proof: Clone + core::fmt::Debug;

    /// The candidate (its protocol string and element, spec §12.2).
    fn candidate() -> Candidate;

    /// The candidate's configuration elements (`iopp_params` of §12.2).
    fn config_elems(p: &Self::Params) -> Vec<S::F>;

    /// The rows of each input-tree leaf (`1` without coset leaves).
    fn input_leaf_arity(p: &Self::Params) -> usize;

    /// The candidate's own configuration checks, at configuration time.
    ///
    /// # Errors
    ///
    /// A [`ConfigError`] for a configuration the candidate refuses.
    fn check(
        b: &BParams,
        p: &Self::Params,
        log_degree: usize,
        log_lde: usize,
    ) -> Result<(), ConfigError>;

    /// `n_D` of spec §12.6: an upper bound on the number of distinct points
    /// of `K` at which the queries open the input trees (`a` per position).
    /// The functionals the IOPP reveals about `f` itself (its layers, final
    /// polynomial) are covered by the randomizer and are not counted.
    fn revealed_functionals(b: &BParams, p: &Self::Params, log_degree: usize) -> usize;

    /// The leaf count of each of the candidate's own salted trees (the salt
    /// rule D4 counts them with the input trees).
    fn tree_leaves(b: &BParams, p: &Self::Params, log_degree: usize) -> Vec<usize>;

    /// The points of `f` the prover reads: the first ones of `K` in stored
    /// order, all of `K` unless the candidate says otherwise. The STARK
    /// layer computes the DEEP codeword on these points only.
    fn codeword_len(b: &BParams, _p: &Self::Params, log_degree: usize) -> usize {
        1 << (log_degree + b.log_blowup)
    }

    /// Proves that `f`, of which `codeword` holds the first
    /// [`codeword_len`](Self::codeword_len) points of `K` (stored order) or
    /// more, is of degree `< 2^log_degree`, drawing the salts of its trees
    /// from `salts`; returns the proof and the query positions (leaf
    /// indices).
    fn prove(
        b: &BParams,
        p: &Self::Params,
        codeword: &[EF],
        log_degree: usize,
        transcript: &mut Transcript<S>,
        salts: &mut ProofRng<S>,
    ) -> (Self::Proof, Vec<usize>);

    /// Verifies `proof`; `input` returns `f` at the points of the positions
    /// it is given (`a` values per position, in leaf order) and must be
    /// called once.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`] for a rejected proof, never a panic.
    fn verify(
        b: &BParams,
        p: &Self::Params,
        proof: &Self::Proof,
        log_degree: usize,
        transcript: &mut Transcript<S>,
        input: &mut Input<'_, EF>,
    ) -> Result<(), VerifyError>;

    /// Encodes `proof` (spec §12.4).
    fn encode(proof: &Self::Proof, w: &mut Writer<S>);

    /// Decodes a proof of the configuration.
    ///
    /// # Errors
    ///
    /// A [`DecodeError`] for bytes that are not such a proof.
    fn decode(
        b: &BParams,
        p: &Self::Params,
        log_degree: usize,
        r: &mut Reader<'_, S>,
    ) -> Result<Self::Proof, DecodeError>;
}
