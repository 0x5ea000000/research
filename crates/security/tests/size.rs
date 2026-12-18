//! The proof-size model against real zero-knowledge PoL proofs, every suite
//! and extension of prover A, at the like-for-like baseline (security review §4.8).
//!
//! Everything but the Merkle multi-proofs is exact for the shape; the number
//! of pruned digests depends on how the query indices collide. The test
//! therefore checks the model exactly once the digests are set aside, and the
//! whole model within 5 % (the digest count's spread is about 2 %), at the
//! baseline FRI shape and at another arity, final length and cap height. The
//! entropy is fixed, so each proof, its query indices and its size are the
//! same on every run: a failure is the model's, not a rare draw's.

use p3_field::extension::{
    BinomialExtensionField, CubicTrinomialExtensionField, QuinticTrinomialExtensionField,
};
use p3_field::{BasedVectorSpace, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_circuit::statements::encoding::{pol_public_values, pol_witness};
use pq_circuit::statements::pol::pol_circuit;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::retry::{Challenges, prove_until_good};
use pq_prover::{StatementId, ZkConfig, ZkParams};
use pq_security::{Extension, FriShape, HashConfig, Instance, ZkShape, size};
use pq_statements::vectors::read_vectors;

type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
type Gl5 = BinomialExtensionField<Goldilocks, 5>;
type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;
type Kb8 = BinomialExtensionField<KoalaBear, 8>;

/// The entropy of every attempt.
const ENTROPY: [u8; 32] = [1; 32];

macro_rules! pol_size {
    ($name:ident, $suite:ty, $ef:ty, $w:literal, $d:literal, $salt:literal $(, $shape:expr)?) => {
        #[test]
        #[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
        fn $name() {
            type S = $suite;
            type F = <S as Suite>::F;
            let ext = Extension::of(
                <F as PrimeField64>::ORDER_U64,
                <$ef as BasedVectorSpace<F>>::DIMENSION,
            )
            .expect("a known extension");
            let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../vectors")
                .join(<S as Suite>::STATEMENT_NAME);
            let v = read_vectors::<S>(&dir).expect("vectors");
            let circuit = pol_circuit::<S>();
            let publics = pol_public_values::<S>(&v.pol.public, &v.pol.outputs).expect("publics");
            let witness = pol_witness::<S>(&v.pol.witness);
            #[allow(unused_mut)]
            let mut params = ZkParams::baseline(ext.degree);
            $($shape(&mut params);)?
            let zk = ZkConfig::<S, $ef, $w, $d, $salt>::new(StatementId::POL, params);
            let key = zk.setup_key(&circuit).expect("setup");
            let (proof, _) = prove_until_good(
                &zk,
                &circuit,
                &key,
                &publics,
                &witness,
                &[&v.pol.public.msg],
                || Ok(ENTROPY),
                Challenges::is_good,
            )
            .expect("proof");
            let actual = postcard::to_allocvec(&proof).expect("bytes").len() as f64;
            let fri = &proof.opening_proof.1;
            let digests: usize = fri
                .input_openings
                .iter()
                .map(|o| o.opening_proof.1.sibling_hashes.len())
                .chain(
                    fri.commit_phase_openings
                        .iter()
                        .map(|s| s.opening_proof.1.sibling_hashes.len()),
                )
                .sum();

            let model = size::size(
                &Instance::from_circuit(&circuit, true),
                &FriShape::from(&params),
                ext,
                &HashConfig::of_suite::<S>(),
                &ZkShape::of::<S>(&params),
            )
            .expect("size");
            let digest_bytes = ($d * ext.field.element_bytes()) as f64;
            let total = model.total();
            println!(
                "{} {:?}{} (arity 2^{}, final 2^{}, cap {}): model {:.0} B, measured {actual:.0} B ({:+.2} %); digests {:.1} expected, {digests} sent",
                <S as Suite>::NAME,
                ext.field,
                ext.degree,
                params.max_log_arity,
                params.log_final_poly_len,
                params.cap_height,
                total,
                100.0 * (total - actual) / actual,
                model.merkle_digests,
            );
            // Exact once the random digest count is set aside: the varint
            // lengths of the 19 digest lists may differ by a byte each.
            let fixed_model = total - model.merkle_digests * digest_bytes;
            let fixed_actual = actual - digests as f64 * digest_bytes;
            assert!(
                (fixed_model - fixed_actual).abs() <= 20.0,
                "fixed parts: model {fixed_model}, measured {fixed_actual}"
            );
            assert!(
                (total - actual).abs() / actual < 0.05,
                "model {total}, measured {actual}"
            );
        }
    };
}

pol_size!(gl_p2_gl3, GlP2, Gl3, 12, 4, 3);
pol_size!(gl_p2_gl5, GlP2, Gl5, 12, 4, 3);
pol_size!(gl_rpo_gl3, GlRpo, Gl3, 12, 4, 3);
pol_size!(gl_rpo_gl5, GlRpo, Gl5, 12, 4, 3);
pol_size!(kb_p2_kb5, KbP2, Kb5, 24, 9, 5);
pol_size!(kb_p2_kb8, KbP2, Kb8, 24, 9, 5);
pol_size!(kb_rpo_kb5, KbRpo, Kb5, 24, 9, 5);
pol_size!(kb_rpo_kb8, KbRpo, Kb8, 24, 9, 5);

/// Another FRI shape (the FRI shape sweep's axes): arity 8, final polynomial 4, cap 2.
fn shape(p: &mut ZkParams) {
    p.max_log_arity = 3;
    p.log_final_poly_len = 2;
    p.cap_height = 2;
}

pol_size!(gl_p2_gl3_shape, GlP2, Gl3, 12, 4, 3, shape);
pol_size!(kb_p2_kb5_shape, KbP2, Kb5, 24, 9, 5, shape);

/// The widest corner of the sweep axes: arity 16, final polynomial 32,
/// cap 4 (the layer and cap-clamp terms there).
fn wide(p: &mut ZkParams) {
    p.max_log_arity = 4;
    p.log_final_poly_len = 5;
    p.cap_height = 4;
}

pol_size!(gl_rpo_gl3_wide, GlRpo, Gl3, 12, 4, 3, wide);
pol_size!(kb_rpo_kb5_wide, KbRpo, Kb5, 24, 9, 5, wide);

/// `size` runs `assess`'s checks: a hash over another field, too few random
/// codewords, no salt are errors, not a size.
#[test]
fn size_validates_as_assess() {
    use pq_security::{Error, assess};
    let params = ZkParams::baseline(5);
    let inst = Instance::from_circuit(&pol_circuit::<KbP2>(), true);
    let fri = FriShape::from(&params);
    let ext = Extension::KB5;
    let zk = ZkShape::of::<KbP2>(&params);
    let kb = HashConfig::of_suite::<KbP2>();
    assert!(size::size(&inst, &fri, ext, &kb, &zk).is_ok());
    let gl = HashConfig::of_suite::<GlP2>();
    let few = ZkShape {
        num_random_codewords: ext.degree - 1,
        ..zk
    };
    let unsalted = ZkShape {
        salt_elems: 0,
        ..zk
    };
    for (what, hash, zk) in [
        ("another field", &gl, zk),
        ("random codewords below D", &kb, few),
        ("no salt", &kb, unsalted),
    ] {
        let sized = size::size(&inst, &fri, ext, hash, &zk);
        let assessed = assess(&inst, &fri, ext, hash, &zk);
        assert!(
            matches!(sized, Err(Error::NoHashTerm(_) | Error::InvalidShape(_))),
            "{what}: {sized:?}"
        );
        assert_eq!(
            format!("{:?}", sized.err()),
            format!("{:?}", assessed.err()),
            "{what}"
        );
    }
}
