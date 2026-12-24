//! An attempt's generators and draws (prover C's, spec §14.5, with BLAKE3 as
//! the hedge).
//!
//! The attempt's root is ChaCha12 (`rand`'s `StdRng`) seeded with BLAKE3 in
//! `derive_key` mode over
//!
//! `binding ‖ attempt ‖ public values ‖ witness ‖ entropy`,
//!
//! each part length-prefixed: the binding's items exactly as the transcript
//! absorbs them, the attempt counter (8 bytes LE), the public values and the
//! witness one byte per bit, and 32 bytes of fresh operating-system entropy.
//! A broken entropy source therefore leaves the stream unpredictable to
//! anyone without the witness, and two attempts or two statements never share
//! a stream.
//!
//! The root only seeds the forks, `2n + 2` generators, one per purpose and
//! stage, each with its next 32 bytes, in the order of [`Forks`]'s fields.

use rand::rngs::{StdRng, SysRng};
use rand::{Rng, RngExt, SeedableRng, TryRng};

use crate::field::{EF, K};

/// The hedge's `derive_key` context.
const HEDGE: &str = "logos prover-d v1 rng hedge";

/// The generators of one attempt.
pub struct Forks {
    /// `ξ̄`, `ξ`, `σ_in`, then the ring-switching mask.
    pub reduction: StdRng,
    /// Stage `i`'s mask tuple, then its seeds row by row.
    pub stages: Vec<StdRng>,
    /// The pads of the code switches, stages `1, …, n − 1`.
    pub pads: Vec<StdRng>,
    /// The mask row `g`.
    pub base_case: StdRng,
    /// Every tree's salts, tree by tree and leaf by leaf.
    pub salts: StdRng,
}

impl Forks {
    /// The generators of attempt `attempt` (from 0) on `stages` stages.
    pub fn new(
        binding: &[Vec<u8>],
        attempt: u64,
        publics: &[bool],
        witness: &[bool],
        entropy: &[u8; 32],
        stages: usize,
    ) -> Self {
        let mut hedge = blake3::Hasher::new_derive_key(HEDGE);
        let mut part = |bytes: &[u8]| {
            hedge.update(&(bytes.len() as u64).to_le_bytes());
            hedge.update(bytes);
        };
        let bytes = |bits: &[bool]| bits.iter().map(|&b| u8::from(b)).collect::<Vec<u8>>();
        binding.iter().for_each(|item| part(item));
        part(&attempt.to_le_bytes());
        part(&bytes(publics));
        part(&bytes(witness));
        part(entropy);
        let mut root = StdRng::from_seed(*hedge.finalize().as_bytes());
        let mut fork = || StdRng::from_seed(root.random());
        Self {
            reduction: fork(),
            stages: (0..stages).map(|_| fork()).collect(),
            pads: (1..stages).map(|_| fork()).collect(),
            base_case: fork(),
            salts: fork(),
        }
    }
}

/// 32 bytes from the operating system.
///
/// # Errors
///
/// The source's error.
pub fn os_entropy() -> Result<[u8; 32], String> {
    let mut entropy = [0u8; 32];
    SysRng
        .try_fill_bytes(&mut entropy)
        .map_err(|e| format!("operating-system entropy: {e}"))?;
    Ok(entropy)
}

/// A uniform element of `K`.
pub fn k(rng: &mut StdRng) -> K {
    K::new(rng.next_u64())
}

/// A uniform element of `EF`, its three coordinates in order.
pub fn ef(rng: &mut StdRng) -> EF {
    EF::new(core::array::from_fn(|_| k(rng)))
}

/// `n` uniform elements of `EF`.
pub fn efs(rng: &mut StdRng, n: usize) -> Vec<EF> {
    (0..n).map(|_| ef(rng)).collect()
}
