//! The instance shape: what of the AIR and its commitments the soundness
//! terms and the proof size depend on.

use p3_batch_stark::security::num_batched_openings;
use p3_uni_stark::OpeningShape;
use pq_air::AirSuite;
use pq_circuit::Circuit;

/// The LogUp argument of an instance (Plonky3's `p3-lookup`, packed as the
/// batch STARK packs it).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LogUp {
    /// Packed fraction columns; the permutation trace has one more (the
    /// accumulator), each an extension element.
    pub columns: usize,
    /// Denominators per row, summed over the columns.
    pub interactions: usize,
    /// The widest tuple.
    pub max_message_width: usize,
    /// Of [`Self::interactions`], the row-0 tuples of the wire bus (a public
    /// value or a constant, multiplicity `first·n`): the same denominator on
    /// every row, counted once in the fingerprint term.
    pub row0_interactions: usize,
    /// Plonky3's LogUp multiplicity weight, `Σ` of the declared per-row count
    /// bounds ([`pq_circuit::Circuit::logup_count_weight`]): the per-row
    /// count the zero-denominator term of zero knowledge charges
    /// ([`crate::zk::ZkTerms::logup_zero_denominator`]).
    pub count_weight: usize,
}

/// The committed columns, or only their count in the opening batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Columns {
    /// Only the number of batched `(column, point)` pairs is known (security
    /// review §4.1's reference instance). Enough for soundness, not for the
    /// size.
    Batched(usize),
    /// The committed matrices of a batch-STARK instance.
    Committed {
        /// Main columns.
        main: usize,
        /// Whether the next main row is read (opened at `ζ·g` too).
        main_next: bool,
        /// Preprocessed columns.
        prep: usize,
        /// Whether the next preprocessed row is read.
        prep_next: bool,
    },
}

/// An instance as the batch STARK proves it, ZK-randomized: heights are those
/// committed (the trace height `h` doubled to `2h` by the hiding PCS).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Instance {
    /// `log2` of the committed trace height (Plonky3's degree bits: `2h` in
    /// zero knowledge).
    pub log_trace: usize,
    /// Constraints combined with the powers of one challenge (ALI's `C`).
    pub n_constraints: usize,
    /// The largest constraint degree.
    pub degree: usize,
    /// Committed quotient chunks (the ZK doubling included).
    pub quotient_chunks: usize,
    /// Opening points per column (DEEP's `max_combo`: 2 for `ζ` and `ζ·g`).
    pub opening_points: usize,
    /// `log2` of every distinct committed trace height. More than one means
    /// the FRI inputs join at several heights (the multi-height penalty).
    pub heights: Vec<usize>,
    /// The LogUp argument, if any.
    pub lookups: Option<LogUp>,
    /// The committed columns.
    pub columns: Columns,
}

impl Instance {
    /// The instance of `circuit` under a configuration with (`zk`) or without
    /// zero knowledge: Plonky3's degree bits (`log2 h + zk`), the constraint
    /// system as the batch STARK packs and folds it.
    ///
    /// One committed height, by construction: the circuit is one AIR
    /// instance, and under prover A every committed matrix — the trace and
    /// the LogUp permutation trace (`2h` rows), the zero-interleaved
    /// preprocessed trace, the quotient chunks and the randomizer — is
    /// committed at `2h·blowup`, so `heights` has one entry and the
    /// multi-height penalty never applies here. A multi-instance batch
    /// would need its own constructor.
    ///
    /// Only `zk = true` describes a proof [`crate::assess`] and
    /// [`crate::zk::terms`] can score: both treat every instance as a
    /// zero-knowledge one (the hiding PCS's batch count, the mask height
    /// `2^{log_trace − 1}`). `zk = false` gives the non-ZK shape, for
    /// comparison only.
    pub fn from_circuit<S: AirSuite>(circuit: &Circuit<S>, zk: bool) -> Self {
        let shape = circuit.shape();
        let cs = circuit.constraint_shape(zk);
        let log_trace = shape.rows.trailing_zeros() as usize + usize::from(zk);
        Self {
            log_trace,
            n_constraints: cs.constraints,
            degree: cs.max_degree,
            quotient_chunks: cs.quotient_chunks,
            // The permutation trace is always opened at both points.
            opening_points: if cs.main_next || cs.preprocessed_next || cs.lookups > 0 {
                2
            } else {
                1
            },
            heights: vec![log_trace],
            lookups: (cs.lookups > 0).then_some(LogUp {
                columns: cs.lookups,
                interactions: cs.interactions,
                max_message_width: cs.max_message_width,
                row0_interactions: circuit.row0_tuples(),
                count_weight: usize::try_from(circuit.logup_count_weight())
                    .expect("the weight is below p"),
            }),
            columns: Columns::Committed {
                main: shape.main,
                main_next: cs.main_next,
                prep: shape.prep,
                prep_next: cs.preprocessed_next,
            },
        }
    }

    /// The functions batched by the opening challenge (`N`): one per
    /// committed column and opening point, the `ext_degree`-wide quotient
    /// chunks, the randomizer and the `num_random_codewords` random columns of
    /// every private matrix (`p3_batch_stark::num_batched_openings`, hiding
    /// opening shape).
    pub fn n_batched(&self, ext_degree: usize, num_random_codewords: usize) -> usize {
        match self.columns {
            Columns::Batched(n) => n,
            Columns::Committed {
                main,
                main_next,
                prep,
                prep_next,
            } => num_batched_openings(
                main,
                main_next,
                prep,
                prep_next,
                self.quotient_chunks,
                self.lookups.map_or(0, |l| l.columns),
                ext_degree,
                OpeningShape::hiding(num_random_codewords),
            ),
        }
    }

    /// `log2 h`, the trace height before the zero-knowledge doubling: the
    /// LogUp domain and the mask height (every instance the calculator
    /// scores is a zero-knowledge one, [`Self::from_circuit`]).
    pub fn log_rows(&self) -> usize {
        self.log_trace.saturating_sub(1)
    }

    /// Whether the FRI inputs have several heights (Plonky3's FRI bounds
    /// assume one committed height).
    pub fn multi_height(&self) -> bool {
        let mut h = self.heights.clone();
        h.sort_unstable();
        h.dedup();
        h.len() > 1
    }
}
