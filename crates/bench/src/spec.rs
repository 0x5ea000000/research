//! The axes of the matrix and the identifier of a row ([`Spec`]).

use pq_prover::StatementId;
use pq_prover_b::Batching;
use pq_security::{Extension, HashConfig, Regime};

/// The prover a row is proven with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Prover {
    /// Prover A (`pq-prover`, Plonky3's STARK in zero knowledge).
    A,
    /// Prover A2 (`pq-prover-a2`, Plonky3's FRI and Merkle trees, unpatched,
    /// around prover B's masks, quotient chunks and encoding).
    A2,
    /// Prover B with its FRI candidate (`pq-prover-b`).
    BFri,
    /// Prover B with its STIR candidate (`pq-prover-b`).
    BStir,
    /// Prover B with its WHIR candidate (`pq-prover-b`).
    BWhir,
    /// Prover C (`pq-prover-c`, R1CS with the zero-knowledge reduction and
    /// WHIR of ePrint 2026/391). Not in [`Prover::ALL`].
    C,
}

impl Prover {
    /// Every prover but C, in table order: the comparators of one another's
    /// tables and of prover C's, which none of theirs compares with.
    pub const ALL: [Self; 5] = [Self::A, Self::A2, Self::BFri, Self::BStir, Self::BWhir];

    /// The name on the command line and the prefix of A2's and B's row keys.
    pub const fn name(self) -> &'static str {
        match self {
            Self::A => "a",
            Self::A2 => "a2",
            Self::BFri => "b-fri",
            Self::BStir => "b-stir",
            Self::BWhir => "b-whir",
            Self::C => "c",
        }
    }

    /// The prover named `name`, prover C included.
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .chain([Self::C])
            .find(|p| p.name() == name)
    }

    /// The name in the documents' tables.
    pub const fn label(self) -> &'static str {
        match self {
            Self::A => "prover A",
            Self::A2 => "A2",
            Self::BFri => "B-FRI",
            Self::BStir => "B-STIR",
            Self::BWhir => "B-WHIR",
            Self::C => "C",
        }
    }

    /// The stem of its CSV of the four suites (in `docs/benchmarks`):
    /// committed, but prover C's, which its run writes.
    pub const fn csv_stem(self) -> &'static str {
        match self {
            Self::A => crate::fast_report::CSV_STEM,
            Self::A2 => crate::rows_a2::A2_CSV_STEM,
            Self::BFri => crate::rows_b::CSV_STEM,
            Self::BStir => crate::rows_stir::STIR_CSV_STEM,
            Self::BWhir => crate::rows_whir::WHIR_CSV_STEM,
            Self::C => crate::rows_c::C_CSV_STEM,
        }
    }

    /// Whether it is prover B (any candidate).
    pub const fn is_b(self) -> bool {
        matches!(self, Self::BFri | Self::BStir | Self::BWhir)
    }

    /// `Ok` if the prover takes `suite_ext`: KB⁶ ([`SuiteExt::SEXTIC`]) is
    /// prover B's (spec §12.2) and prover C's (spec §14.2), every other one
    /// is every prover's.
    ///
    /// # Errors
    ///
    /// Prover A or A2 with KB⁶: the refusal, in words.
    pub fn check_takes(self, suite_ext: SuiteExt) -> Result<(), String> {
        if self.is_b() || self == Self::C || !SuiteExt::SEXTIC.contains(&suite_ext) {
            return Ok(());
        }
        let name = if self == Self::A { "A" } else { "A2" };
        Err(format!("prover {name} does not take KB⁶"))
    }

    /// The refusal of [`Self::check_takes`] if the prover takes none of
    /// `held` (prover A or A2 and suites over KB⁶ alone), `None` if it takes
    /// one of them or `held` is empty.
    pub fn takes_none(self, held: &[SuiteExt]) -> Option<String> {
        let mut refusals = held.iter().map(|s| self.check_takes(*s));
        let first = refusals.next()?.err()?;
        refusals.all(|r| r.is_err()).then_some(first)
    }

    /// Whether it is a prover-B candidate with a first fold of its own and
    /// out-of-domain samples per round (STIR, WHIR): its keys end with the
    /// first fold, its records carry `log_first_folding`, `ood_samples`,
    /// `round_queries`, `round_m` and the IOPP's parts as `b_iopp_*`.
    pub const fn has_rounds(self) -> bool {
        matches!(self, Self::BStir | Self::BWhir)
    }
}

/// A batching's name in the CSV (column `batching`).
pub const fn batching_name(batching: Batching) -> &'static str {
    match batching {
        Batching::Powers => "powers",
        Batching::Independent => "independent",
    }
}

/// The batching named `name`.
pub fn batching_from_name(name: &str) -> Option<Batching> {
    [Batching::Powers, Batching::Independent]
        .into_iter()
        .find(|b| batching_name(*b) == name)
}

/// The statements, PoQ in each role (one circuit serves the three).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Statement {
    /// ZKTransfer (spec §6), four active inputs and eight outputs.
    ZkTransfer,
    /// PoL (spec §7).
    Pol,
    /// PoQ (spec §8), core role.
    PoqCore,
    /// PoQ, leader role.
    PoqLeader,
    /// PoQ, proof-of-work role.
    PoqPow,
}

/// The circuit a statement is proven with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CircuitKind {
    /// `transfer_circuit`.
    Transfer,
    /// `pol_circuit`.
    Pol,
    /// `poq_circuit` (every role).
    Poq,
}

impl Statement {
    /// Every statement, in table order.
    pub const ALL: [Self; 5] = [
        Self::ZkTransfer,
        Self::Pol,
        Self::PoqCore,
        Self::PoqLeader,
        Self::PoqPow,
    ];

    /// The PoQ roles, in the order of the test vectors.
    pub const POQ: [Self; 3] = [Self::PoqCore, Self::PoqLeader, Self::PoqPow];

    /// The name printed in the tables.
    pub const fn name(self) -> &'static str {
        match self {
            Self::ZkTransfer => "ZKTransfer",
            Self::Pol => "PoL",
            Self::PoqCore => "PoQ Core",
            Self::PoqLeader => "PoQ Leader",
            Self::PoqPow => "PoQ Pow",
        }
    }

    /// The statement named `name`.
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|s| s.name() == name)
    }

    /// Its circuit.
    pub const fn circuit(self) -> CircuitKind {
        match self {
            Self::ZkTransfer => CircuitKind::Transfer,
            Self::Pol => CircuitKind::Pol,
            Self::PoqCore | Self::PoqLeader | Self::PoqPow => CircuitKind::Poq,
        }
    }

    /// The statement ID the transcript binds (spec §2.6 O6).
    pub const fn id(self) -> StatementId {
        match self.circuit() {
            CircuitKind::Transfer => StatementId::ZK_TRANSFER,
            CircuitKind::Pol => StatementId::POL,
            CircuitKind::Poq => StatementId::POQ,
        }
    }

    /// The index of a PoQ role in the test vectors.
    pub const fn poq_index(self) -> Option<usize> {
        match self {
            Self::PoqCore => Some(0),
            Self::PoqLeader => Some(1),
            Self::PoqPow => Some(2),
            _ => None,
        }
    }
}

/// A suite with the challenge extension it is proven over: the six suites
/// of spec §1, GL³ and GL⁵ on Goldilocks, KB⁵ and KB⁸ on KoalaBear (security
/// review §4.2: the extensions Plonky3 provides that can reach 128 bits),
/// and, for provers B and C only, KB⁶ on KoalaBear (spec §12.2, §14.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SuiteExt {
    /// gl-p2 over GL³.
    GlP2Gl3,
    /// gl-p2 over GL⁵.
    GlP2Gl5,
    /// gl-rpo over GL³.
    GlRpoGl3,
    /// gl-rpo over GL⁵.
    GlRpoGl5,
    /// kb-p2 over KB⁵.
    KbP2Kb5,
    /// kb-p2 over KB⁸.
    KbP2Kb8,
    /// kb-rpo over KB⁵.
    KbRpoKb5,
    /// kb-rpo over KB⁸.
    KbRpoKb8,
    /// gl-rpo-p2 over GL³.
    GlRpoP2Gl3,
    /// gl-rpo-p2 over GL⁵.
    GlRpoP2Gl5,
    /// kb-rpo-p2 over KB⁵.
    KbRpoP2Kb5,
    /// kb-rpo-p2 over KB⁸.
    KbRpoP2Kb8,
    /// kb-p2 over KB⁶ (provers B and C only).
    KbP2Kb6,
    /// kb-rpo over KB⁶ (provers B and C only).
    KbRpoKb6,
    /// kb-rpo-p2 over KB⁶ (provers B and C only).
    KbRpoP2Kb6,
}

impl SuiteExt {
    /// The four suites that hash statements and proofs with one permutation
    /// and their extensions, in table order: the row sets of a matrix run
    /// without `--suites`, those of the committed CSVs.
    pub const ALL: [Self; 8] = [
        Self::GlP2Gl3,
        Self::GlP2Gl5,
        Self::GlRpoGl3,
        Self::GlRpoGl5,
        Self::KbP2Kb5,
        Self::KbP2Kb8,
        Self::KbRpoKb5,
        Self::KbRpoKb8,
    ];

    /// The two mixed suites (RPO statements, Poseidon2 proofs) and their
    /// extensions, in table order; not in [`Self::ALL`]: a matrix run builds
    /// their rows when `--suites` selects them ([`Self::select`]).
    pub const MIXED: [Self; 4] = [
        Self::GlRpoP2Gl3,
        Self::GlRpoP2Gl5,
        Self::KbRpoP2Kb5,
        Self::KbRpoP2Kb8,
    ];

    /// The three KoalaBear suites over KB⁶, in table order: provers B's and C's
    /// ([`Prover::check_takes`]), in neither [`Self::ALL`], [`Self::MIXED`]
    /// nor [`Self::every`]. A matrix run builds their rows when `--suites`
    /// names `kb6` ([`Self::select`]).
    pub const SEXTIC: [Self; 3] = [Self::KbP2Kb6, Self::KbRpoKb6, Self::KbRpoP2Kb6];

    /// Every suite and extension that every prover takes: [`Self::ALL`],
    /// then [`Self::MIXED`].
    pub fn every() -> impl Iterator<Item = Self> {
        Self::ALL.into_iter().chain(Self::MIXED)
    }

    /// Every suite and extension a row can be of, in table order:
    /// [`Self::every`], then [`Self::SEXTIC`].
    pub fn known() -> impl Iterator<Item = Self> {
        Self::every().chain(Self::SEXTIC)
    }

    /// The suite names, in table order (each once).
    pub fn suite_names() -> Vec<&'static str> {
        let mut names: Vec<&'static str> = Vec::new();
        for s in Self::every() {
            if !names.contains(&s.suite()) {
                names.push(s.suite());
            }
        }
        names
    }

    /// The suites and extensions `--suites <list>` selects: those of the
    /// named suites (both extensions of each), or [`Self::every`] for `all`;
    /// for `kb6`, [`Self::SEXTIC`], which no other name selects. In table
    /// order whatever the order of the list. Without `--suites` a matrix run
    /// builds [`Self::ALL`].
    ///
    /// # Errors
    ///
    /// An empty list, or a name that is no suite's: the error lists the
    /// valid names.
    pub fn select(list: &str) -> Result<Vec<Self>, String> {
        let names: Vec<&str> = list.split(',').map(str::trim).collect();
        let valid = Self::suite_names();
        if let Some(bad) = names
            .iter()
            .find(|n| !["all", "kb6"].contains(n) && !valid.contains(n))
        {
            return Err(format!(
                "--suites: unknown suite {bad:?} (valid: {},all,kb6)",
                valid.join(",")
            ));
        }
        Ok(Self::known()
            .filter(|s| {
                if Self::SEXTIC.contains(s) {
                    names.contains(&"kb6")
                } else {
                    names.contains(&"all") || names.contains(&s.suite())
                }
            })
            .collect())
    }

    /// The suites and extensions of the model checks among `suites`: per
    /// field, the first of the field in table order (gl-p2 GL³ and kb-p2
    /// KB⁵ for [`Self::ALL`], the fastest to prove).
    pub fn model_check(suites: &[Self]) -> Vec<Self> {
        [
            pq_security::BaseField::Goldilocks,
            pq_security::BaseField::KoalaBear,
        ]
        .into_iter()
        .filter_map(|field| suites.iter().copied().find(|s| s.ext().field == field))
        .collect()
    }

    /// The suite's name (`Suite::NAME`).
    pub const fn suite(self) -> &'static str {
        match self {
            Self::GlP2Gl3 | Self::GlP2Gl5 => "gl-p2",
            Self::GlRpoGl3 | Self::GlRpoGl5 => "gl-rpo",
            Self::KbP2Kb5 | Self::KbP2Kb6 | Self::KbP2Kb8 => "kb-p2",
            Self::KbRpoKb5 | Self::KbRpoKb6 | Self::KbRpoKb8 => "kb-rpo",
            Self::GlRpoP2Gl3 | Self::GlRpoP2Gl5 => "gl-rpo-p2",
            Self::KbRpoP2Kb5 | Self::KbRpoP2Kb6 | Self::KbRpoP2Kb8 => "kb-rpo-p2",
        }
    }

    /// The suite with its extension as the tables print them (`kb-p2 KB⁵`).
    pub fn label(self) -> String {
        format!(
            "{} {}",
            self.suite(),
            crate::report::ext_label(self.ext_name())
        )
    }

    /// The suite of its statements over the same extension: itself, but
    /// the RPO parent for a mixed suite (`Suite::STATEMENT_NAME`). Its
    /// circuits, and so their instances, are the parent's.
    pub const fn statement(self) -> Self {
        match self {
            Self::GlRpoP2Gl3 => Self::GlRpoGl3,
            Self::GlRpoP2Gl5 => Self::GlRpoGl5,
            Self::KbRpoP2Kb5 => Self::KbRpoKb5,
            Self::KbRpoP2Kb8 => Self::KbRpoKb8,
            Self::KbRpoP2Kb6 => Self::KbRpoKb6,
            Self::GlP2Gl3 => Self::GlP2Gl3,
            Self::GlP2Gl5 => Self::GlP2Gl5,
            Self::GlRpoGl3 => Self::GlRpoGl3,
            Self::GlRpoGl5 => Self::GlRpoGl5,
            Self::KbP2Kb5 => Self::KbP2Kb5,
            Self::KbP2Kb8 => Self::KbP2Kb8,
            Self::KbRpoKb5 => Self::KbRpoKb5,
            Self::KbRpoKb8 => Self::KbRpoKb8,
            Self::KbP2Kb6 => Self::KbP2Kb6,
            Self::KbRpoKb6 => Self::KbRpoKb6,
        }
    }

    /// A mixed suite's parents over the same extension: its statement suite
    /// (the RPO suite of its field, [`Self::statement`]) and the Poseidon2
    /// suite of its field, whose permutation hashes its proofs (`gl-rpo-p2`:
    /// `gl-rpo` and `gl-p2`; `kb-rpo-p2`: `kb-rpo` and `kb-p2`). `None` for
    /// the four suites of [`Self::ALL`], and over KB⁶, whose rows stand next
    /// to the same suite's over the other extensions ([`Self::siblings`]).
    pub const fn parents(self) -> Option<[Self; 2]> {
        match self {
            Self::GlRpoP2Gl3 => Some([Self::GlRpoGl3, Self::GlP2Gl3]),
            Self::GlRpoP2Gl5 => Some([Self::GlRpoGl5, Self::GlP2Gl5]),
            Self::KbRpoP2Kb5 => Some([Self::KbRpoKb5, Self::KbP2Kb5]),
            Self::KbRpoP2Kb8 => Some([Self::KbRpoKb8, Self::KbP2Kb8]),
            Self::GlP2Gl3
            | Self::GlP2Gl5
            | Self::GlRpoGl3
            | Self::GlRpoGl5
            | Self::KbP2Kb5
            | Self::KbP2Kb8
            | Self::KbRpoKb5
            | Self::KbRpoKb8
            | Self::KbP2Kb6
            | Self::KbRpoKb6
            | Self::KbRpoP2Kb6 => None,
        }
    }

    /// The same suite over KB⁵ and over KB⁸, for a suite over KB⁶
    /// ([`Self::SEXTIC`]); `None` for the others.
    pub const fn siblings(self) -> Option<[Self; 2]> {
        match self {
            Self::KbP2Kb6 => Some([Self::KbP2Kb5, Self::KbP2Kb8]),
            Self::KbRpoKb6 => Some([Self::KbRpoKb5, Self::KbRpoKb8]),
            Self::KbRpoP2Kb6 => Some([Self::KbRpoP2Kb5, Self::KbRpoP2Kb8]),
            Self::GlP2Gl3
            | Self::GlP2Gl5
            | Self::GlRpoGl3
            | Self::GlRpoGl5
            | Self::KbP2Kb5
            | Self::KbP2Kb8
            | Self::KbRpoKb5
            | Self::KbRpoKb8
            | Self::GlRpoP2Gl3
            | Self::GlRpoP2Gl5
            | Self::KbRpoP2Kb5
            | Self::KbRpoP2Kb8 => None,
        }
    }

    /// The challenge extension.
    pub const fn ext(self) -> Extension {
        match self {
            Self::GlP2Gl3 | Self::GlRpoGl3 | Self::GlRpoP2Gl3 => Extension::GL3,
            Self::GlP2Gl5 | Self::GlRpoGl5 | Self::GlRpoP2Gl5 => Extension::GL5,
            Self::KbP2Kb5 | Self::KbRpoKb5 | Self::KbRpoP2Kb5 => Extension::KB5,
            Self::KbP2Kb6 | Self::KbRpoKb6 | Self::KbRpoP2Kb6 => Extension::KB6,
            Self::KbP2Kb8 | Self::KbRpoKb8 | Self::KbRpoP2Kb8 => Extension::KB8,
        }
    }

    /// The extension's name in the tables.
    pub const fn ext_name(self) -> &'static str {
        match self {
            Self::GlP2Gl3 | Self::GlRpoGl3 | Self::GlRpoP2Gl3 => "GL3",
            Self::GlP2Gl5 | Self::GlRpoGl5 | Self::GlRpoP2Gl5 => "GL5",
            Self::KbP2Kb5 | Self::KbRpoKb5 | Self::KbRpoP2Kb5 => "KB5",
            Self::KbP2Kb6 | Self::KbRpoKb6 | Self::KbRpoP2Kb6 => "KB6",
            Self::KbP2Kb8 | Self::KbRpoKb8 | Self::KbRpoP2Kb8 => "KB8",
        }
    }

    /// The suite and extension named `suite`, `ext` ([`Self::known`]).
    pub fn from_names(suite: &str, ext: &str) -> Option<Self> {
        Self::known().find(|s| s.suite() == suite && s.ext_name() == ext)
    }

    /// The proof-hash configuration prover A runs for the suite (spec §1.5),
    /// from the suite's own sizes.
    pub fn hash(self) -> HashConfig {
        use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
        match self.suite() {
            "gl-p2" => HashConfig::of_suite::<GlP2>(),
            "gl-rpo" => HashConfig::of_suite::<GlRpo>(),
            "kb-p2" => HashConfig::of_suite::<KbP2>(),
            "gl-rpo-p2" => HashConfig::of_suite::<GlRpoP2>(),
            "kb-rpo-p2" => HashConfig::of_suite::<KbRpoP2>(),
            _ => HashConfig::of_suite::<KbRpo>(),
        }
    }

    /// Salt elements per Merkle leaf (`pq_prover::salt_elems`).
    pub fn salt_elems(self) -> usize {
        use pq_primitives::{GlP2, KbP2};
        match self.ext().field {
            pq_security::BaseField::Goldilocks => pq_prover::salt_elems::<GlP2>(),
            pq_security::BaseField::KoalaBear => pq_prover::salt_elems::<KbP2>(),
        }
    }
}

/// The sections of the matrix.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Section {
    /// ZKTransfer and PoL × suite and extension × regime × blowup, binary
    /// folding to a constant, root as the cap.
    Main,
    /// PoQ in its three roles at the smallest configuration per regime.
    Poq,
    /// The like-for-like baseline (`ZkParams::baseline`: ρ = 1/8, 38
    /// queries, query proof of work 16): the non-ZK baseline's parameters in zero
    /// knowledge, no level claimed.
    Baseline,
    /// The grinding trade-off: the query proof of work and the cap on every
    /// other site swept.
    Grinding,
    /// The FRI shape sweep: folding arity, final polynomial, cap height.
    FriShape,
    /// The FRI shape sweep beyond the matrix's edge: blowups up to 128 and
    /// final polynomials up to 128, at arity 8 and 16, for the winning and
    /// the best Goldilocks suite of each regime.
    FriExtended,
    /// Shapes the sweep's top ranks never reach (arity 4 and 16, final
    /// lengths 8 to 32, caps 3 and 4), proven only to check the size model
    /// there.
    ModelCheck,
    /// The AIR optimization's re-measurement (its own CSV,
    /// `2026-12-09-prover-a-air-opt.csv`): the smallest configuration of
    /// every regime for ZKTransfer and PoL on kb-rpo KB⁵ and gl-rpo GL³, and
    /// kb-rpo KB⁵ in proven-JB at the JB winners' FRI shape, on the
    /// optimized AIR. Not in [`Section::ALL`]: run on its own.
    AirOpt,
    /// Prover B's STIR shape sweep: first fold, later folds, final
    /// polynomial, cap height, batching (`crate::rows_stir`). Not in
    /// [`Section::ALL`]: prover B with STIR only ([`Section::STIR`]).
    StirShape,
    /// STIR's shape sweep beyond the matrix's edge, with its frontier
    /// (`crate::rows_stir`). Not in [`Section::ALL`].
    StirExtended,
    /// Prover B's WHIR shape sweep: first fold, later folds, final
    /// polynomial, cap height, batching (`crate::rows_whir`). Not in
    /// [`Section::ALL`]: prover B with WHIR only ([`Section::WHIR`]).
    WhirShape,
    /// WHIR's shape sweep beyond the matrix's edge, with its frontier
    /// (`crate::rows_whir`). Not in [`Section::ALL`].
    WhirExtended,
    /// Prover C's blowups beyond the main matrix's, 64 and 128
    /// (`crate::rows_c`). Not in [`Section::ALL`]: prover C only
    /// ([`Section::C`]).
    CExtended,
}

impl Section {
    /// Every section, in table order: prover A2's.
    pub const ALL: [Self; 7] = [
        Self::Main,
        Self::Poq,
        Self::Baseline,
        Self::Grinding,
        Self::FriShape,
        Self::ModelCheck,
        Self::FriExtended,
    ];

    /// Prover A's sections: [`Self::ALL`] and the AIR optimization.
    pub const A: [Self; 8] = [
        Self::Main,
        Self::Poq,
        Self::Baseline,
        Self::Grinding,
        Self::FriShape,
        Self::ModelCheck,
        Self::FriExtended,
        Self::AirOpt,
    ];

    /// Prover C's sections, in table order: no shape of a low-degree test to
    /// sweep, its tuner choosing the stages, foldings and cap.
    pub const C: [Self; 3] = [Self::Main, Self::Poq, Self::CExtended];

    /// Prover B's sections with FRI, in table order (no model check, no AIR
    /// optimization).
    pub const FRI: [Self; 6] = [
        Self::Main,
        Self::Poq,
        Self::Baseline,
        Self::Grinding,
        Self::FriShape,
        Self::FriExtended,
    ];

    /// The sections a run of `prover` builds.
    pub const fn of(prover: Prover) -> &'static [Self] {
        match prover {
            Prover::A => &Self::A,
            Prover::A2 => &Self::ALL,
            Prover::BFri => &Self::FRI,
            Prover::BStir => &Self::STIR,
            Prover::BWhir => &Self::WHIR,
            Prover::C => &Self::C,
        }
    }

    /// `Ok` if every section of `sections` is one a run of `prover` builds
    /// ([`Self::of`]); otherwise the error names the first that is not and
    /// the prover's sections.
    ///
    /// # Errors
    ///
    /// A section `prover`'s run does not build.
    pub fn check_for(
        prover: Prover,
        sections: impl IntoIterator<Item = Self>,
    ) -> Result<(), String> {
        let valid = Self::of(prover);
        match sections.into_iter().find(|s| !valid.contains(s)) {
            None => Ok(()),
            Some(s) => Err(format!(
                "--sections: {} is not a section of prover {} (its sections: {})",
                s.name(),
                prover.name(),
                valid.iter().map(|v| v.name()).collect::<Vec<_>>().join(",")
            )),
        }
    }

    /// Prover B's sections with STIR, in table order.
    pub const STIR: [Self; 7] = [
        Self::Main,
        Self::Poq,
        Self::Baseline,
        Self::Grinding,
        Self::StirShape,
        Self::ModelCheck,
        Self::StirExtended,
    ];

    /// Prover B's sections with WHIR, in table order.
    pub const WHIR: [Self; 7] = [
        Self::Main,
        Self::Poq,
        Self::Baseline,
        Self::Grinding,
        Self::WhirShape,
        Self::ModelCheck,
        Self::WhirExtended,
    ];

    /// The name in the CSV.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Main => "main",
            Self::Poq => "poq",
            Self::Baseline => "baseline",
            Self::Grinding => "grinding",
            Self::FriShape => "fri-shape",
            Self::ModelCheck => "model-check",
            Self::FriExtended => "fri-extended",
            Self::AirOpt => "air-opt",
            Self::StirShape => "stir-shape",
            Self::StirExtended => "stir-extended",
            Self::WhirShape => "whir-shape",
            Self::WhirExtended => "whir-extended",
            Self::CExtended => "c-extended",
        }
    }

    /// The section named `name`.
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .chain([
                Self::AirOpt,
                Self::StirShape,
                Self::StirExtended,
                Self::WhirShape,
                Self::WhirExtended,
                Self::CExtended,
            ])
            .find(|s| s.name() == name)
    }
}

/// A regime's short name in the tables.
pub const fn regime_name(regime: Regime) -> &'static str {
    match regime {
        Regime::ProvenUdr => "proven-UDR",
        Regime::ProvenJb => "proven-JB",
        Regime::Conjectured => "conjectured",
    }
}

/// The regime named `name`.
pub fn regime_from_name(name: &str) -> Option<Regime> {
    Regime::ALL.into_iter().find(|r| regime_name(*r) == name)
}

/// One row: what the calculator is asked to size.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Spec {
    /// The section.
    pub section: Section,
    /// The statement.
    pub statement: Statement,
    /// The suite and extension.
    pub suite_ext: SuiteExt,
    /// The regime that must reach 128 bits; `None` for the baseline, sized
    /// by nothing.
    pub regime: Option<Regime>,
    /// `log2` of the blowup.
    pub log_blowup: usize,
    /// `log2` of the folding arity (STIR: of the later folds, `log_folding`).
    pub log_arity: usize,
    /// `log2` of the final polynomial's length.
    pub log_final: usize,
    /// Merkle cap height.
    pub cap: usize,
    /// Query proof-of-work bits (`TuneTarget::query_pow`).
    pub query_pow: usize,
    /// The most grinding bits of every other site (`TuneTarget::max_grinding`).
    pub max_grinding: usize,
    /// The prover.
    pub prover: Prover,
    /// How the constraint combination and the opening batch draw their
    /// coefficients: provers A and A2 always take the powers of one
    /// challenge; prover B either.
    pub batching: Batching,
    /// Whether the input trees' leaves are the first fold's cosets (prover
    /// B's FRI; always `false` for A and A2, always `true` for STIR and
    /// WHIR, whose input leaves are the first fold's cosets by construction).
    pub coset_leaves: bool,
    /// `log2` of STIR's or WHIR's first fold (`log_first_folding`); 0 for A,
    /// A2 and FRI.
    pub log_first_folding: usize,
}

impl Spec {
    /// The fields in order, the regime by its index (`Regime` has no order).
    #[allow(clippy::type_complexity)]
    fn tuple(
        &self,
    ) -> (
        Prover,
        Section,
        Statement,
        SuiteExt,
        Option<usize>,
        [usize; 9],
    ) {
        (
            self.prover,
            self.section,
            self.statement,
            self.suite_ext,
            self.regime
                .map(|r| Regime::ALL.iter().position(|x| *x == r).unwrap_or(0)),
            [
                self.log_blowup,
                self.log_arity,
                self.log_final,
                self.cap,
                self.query_pow,
                self.max_grinding,
                self.batching.value(),
                usize::from(self.coset_leaves),
                self.log_first_folding,
            ],
        )
    }

    /// Prover C's row of `section`, `statement`, `suite_ext`, `regime` and
    /// `log_blowup`: its tuner chooses the stages, the foldings and the cap
    /// (`pq_security::prover_c::tune`), grinding the queries at
    /// `TUNE_QUERY_POW` bits and every other site at most
    /// `TUNE_MAX_GRINDING`; the axes C has not (arity, final length, cap,
    /// batching, coset leaves, first fold) are 0, powers and `false`.
    pub fn of_c(
        section: Section,
        statement: Statement,
        suite_ext: SuiteExt,
        regime: Regime,
        log_blowup: usize,
    ) -> Self {
        use pq_security::prover_c::{TUNE_MAX_GRINDING, TUNE_QUERY_POW};
        Self {
            section,
            statement,
            suite_ext,
            regime: Some(regime),
            log_blowup,
            log_arity: 0,
            log_final: 0,
            cap: 0,
            query_pow: TUNE_QUERY_POW,
            max_grinding: TUNE_MAX_GRINDING,
            prover: Prover::C,
            batching: Batching::Powers,
            coset_leaves: false,
            log_first_folding: 0,
        }
    }

    /// The row's identifier in the CSV: prover A's as before; prover A2's
    /// the same prefixed by `a2|`; prover B's prefixed by its candidate
    /// (`b-fri|`, `b-stir|`, `b-whir|`), with its batching and input coset
    /// leaves after, and STIR's or WHIR's first fold last (`ff1`); prover C's
    /// `c|`, its section, statement, suite, extension, regime and blowup
    /// alone ([`Self::of_c`]).
    pub fn key(&self) -> String {
        if self.prover == Prover::C {
            return format!(
                "{}|{}|{}|{}|{}|{}|lb{}",
                Prover::C.name(),
                self.section.name(),
                self.statement.name(),
                self.suite_ext.suite(),
                self.suite_ext.ext_name(),
                self.regime.map_or("baseline", regime_name),
                self.log_blowup,
            );
        }
        let a = format!(
            "{}|{}|{}|{}|{}|lb{}|a{}|f{}|c{}|qp{}|mg{}",
            self.section.name(),
            self.statement.name(),
            self.suite_ext.suite(),
            self.suite_ext.ext_name(),
            self.regime.map_or("baseline", regime_name),
            self.log_blowup,
            self.log_arity,
            self.log_final,
            self.cap,
            self.query_pow,
            self.max_grinding,
        );
        let b = |prover: Prover| {
            format!(
                "{}|{a}|{}|cl{}",
                prover.name(),
                batching_name(self.batching),
                u8::from(self.coset_leaves)
            )
        };
        match self.prover {
            Prover::A => a,
            Prover::A2 => format!("{}|{a}", Prover::A2.name()),
            Prover::BFri => b(Prover::BFri),
            p @ (Prover::BStir | Prover::BWhir) => {
                format!("{}|ff{}", b(p), self.log_first_folding)
            }
            Prover::C => unreachable!("prover C's key above"),
        }
    }

    /// The spec of identifier `key` ([`Self::key`]).
    pub fn from_key(key: &str) -> Option<Self> {
        let parts: Vec<&str> = key.split('|').collect();
        if let [p, section, statement, suite, ext, regime, lb] = parts[..]
            && p == Prover::C.name()
        {
            return Some(Self::of_c(
                Section::from_name(section).filter(|s| Section::C.contains(s))?,
                Statement::from_name(statement)?,
                SuiteExt::from_names(suite, ext)?,
                regime_from_name(regime)?,
                lb.strip_prefix("lb")?.parse().ok()?,
            ));
        }
        let cl = |cl: &str| match cl {
            "cl0" => Some(false),
            "cl1" => Some(true),
            _ => None,
        };
        let (prover, a, batching, coset_leaves, log_first_folding) = match parts[..] {
            [p, ref a @ ..] if p == Prover::A2.name() => {
                (Prover::A2, a, Batching::Powers, false, 0)
            }
            [b, ref a @ .., batching, c] if b == Prover::BFri.name() => {
                (Prover::BFri, a, batching_from_name(batching)?, cl(c)?, 0)
            }
            [b, ref a @ .., batching, c, ff]
                if b == Prover::BStir.name() || b == Prover::BWhir.name() =>
            {
                (
                    Prover::from_name(b)?,
                    a,
                    batching_from_name(batching)?,
                    cl(c)?,
                    ff.strip_prefix("ff")?.parse().ok()?,
                )
            }
            ref a => (Prover::A, a, Batching::Powers, false, 0),
        };
        let [section, statement, suite, ext, regime, lb, a, f, c, qp, mg] = a[..] else {
            return None;
        };
        let num = |s: &str, prefix: &str| s.strip_prefix(prefix)?.parse().ok();
        Some(Self {
            section: Section::from_name(section)?,
            statement: Statement::from_name(statement)?,
            suite_ext: SuiteExt::from_names(suite, ext)?,
            regime: if regime == "baseline" {
                None
            } else {
                Some(regime_from_name(regime)?)
            },
            log_blowup: num(lb, "lb")?,
            log_arity: num(a, "a")?,
            log_final: num(f, "f")?,
            cap: num(c, "c")?,
            query_pow: num(qp, "qp")?,
            max_grinding: num(mg, "mg")?,
            prover,
            batching,
            coset_leaves,
            log_first_folding,
        })
    }
}

impl PartialOrd for Spec {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Spec {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.tuple().cmp(&other.tuple())
    }
}
