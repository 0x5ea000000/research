//! The parts of the cheating prover ([`crate::hooks::Cheat`]) and of the
//! attempts' record that read committed trees (feature `test-config`).

use p3_batch_stark::folder::VerifierConstraintFolderWithLookups;
use p3_commit::{Mmcs, OpeningRequest, Pcs};
use p3_field::TwoAdicField;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_fri::BatchMultiOpening;
use p3_matrix::dense::RowMajorMatrix;
use pq_air::AirSuite;
use pq_circuit::StatementAir;
use pq_prover::ProofChallenger;
use pq_prover_b::BExt;

use crate::config::{Cap, TreeData};
use crate::prove::{AtZeta, MultiProof, Opened, Opening, OpeningProof, ProveError};
use crate::{A2Config, A2Mmcs, A2Pcs, A2Stark, quotient};

impl<S, EF, const W: usize, const D: usize, const SALT: usize> A2Config<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
    A2Stark<S, EF, W, D, SALT>: p3_uni_stark::StarkGenericConfig<
            Challenge = EF,
            Challenger = ProofChallenger<S, W, D>,
            Pcs = A2Pcs<S, EF, W, D, SALT>,
        >,
    StatementAir<S>:
        for<'a> p3_air::Air<VerifierConstraintFolderWithLookups<'a, A2Stark<S, EF, W, D, SALT>>>,
    A2Pcs<S, EF, W, D, SALT>: Pcs<
            EF,
            ProofChallenger<S, W, D>,
            Domain = TwoAdicMultiplicativeCoset<S::F>,
            Commitment = Cap<S::F, D>,
            ProverData = TreeData<S::F, D>,
            Proof = OpeningProof<S, EF, W, D, SALT>,
        >,
    A2Mmcs<S, W, D, SALT>: Mmcs<
            S::F,
            Commitment = Cap<S::F, D>,
            ProverData<RowMajorMatrix<S::F>> = TreeData<S::F, D>,
            MultiProof = MultiProof<S::F, D>,
        >,
{
    /// The rows committed in each of `trees`, on `K` in bit-reversed order.
    pub(crate) fn committed_rows(
        &self,
        trees: &[Opened<'_, S::F, EF, D>],
    ) -> Vec<RowMajorMatrix<S::F>> {
        let mmcs = self.mmcs(self.key_root());
        trees
            .iter()
            .map(|tree| mmcs.get_matrices::<RowMajorMatrix<S::F>>(tree.data)[0].clone())
            .collect()
    }

    /// The opening of `trees` on the duplex `challenger` with a false claim:
    /// the quotient at `ζ` is the one the constraints ask for on the honest
    /// values `openings`, not the one `openings` holds. FRI
    /// runs, honestly, on the quotient matrix with a constant added to the
    /// first chunk; the rows sent for the quotient tree are those of the
    /// tree committed before `ζ` was drawn, with their valid Merkle paths.
    pub(crate) fn false_opening(
        &self,
        pcs: &A2Pcs<S, EF, W, D, SALT>,
        mut challenger: ProofChallenger<S, W, D>,
        trees: &[Opened<'_, S::F, EF, D>],
        openings: &quotient::Openings<'_, EF>,
        at: &AtZeta<'_, S::F, EF>,
    ) -> Result<Opening<S, EF, W, D, SALT>, ProveError> {
        let dims = &self.dims;
        let expected = quotient::expected_quotient_at::<A2Stark<S, EF, W, D, SALT>, _>(
            self.circuit().air(),
            &self.lookups,
            at.publics,
            dims.log_h,
            openings,
            at.lookup_challenges,
            at.alpha_c,
            at.zeta,
        )
        .expect("the AIR's periodic columns fit H");
        let claimed = quotient::quotient_at::<S::F, EF>(
            &openings.quotient[0],
            dims.chunks,
            dims.chunk_span,
            at.zeta,
        );
        let shift = expected - claimed;

        // Chunk 0 has weight ζ^0 = 1 in q(ζ).
        let mmcs = self.mmcs(self.key_root());
        let committed = trees.last().expect("the quotient tree").data;
        let mut shifted = mmcs.get_matrices::<RowMajorMatrix<S::F>>(committed)[0].clone();
        for row in shifted.rows_mut() {
            for (x, &c) in row.iter_mut().zip(shift.as_basis_coefficients_slice()) {
                *x += c;
            }
        }
        let (_, data) = mmcs.commit_matrix(shifted.clone());
        let last = trees.len() - 1;
        let requests = trees
            .iter()
            .enumerate()
            .map(|(i, tree)| OpeningRequest {
                prover_data: if i == last { &data } else { tree.data },
                points: vec![tree.points.clone()],
            })
            .collect();
        let (opened, mut fri) =
            Pcs::<EF, ProofChallenger<S, W, D>>::open(pcs, requests, &mut challenger)
                .map_err(|e| ProveError::Pcs(format!("{e:?}")))?;

        // The queries, read off the shifted rows FRI opened.
        let quotient = fri.input_openings.last_mut().expect("the quotient tree");
        let indices: Vec<usize> = quotient
            .opened_values
            .iter()
            .map(|rows| {
                shifted
                    .row_slices()
                    .position(|row| row == rows[0])
                    .expect("an opened row of the matrix")
            })
            .collect();
        let (opened_values, opening_proof) =
            mmcs.open_multi_batch::<RowMajorMatrix<S::F>>(&indices, committed);
        *quotient = BatchMultiOpening {
            opened_values,
            opening_proof,
        };
        Ok((opened, fri))
    }
}
