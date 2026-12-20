import UpperMatching.Fixed.Results
import UpperMatching.Fixed.EditSeriesStrictLoss
import UpperMatching.Fixed.MarginalBound
import UpperMatching.Fixed.RevealLabelBound

/-!
# Section 5: the theorem at fixed parameters

The propositions whose proofs build on `Fixed/Results.lean` are collected here.
-/

namespace UpperMatching

namespace Fixed

/-- Lemma 5.10, last statement: strict loss at positive edit density. -/
theorem strictLossAtPositiveDensity : StrictLossAtPositiveDensity :=
  strictLoss_of editSeriesApprox editSeriesStrictLoss

/-- The probabilistic core of Lemma 5.4. -/
theorem revealLabelBound : RevealLabelBound := revealLabelBound_of marginalBound labelCost

/-- Lemma 5.4: the fine spectral test. -/
theorem fineSpectralTest : FineSpectralTest := fineSpectralTest_of revealWindow revealLabelBound

/-- Lemma 5.5: partition into near-complete cells. -/
theorem partitionOfManyMatchings : PartitionOfManyMatchings :=
  partition_of (fourthTrace_of coarseSpectralTest fineSpectralTest permGePerfSq)
    partitionOfFourthTrace

/-- Theorem 5.1, as a proposition. -/
theorem fixedParameters : FixedParameters :=
  fixedParameters_of_cores revealWindow revealColumnBound revealLabelBound permGePerfSq
    partitionOfFourthTrace cliqueLoss residualAsymptotic modelCountBalanced partnerDegreeReassign
    editSeriesApprox editSeriesStrictLoss firstEditScale

end Fixed

/-- **Theorem 5.1**: fixed block count and vacancy count, large degree. -/
theorem fixed_parameters (r L : ℕ) (hr : 0 < r) (hL : 0 < L) :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
        matchCount G (d * r - L) ≤ matchCount (blockGraph d r) (d * r - L) :=
  Fixed.fixedParameters r L hr hL

end UpperMatching
