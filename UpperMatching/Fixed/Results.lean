import UpperMatching.Fixed.Assembly
import UpperMatching.Fixed.EditBalance
import UpperMatching.Fixed.EditExpansion
import UpperMatching.Fixed.ModelCountBalanced
import UpperMatching.Fixed.PermGePerfSq
import UpperMatching.Fixed.PartnerDegreeReassign
import UpperMatching.Fixed.Reveal
import UpperMatching.Fixed.PartitionOfFourthTrace
import UpperMatching.Fixed.EditSeriesApprox
import UpperMatching.Fixed.LabelCost
import UpperMatching.Fixed.FirstEditScale
import UpperMatching.Fixed.RevealColumnBound
import UpperMatching.Fixed.ResidualBound
import UpperMatching.Fixed.ResidualAsymptotic
import UpperMatching.Fixed.CliqueLoss

/-!
# Section 6: propositions proved so far

This file collects the proved propositions of `Fixed/Statements.lean`; later files import it.
-/

namespace UpperMatching

namespace Fixed

/-- The probabilistic core of Lemma 6.3, (D.5). -/
theorem revealColumnBound : RevealColumnBound := revealColumnBound_of revealDivergenceBounds

/-- Lemma 6.3: the coarse spectral test. -/
theorem coarseSpectralTest : CoarseSpectralTest :=
  coarseSpectralTest_of revealWindow revealColumnBound

/-- Lemma 6.6: the balanced count. -/
theorem balancedCount : BalancedCount := balancedCount_of residualAsymptotic modelCountBalanced

/-- (D.13): the edit series approximation. -/
theorem editSeriesApprox : EditSeriesApprox := editSeriesApprox_of residualBound residualAsymptotic

/-- Lemma 6.8: the first edit scale. -/
theorem firstEditScale : FirstEditScale := firstEditScale_of residualBound residualAsymptotic

end Fixed

end UpperMatching
