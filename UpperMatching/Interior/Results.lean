import UpperMatching.Interior.Assembly
import UpperMatching.Interior.Section3
import UpperMatching.Interior.BlockScale
import UpperMatching.Interior.Saddle
import UpperMatching.Interior.NoDefect
import UpperMatching.Interior.Mismatch
import UpperMatching.Interior.Rounding
import UpperMatching.Interior.FixedSize
import UpperMatching.Interior.SmallActivityGap
import UpperMatching.Interior.CentralMass
import UpperMatching.Interior.Deletion
import UpperMatching.Interior.SmallActivity
import UpperMatching.Interior.BoundedDeficit
import UpperMatching.Interior.SparseBadEdges
import UpperMatching.Interior.Tree

/-!
# Sections 3 and 4: propositions proved so far, with their hypotheses discharged
-/

namespace UpperMatching

/-- Lemma 3.3(ii): the variance at the saddle. -/
theorem saddleVariance : SaddleVariance := saddleVariance_of blockScale

/-- Lemma 3.6(iii): the small-activity application. -/
theorem smallActivity : SmallActivity := smallActivity_of centralMass

/-- Lemma 3.9: the set of bad edges is sparse. -/
theorem sparseBadEdges : SparseBadEdges := sparseBadEdges_of boundedDeletion boundedDeletionEdges

/-- Lemma 3.6(ii), the gap (3.22)–(3.23). -/
theorem smallActivityGap : SmallActivityGap := smallActivityGap_of treeExpansion

/-- Proposition 4.1: each fixed size. -/
theorem fixedSize : FixedSize := fixedSize_of treeExpansion

end UpperMatching
