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
# Sections 4 and 5: propositions proved so far, with their hypotheses discharged
-/

namespace UpperMatching

/-- Lemma 4.2: the variance at the saddle. -/
theorem saddleVariance : SaddleVariance := saddleVariance_of blockScale

/-- The small-activity application of Lemma 4.4. -/
theorem smallActivity : SmallActivity := smallActivity_of centralMass

/-- Lemma 4.7: the set of bad edges is sparse. -/
theorem sparseBadEdges : SparseBadEdges := sparseBadEdges_of boundedDeletion boundedDeletionEdges

/-- Lemma 4.4, the gap (C.5). -/
theorem smallActivityGap : SmallActivityGap := smallActivityGap_of treeExpansion

/-- Proposition 5.1: each fixed size. -/
theorem fixedSize : FixedSize := fixedSize_of treeExpansion

end UpperMatching
