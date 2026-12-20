import UpperMatching.Interior.Statements
import UpperMatching.OneBlock

/-!
# Section 3 inputs of Sections 4 and 5

The propositions of `Interior/Statements.lean` that are theorems of Section 3.
-/

namespace UpperMatching

/-- Proposition 3.5 in the form used by Sections 4 and 5. -/
theorem oneBlockCoeffNonneg : OneBlockCoeffNonneg :=
  fun _ _ G _ d r hreg hV k => oneBlock_coeff_nonneg G d r hreg hV k

end UpperMatching
