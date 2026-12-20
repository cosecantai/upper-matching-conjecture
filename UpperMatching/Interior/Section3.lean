import UpperMatching.Interior.Statements
import UpperMatching.OneBlock

/-!
# Section 2 inputs of Sections 3 and 4

The propositions of `Interior/Statements.lean` that are theorems of Section 2.
-/

namespace UpperMatching

/-- Proposition 2.6 in the form used by Sections 3 and 4. -/
theorem oneBlockCoeffNonneg : OneBlockCoeffNonneg :=
  fun _ _ G _ d r hreg hV k => oneBlock_coeff_nonneg G d r hreg hV k

end UpperMatching
