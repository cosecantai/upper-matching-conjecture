import UpperMatching.Interior.Localization
import UpperMatching.Fixed.FixedParameters

/-!
# Theorem 1.1

The upper matching inequality for every regular graph of sufficiently large order: the
combination of Corollary 4.4 (`localization`) and Theorem 5.1 (`fixed_parameters`).
-/

namespace UpperMatching

/-- **Theorem 1.1.** One threshold for all degrees and all matching sizes. -/
theorem upper_matching_of_large_order :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
      G.IsRegularOfDegree d → Fintype.card V = 2 * d * r → n₀ ≤ Fintype.card V →
        matchCount G k ≤ matchCount (blockGraph d r) k :=
  upperMatchingOfLargeOrder_of localization fun r L hr hL => fixed_parameters r L hr hL

end UpperMatching
