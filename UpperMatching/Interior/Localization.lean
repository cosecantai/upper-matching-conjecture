import UpperMatching.Interior.Results
import UpperMatching.Interior.LargeDeficit
import UpperMatching.Interior.SignedEdits
import UpperMatching.Interior.FewVacanciesEdits

/-!
# Sections 4 and 5: the localization corollary

The propositions whose proofs build on `Interior/Results.lean` are collected here.
-/

namespace UpperMatching

/-- Lemma 4.3: deficits above an inverse power. -/
theorem largeDeficit : LargeDeficit := largeDeficit_of centralMass

/-- Lemma 4.9: signed edits. -/
theorem signedEdits : SignedEdits := signedEdits_of centralMass

/-- Theorem 5.2, the case of small deficits after labelling. -/
theorem fewVacanciesEdits : FewVacanciesEdits := fewVacanciesEdits_of poissonMass

/-- **Corollary 5.3**: a violation has boundedly many blocks and boundedly many vacancies. -/
theorem localization :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
      G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      matchCount (blockGraph d r) k < matchCount G k →
        1 ≤ r ∧ r ≤ C ∧ k < d * r ∧ d * r - k ≤ C :=
  localization_of oneBlockCoeffNonneg saddleExists blockScale largeDeficit smallActivityGap
    noDefect smallActivity mismatch sparseBadEdges rounding signedEdits fixedSize poissonMass
    boundedDeficit fewVacanciesEdits

end UpperMatching
