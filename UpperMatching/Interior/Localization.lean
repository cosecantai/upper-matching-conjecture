import UpperMatching.Interior.Results
import UpperMatching.Interior.LargeDeficit
import UpperMatching.Interior.SignedEdits
import UpperMatching.Interior.FewVacanciesEdits

/-!
# Sections 3 and 4: the localization corollary

The propositions whose proofs build on `Interior/Results.lean` are collected here.
-/

namespace UpperMatching

/-- Lemma 3.4: deficits above an inverse power. -/
theorem largeDeficit : LargeDeficit := largeDeficit_of centralMass

/-- Lemma 3.12: signed edits. -/
theorem signedEdits : SignedEdits := signedEdits_of centralMass

/-- Lemma 4.2(iii), the case of small deficits after labelling. -/
theorem fewVacanciesEdits : FewVacanciesEdits := fewVacanciesEdits_of poissonMass

/-- **Corollary 4.4**: a violation has boundedly many blocks and boundedly many vacancies. -/
theorem localization :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
      G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      matchCount (blockGraph d r) k < matchCount G k →
        1 ≤ r ∧ r ≤ C ∧ k < d * r ∧ d * r - k ≤ C :=
  localization_of oneBlockCoeffNonneg saddleExists blockScale largeDeficit smallActivityGap
    noDefect smallActivity mismatch sparseBadEdges rounding signedEdits fixedSize poissonMass
    boundedDeficit fewVacanciesEdits

end UpperMatching
