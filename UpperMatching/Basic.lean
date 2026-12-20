import UpperMatching.Statement

/-!
# Matchings inside a finite vertex set, the matching polynomial, first counts

The graph `G` is fixed.  For a finite set `S` of vertices, `matchFam G S` is the family of
matchings of `G` all of whose edges lie inside `S`, and `matchPoly G S` is its generating
polynomial.  For `S = univ` its coefficients are the numbers `matchCount G k`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

variable {V : Type*} (G : SimpleGraph V)

/-- No two different members of `M` share a vertex. -/
def PairwiseDisjointEdges (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f

/-- The edges of `G` with both ends in `S`. -/
noncomputable def edgesIn (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter fun e => e ∈ G.edgeSet

/-- The matchings of `G` all of whose edges have both ends in `S`. -/
noncomputable def matchFam (S : Finset V) : Finset (Finset (Sym2 V)) :=
  (edgesIn G S).powerset.filter PairwiseDisjointEdges

/-- The matching polynomial of the subgraph induced on `S`: `∑_M x^{|M|}`. -/
noncomputable def matchPoly (S : Finset V) : ℚ[X] := ∑ M ∈ matchFam G S, X ^ M.card

/-- The matching polynomial of one block `K_{d,d}`: `∑_j (d choose j)² j! x^j`. -/
noncomputable def blockPoly (d : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℚ) ^ 2 * (j.factorial : ℚ)) * X ^ j

variable {G}

lemma mem_edgesIn {S : Finset V} {e : Sym2 V} :
    e ∈ edgesIn G S ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  rw [edgesIn, Finset.mem_filter, Finset.mem_sym2_iff, and_comm]

lemma mem_matchFam {S : Finset V} {M : Finset (Sym2 V)} :
    M ∈ matchFam G S ↔
      (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S) ∧ PairwiseDisjointEdges M := by
  rw [matchFam, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => mem_edgesIn.mp (h1 he), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => mem_edgesIn.mpr (h1 e he), h2⟩

lemma isMatchingOfSize_iff [Fintype V] {k : ℕ} {M : Finset (Sym2 V)} :
    IsMatchingOfSize G k M ↔ M ∈ matchFam G Finset.univ ∧ M.card = k := by
  rw [mem_matchFam, IsMatchingOfSize]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun e he => ⟨h2 e he, fun v _ => Finset.mem_univ v⟩, h3⟩, h1⟩
  · rintro ⟨⟨h2, h3⟩, h1⟩
    exact ⟨h1, fun e he => (h2 e he).1, h3⟩

/-- `m_k(G)` as the cardinality of a finite set. -/
lemma matchCount_eq_card [Fintype V] (k : ℕ) :
    matchCount G k = ((matchFam G Finset.univ).filter fun M => M.card = k).card := by
  rw [matchCount, ← Set.ncard_coe_finset]
  congr 1
  ext M
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact isMatchingOfSize_iff

/-- The coefficients of the matching polynomial are the matching counts. -/
lemma matchPoly_coeff [Fintype V] (k : ℕ) :
    (matchPoly G Finset.univ).coeff k = (matchCount G k : ℚ) := by
  rw [matchCount_eq_card, matchPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M.card = k
  · simp [h]
  · have h' : ¬ k = M.card := fun h'' => h h''.symm
    simp [h, h']

/-- A member of a matching is not a loop, so it has exactly two ends. -/
lemma card_toFinset_of_mem_matchFam {S : Finset V} {M : Finset (Sym2 V)}
    (hM : M ∈ matchFam G S) {e : Sym2 V} (he : e ∈ M) : e.toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet ((mem_matchFam.mp hM).1 e he).1)

/-- The set of vertices covered by a family of edges. -/
noncomputable def cover (M : Finset (Sym2 V)) : Finset V := M.biUnion fun e => e.toFinset

lemma mem_cover {M : Finset (Sym2 V)} {v : V} : v ∈ cover M ↔ ∃ e ∈ M, v ∈ e := by
  simp [cover]

/-- A matching with `k` edges covers `2k` vertices. -/
lemma card_cover {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S) :
    (cover M).card = 2 * M.card := by
  rw [cover, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun e he => card_toFinset_of_mem_matchFam hM he]
    simp [mul_comm]
  · intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    rw [Sym2.mem_toFinset] at hv hv'
    exact (mem_matchFam.mp hM).2 e he f hf hef v hv hv'

lemma cover_subset {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S) :
    cover M ⊆ S := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_cover.mp hv
  exact ((mem_matchFam.mp hM).1 e he).2 v hve

/-- A matching inside `S` has at most `|S| / 2` edges. -/
lemma two_mul_card_le {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S) :
    2 * M.card ≤ S.card := by
  rw [← card_cover hM]
  exact Finset.card_le_card (cover_subset hM)

lemma empty_mem_matchFam (S : Finset V) : (∅ : Finset (Sym2 V)) ∈ matchFam G S := by
  rw [mem_matchFam]
  exact ⟨fun e he => absurd he (Finset.notMem_empty e),
    fun e he => absurd he (Finset.notMem_empty e)⟩

/-- Sanity: there is exactly one matching with no edge. -/
theorem matchCount_zero [Fintype V] : matchCount G 0 = 1 := by
  rw [matchCount_eq_card]
  have h : ((matchFam G Finset.univ).filter fun M => M.card = 0) = {∅} := by
    ext M
    rw [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_mem_matchFam _, h⟩⟩
  rw [h, Finset.card_singleton]

/-- Sanity: the matchings with one edge are the edges. -/
theorem matchCount_one [Fintype V] [DecidableRel G.Adj] :
    matchCount G 1 = G.edgeFinset.card := by
  rw [matchCount_eq_card]
  have h : ((matchFam G Finset.univ).filter fun M => M.card = 1)
      = G.edgeFinset.image fun e => ({e} : Finset (Sym2 V)) := by
    ext M
    rw [Finset.mem_filter, Finset.mem_image, mem_matchFam]
    constructor
    · rintro ⟨⟨h1, -⟩, hc⟩
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc
      refine ⟨e, ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact (h1 e (Finset.mem_singleton_self e)).1
    · rintro ⟨e, he, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at he
      refine ⟨⟨?_, ?_⟩, Finset.card_singleton e⟩
      · intro f hf
        rw [Finset.mem_singleton] at hf
        subst hf
        exact ⟨he, fun v _ => Finset.mem_univ v⟩
      · intro f hf g hg hfg
        rw [Finset.mem_singleton] at hf hg
        exact absurd (hf.trans hg.symm) hfg
  rw [h, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- Sanity: no matching has more than `|V| / 2` edges. -/
theorem matchCount_eq_zero_of_lt [Fintype V] {k : ℕ} (hk : Fintype.card V < 2 * k) :
    matchCount G k = 0 := by
  rw [matchCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M hM hc
  have := two_mul_card_le hM
  rw [Finset.card_univ, hc] at this
  omega

end UpperMatching
