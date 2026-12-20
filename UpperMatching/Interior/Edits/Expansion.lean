import UpperMatching.Interior.Statements

/-!
# Lemma 4.9, step 1: the signed expansion over matchings of changed edges

`proof.md`, lines 477–481.  For two graphs `G`, `H` on the same finite vertex set, with
`ε_e = +1` on `E(G) \ E(H)` and `ε_e = -1` on `E(H) \ E(G)`,

`F_G(z) = ∑_T (∏_{e ∈ T} ε_e) z^{|T|} F_{H - V(T)}(z)`,

the sum over the matchings `T` of changed edges (`Edits.expansion`).  The proof is the one of the
source: the weight of a potential edge in `G` is its weight in `H` plus the signed change; expand
the product over a matching of the complete graph (`Finset.prod_add`), exchange the two sums, and
recognise the matchings containing `T` as the matchings avoiding the ends of `T`.

`Edits.expansion_split` separates the terms with `|T| = 0`, `|T| = 1` and `|T| ≥ 2`:

`F_H - F_G = z ∑_{e ∈ E(H) \ E(G)} F_{H - e} - z ∑_{e ∈ E(G) \ E(H)} F_{H - e} - R`,

with `R` the sum of the terms with at least two changed edges.

(Section 6 of the article has the same expansion in coefficient form, `Fixed.EditExpansion`; this
file does not depend on it.)
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Edits

section Expansion

variable {V : Type*}

/-- The indicator of the edge set of `H`, as a rational number. -/
noncomputable def ind (H : SimpleGraph V) (e : Sym2 V) : ℚ := if e ∈ H.edgeSet then 1 else 0

/-- The signed change of the edge indicator: `+1` on `E(G) \ E(H)`, `-1` on `E(H) \ E(G)`,
`0` elsewhere. -/
noncomputable def eps (G H : SimpleGraph V) (e : Sym2 V) : ℚ := ind G e - ind H e

/-- The matchings of `H` inside `T` are the matchings of the complete graph inside `T` all of
whose members are edges of `H`. -/
lemma mem_matchFam_iff_top (H : SimpleGraph V) {T : Finset V} {M : Finset (Sym2 V)} :
    M ∈ matchFam H T ↔ M ∈ matchFam (⊤ : SimpleGraph V) T ∧ ∀ e ∈ M, e ∈ H.edgeSet := by
  rw [mem_matchFam, mem_matchFam]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e he => ⟨SimpleGraph.edgeSet_subset_edgeSet.mpr le_top (h1 e he).1, (h1 e he).2⟩,
      h2⟩, fun e he => (h1 e he).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun e he => ⟨h3 e he, (h1 e he).2⟩, h2⟩

/-- The matching polynomial as a sum of products of edge weights over the matchings of the
complete graph. -/
lemma matchPoly_eq_sum_prod (H : SimpleGraph V) (S : Finset V) :
    matchPoly H S = ∑ M ∈ matchFam (⊤ : SimpleGraph V) S, ∏ e ∈ M, (C (ind H e) * X) := by
  have h : matchFam H S
      = (matchFam (⊤ : SimpleGraph V) S).filter (fun N => ∀ e ∈ N, e ∈ H.edgeSet) := by
    ext N
    simp only [Finset.mem_filter, mem_matchFam_iff_top H]
  rw [matchPoly, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun M _ => ?_
  split_ifs with hM
  · rw [Finset.prod_congr rfl (fun e he => by rw [ind, ite_eq_left_of_eq_true _ _ (eq_true (hM e he)), C_1, one_mul])]
    simp
  · push Not at hM
    obtain ⟨e, he, hne⟩ := hM
    exact (Finset.prod_eq_zero he (by simp [ind, hne])).symm

/-- A member of a matching inside the complement of the ends of `T` is not a member of `T`. -/
lemma disjoint_of_avoid [Fintype V] {T N : Finset (Sym2 V)}
    (hN : N ∈ matchFam (⊤ : SimpleGraph V) (Finset.univ \ cover T)) : Disjoint T N := by
  rw [Finset.disjoint_left]
  intro e heT heN
  obtain ⟨a, ha⟩ : ∃ a, a ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have h := ((mem_matchFam.mp hN).1 e heN).2 a ha
  rw [Finset.mem_sdiff] at h
  exact h.2 (mem_cover.mpr ⟨e, heT, ha⟩)

/-- The matchings `M ⊇ T` of the complete graph correspond to the matchings `M \ T` avoiding
the ends of `T`. -/
lemma sum_supersets [Fintype V] (H : SimpleGraph V) {T : Finset (Sym2 V)}
    (hT : T ∈ matchFam (⊤ : SimpleGraph V) Finset.univ) :
    ∑ M ∈ (matchFam (⊤ : SimpleGraph V) Finset.univ).filter (fun M => T ⊆ M),
        ∏ e ∈ M \ T, (C (ind H e) * X)
      = matchPoly H (Finset.univ \ cover T) := by
  rw [matchPoly_eq_sum_prod]
  refine Finset.sum_nbij' (fun M => M \ T) (fun N => T ∪ N) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨hM, hTM⟩ := hM
    rw [mem_matchFam] at hM ⊢
    refine ⟨fun e he => ⟨(hM.1 e (Finset.mem_sdiff.mp he).1).1, fun v hv => ?_⟩,
      fun e he f hf => hM.2 e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, fun hcov => ?_⟩
    obtain ⟨f, hf, hvf⟩ := mem_cover.mp hcov
    have hne : e ≠ f := fun h => (Finset.mem_sdiff.mp he).2 (h ▸ hf)
    exact hM.2 e (Finset.mem_sdiff.mp he).1 f (hTM hf) hne v hv hvf
  · intro N hN
    rw [Finset.mem_filter]
    refine ⟨?_, Finset.subset_union_left⟩
    have hT' := mem_matchFam.mp hT
    have hN' := mem_matchFam.mp hN
    have havoid : ∀ e ∈ T, ∀ f ∈ N, ∀ v, v ∈ e → v ∉ f := by
      intro e he f hf v hve hvf
      have h := (hN'.1 f hf).2 v hvf
      rw [Finset.mem_sdiff] at h
      exact h.2 (mem_cover.mpr ⟨e, he, hve⟩)
    rw [mem_matchFam]
    refine ⟨fun e he => ?_, fun e he f hf hef v hve hvf => ?_⟩
    · rcases Finset.mem_union.mp he with he | he
      · exact hT'.1 e he
      · exact ⟨(hN'.1 e he).1, fun v _ => Finset.mem_univ v⟩
    · rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
      · exact hT'.2 e he f hf hef v hve hvf
      · exact havoid e he f hf v hve hvf
      · exact havoid f hf e he v hvf hve
      · exact hN'.2 e he f hf hef v hve hvf
  · intro M hM
    rw [Finset.mem_filter] at hM
    exact Finset.union_sdiff_of_subset hM.2
  · intro N hN
    exact Finset.union_sdiff_cancel_left (disjoint_of_avoid hN)

/-- The signed expansion, over all matchings of the complete graph. -/
theorem expansion_top [Fintype V] (G H : SimpleGraph V) :
    matchPoly G Finset.univ = ∑ T ∈ matchFam (⊤ : SimpleGraph V) Finset.univ,
      (∏ e ∈ T, (C (eps G H e) * X)) * matchPoly H (Finset.univ \ cover T) := by
  set 𝓜 : Finset (Finset (Sym2 V)) := matchFam (⊤ : SimpleGraph V) Finset.univ with h𝓜
  have h2 : ∀ M ∈ 𝓜, ∏ e ∈ M, (C (ind G e) * X)
      = ∑ T ∈ M.powerset, (∏ e ∈ T, (C (eps G H e) * X)) * ∏ e ∈ M \ T, (C (ind H e) * X) := by
    intro M _
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← add_mul, ← C_add, eps, sub_add_cancel]
  have h3 : ∑ M ∈ 𝓜, ∑ T ∈ M.powerset,
        (∏ e ∈ T, (C (eps G H e) * X)) * ∏ e ∈ M \ T, (C (ind H e) * X)
      = ∑ T ∈ 𝓜, ∑ M ∈ 𝓜.filter (fun M => T ⊆ M),
          (∏ e ∈ T, (C (eps G H e) * X)) * ∏ e ∈ M \ T, (C (ind H e) * X) := by
    refine Finset.sum_comm' fun M T => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hM, hTM⟩
      refine ⟨⟨hM, hTM⟩, ?_⟩
      rw [h𝓜, mem_matchFam] at hM ⊢
      exact ⟨fun e he => hM.1 e (hTM he), fun e he f hf => hM.2 e (hTM he) f (hTM hf)⟩
    · rintro ⟨⟨hM, hTM⟩, -⟩
      exact ⟨hM, hTM⟩
  rw [matchPoly_eq_sum_prod, ← h𝓜, Finset.sum_congr rfl h2, h3]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← Finset.mul_sum, sum_supersets H hT]

/-! ### The changed edges -/

variable [Fintype V]

/-- The edges of `G` that are not edges of `H`. -/
noncomputable def added (G H : SimpleGraph V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => e ∈ G.edgeSet ∧ e ∉ H.edgeSet

lemma mem_added {G H : SimpleGraph V} {e : Sym2 V} :
    e ∈ added G H ↔ e ∈ G.edgeSet ∧ e ∉ H.edgeSet := by
  simp [added]

lemma disjoint_added (G H : SimpleGraph V) : Disjoint (added G H) (added H G) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact (mem_added.mp h1).2 (mem_added.mp h2).1

lemma eps_of_mem_added {G H : SimpleGraph V} {e : Sym2 V} (he : e ∈ added G H) :
    eps G H e = 1 := by
  rw [mem_added] at he
  simp [eps, ind, he.1, he.2]

lemma eps_of_mem_added' {G H : SimpleGraph V} {e : Sym2 V} (he : e ∈ added H G) :
    eps G H e = -1 := by
  rw [mem_added] at he
  simp [eps, ind, he.1, he.2]

lemma eps_of_notMem {G H : SimpleGraph V} {e : Sym2 V} (he : e ∉ added G H ∪ added H G) :
    eps G H e = 0 := by
  rw [Finset.mem_union, mem_added, mem_added] at he
  by_cases h1 : e ∈ G.edgeSet <;> by_cases h2 : e ∈ H.edgeSet <;> simp [eps, ind, h1, h2] <;>
    tauto

/-- The matchings of changed edges. -/
noncomputable def editFam (G H : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  (added G H ∪ added H G).powerset.filter PairwiseDisjointEdges

lemma mem_editFam {G H : SimpleGraph V} {T : Finset (Sym2 V)} :
    T ∈ editFam G H ↔ T ⊆ added G H ∪ added H G ∧ PairwiseDisjointEdges T := by
  rw [editFam, Finset.mem_filter, Finset.mem_powerset]

lemma editFam_subset_top (G H : SimpleGraph V) :
    editFam G H ⊆ matchFam (⊤ : SimpleGraph V) Finset.univ := by
  intro T hT
  rw [mem_editFam] at hT
  rw [mem_matchFam]
  refine ⟨fun e he => ⟨?_, fun v _ => Finset.mem_univ v⟩, hT.2⟩
  have h := hT.1 he
  rw [Finset.mem_union, mem_added, mem_added] at h
  rcases h with h | h
  · exact SimpleGraph.edgeSet_subset_edgeSet.mpr le_top h.1
  · exact SimpleGraph.edgeSet_subset_edgeSet.mpr le_top h.1

/-- **The signed expansion** (`proof.md`, lines 477–481). -/
theorem expansion (G H : SimpleGraph V) :
    matchPoly G Finset.univ = ∑ T ∈ editFam G H,
      (∏ e ∈ T, (C (eps G H e) * X)) * matchPoly H (Finset.univ \ cover T) := by
  rw [expansion_top G H]
  symm
  refine Finset.sum_subset (editFam_subset_top G H) fun T hT hnot => ?_
  have hex : ∃ e ∈ T, e ∉ added G H ∪ added H G := by
    by_contra hcon
    push Not at hcon
    exact hnot (mem_editFam.mpr ⟨hcon, (mem_matchFam.mp hT).2⟩)
  obtain ⟨e, he, hne⟩ := hex
  rw [Finset.prod_eq_zero he (by rw [eps_of_notMem hne, C_0, zero_mul]), zero_mul]

/-- The subsets with at most one element. -/
lemma powerset_filter_card_lt_two {α : Type*} [DecidableEq α] (s : Finset α) :
    s.powerset.filter (fun T => T.card < 2) = insert ∅ (s.image fun e => ({e} : Finset α)) := by
  ext T
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hT, hc⟩
    have h01 : T.card = 0 ∨ T.card = 1 := by omega
    rcases h01 with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inr ⟨e, hT (Finset.mem_singleton_self e), rfl⟩
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact ⟨Finset.empty_subset _, by simp⟩
    · exact ⟨Finset.singleton_subset_iff.mpr he, by simp⟩

lemma editFam_filter_card_lt_two (G H : SimpleGraph V) :
    (editFam G H).filter (fun T => T.card < 2)
      = insert ∅ ((added G H ∪ added H G).image fun e => ({e} : Finset (Sym2 V))) := by
  rw [← powerset_filter_card_lt_two]
  ext T
  simp only [editFam, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    have hT : T ∈ (added G H ∪ added H G).powerset.filter (fun T => T.card < 2) :=
      Finset.mem_filter.mpr ⟨h1, h2⟩
    rw [powerset_filter_card_lt_two, Finset.mem_insert, Finset.mem_image] at hT
    rcases hT with rfl | ⟨e, -, rfl⟩
    · exact fun e he => absurd he (Finset.notMem_empty e)
    · intro e he f hf hef
      rw [Finset.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hef

lemma cover_singleton (e : Sym2 V) : cover ({e} : Finset (Sym2 V)) = e.toFinset := by
  simp [cover]

lemma cover_empty : cover (∅ : Finset (Sym2 V)) = ∅ := by
  simp [cover]

/-- **The signed expansion, split by the number of changed edges**: the terms with no changed
edge, with one changed edge, and the remainder. -/
theorem expansion_split (G H : SimpleGraph V) :
    matchPoly H Finset.univ - matchPoly G Finset.univ
      = X * ∑ e ∈ added H G, matchPoly H (Finset.univ \ e.toFinset)
        - X * ∑ e ∈ added G H, matchPoly H (Finset.univ \ e.toFinset)
        - ∑ T ∈ (editFam G H).filter (fun T => 2 ≤ T.card),
            (∏ e ∈ T, (C (eps G H e) * X)) * matchPoly H (Finset.univ \ cover T) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (editFam G H) (fun T => T.card < 2)
    (fun T => (∏ e ∈ T, (C (eps G H e) * X)) * matchPoly H (Finset.univ \ cover T))
  have hge : (editFam G H).filter (fun T => ¬ T.card < 2)
      = (editFam G H).filter (fun T => 2 ≤ T.card) :=
    Finset.filter_congr fun T _ => not_lt
  have hnot : (∅ : Finset (Sym2 V)) ∉
      (added G H ∪ added H G).image fun e => ({e} : Finset (Sym2 V)) := by
    rw [Finset.mem_image]
    rintro ⟨e, -, he⟩
    exact Finset.singleton_ne_empty e he
  rw [hge, editFam_filter_card_lt_two, Finset.sum_insert hnot,
    Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h),
    Finset.sum_union (disjoint_added G H)] at hsplit
  simp only [Finset.prod_empty, one_mul, cover_empty, Finset.sdiff_empty, Finset.prod_singleton,
    cover_singleton] at hsplit
  have hA : ∑ e ∈ added G H, C (eps G H e) * X * matchPoly H (Finset.univ \ e.toFinset)
      = X * ∑ e ∈ added G H, matchPoly H (Finset.univ \ e.toFinset) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => by rw [eps_of_mem_added he, C_1, one_mul]
  have hB : ∑ e ∈ added H G, C (eps G H e) * X * matchPoly H (Finset.univ \ e.toFinset)
      = -(X * ∑ e ∈ added H G, matchPoly H (Finset.univ \ e.toFinset)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e he => by rw [eps_of_mem_added' he]; simp
  rw [hA, hB] at hsplit
  rw [expansion G H, ← hsplit]
  ring

end Expansion

end Edits

end UpperMatching
