import UpperMatching.Fixed.Statements

/-!
# (D.9): the exact signed expansion over matchings of changed edges

`proof.md`, lines 757–763 (article (26)).  For two graphs `G`, `K` on the same finite vertex set,

`m_k(G) = ∑_S (∏_{e ∈ S} ε_e) m_{k-|S|}(K - V(S))`,

the sum over the matchings `S` with at most `k` edges in the set `E(G) Δ E(K)` of changed edges,
`ε_e = +1` for `e ∈ E(G) \ E(K)` and `ε_e = -1` for `e ∈ E(K) \ E(G)`.

The proof is the one of the source.  Let `g_H(e) ∈ {0, 1}` be the indicator of `e ∈ E(H)`
(`Edit.ind`).  The matchings with `j` edges of `H` inside `T` are counted by the sum of
`∏_{e ∈ N} g_H(e)` over all sets `N` of `j` pairwise disjoint pairs inside `T`, i.e. the
`j`-matchings of the complete graph (`Edit.matchCountIn_eq_sum_prod`).  Write
`g_G = (g_G - g_K) + g_K` and expand the product over a matching `M` of the complete graph
(`Finset.prod_add`); exchange the sum over `M` and the sum over `S ⊆ M`
(`Finset.sum_comm'`); the matchings `M ⊇ S` with `k` edges correspond to the matchings
`N = M \ S` with `k - |S|` edges avoiding the ends of `S` (`Edit.sum_supersets`); the product of
`g_G - g_K` over `S` vanishes unless all edges of `S` are changed edges, and is then the sign of
`S` (`Edit.prod_eps_eq_zero`, `Edit.prod_eps_eq_editSign`).

Main result: `editExpansion : EditExpansion`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Edit

section

variable {V : Type*}

/-- The indicator of the edge set of `H`, as an integer. -/
noncomputable def ind (H : SimpleGraph V) (e : Sym2 V) : ℤ := if e ∈ H.edgeSet then 1 else 0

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

/-- `m_j(H[T])` as a sum of products of edge indicators over the `j`-matchings of the complete
graph inside `T`. -/
lemma matchCountIn_eq_sum_prod (H : SimpleGraph V) (T : Finset V) (j : ℕ) :
    (matchCountIn H T j : ℤ)
      = ∑ N ∈ (matchFam (⊤ : SimpleGraph V) T).filter (fun N => N.card = j),
          ∏ e ∈ N, ind H e := by
  have h : (matchFam H T).filter (fun N => N.card = j)
      = ((matchFam (⊤ : SimpleGraph V) T).filter (fun N => N.card = j)).filter
          (fun N => ∀ e ∈ N, e ∈ H.edgeSet) := by
    ext N
    simp only [Finset.mem_filter, mem_matchFam_iff_top H]
    tauto
  rw [matchCountIn, h, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  simp only [ind]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  push_cast
  rfl

/-- The signed change of the edge indicator: `+1` on `E(G) \ E(K)`, `-1` on `E(K) \ E(G)`,
`0` elsewhere. -/
noncomputable def eps (G K : SimpleGraph V) (e : Sym2 V) : ℤ := ind G e - ind K e

lemma eps_add_ind (G K : SimpleGraph V) (e : Sym2 V) : eps G K e + ind K e = ind G e := by
  simp [eps]

lemma mem_edgeSet_symmDiff {G K : SimpleGraph V} {e : Sym2 V} :
    e ∈ (symmDiff G K).edgeSet ↔ ¬(e ∈ G.edgeSet ↔ e ∈ K.edgeSet) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    tauto

/-- The product of the signed changes over a set containing an unchanged pair is zero. -/
lemma prod_eps_eq_zero {G K : SimpleGraph V} {S : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ S)
    (hne : e ∉ (symmDiff G K).edgeSet) : ∏ e ∈ S, eps G K e = 0 := by
  refine Finset.prod_eq_zero he ?_
  rw [mem_edgeSet_symmDiff, not_not] at hne
  by_cases h : e ∈ G.edgeSet
  · simp [eps, ind, h, hne.mp h]
  · have hK : e ∉ K.edgeSet := fun h' => h (hne.mpr h')
    simp [eps, ind, h, hK]

/-- The product of the signed changes over a set of changed edges is its sign. -/
lemma prod_eps_eq_editSign {G K : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : ∀ e ∈ S, e ∈ (symmDiff G K).edgeSet) : ∏ e ∈ S, eps G K e = editSign K S := by
  have h1 : ∀ e ∈ S, eps G K e = if e ∈ K.edgeSet then -1 else 1 := by
    intro e he
    have h := mem_edgeSet_symmDiff.mp (hS e he)
    by_cases hK : e ∈ K.edgeSet
    · have hG : e ∉ G.edgeSet := fun hG => h ⟨fun _ => hK, fun _ => hG⟩
      simp [eps, ind, hK, hG]
    · have hG : e ∈ G.edgeSet := by
        by_contra hG
        exact h ⟨fun h' => absurd h' hG, fun h' => absurd h' hK⟩
      simp [eps, ind, hK, hG]
  rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one, editSign]

/-- A member of a matching inside the complement of the ends of `S` is not a member of `S`. -/
lemma disjoint_of_avoid {S N : Finset (Sym2 V)} [Fintype V]
    (hN : N ∈ matchFam (⊤ : SimpleGraph V) (Finset.univ \ cover S)) : Disjoint S N := by
  rw [Finset.disjoint_left]
  intro e heS heN
  obtain ⟨a, ha⟩ : ∃ a, a ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have h := ((mem_matchFam.mp hN).1 e heN).2 a ha
  rw [Finset.mem_sdiff] at h
  exact h.2 (mem_cover.mpr ⟨e, heS, ha⟩)

/-- The matchings `M ⊇ S` with `k` edges of the complete graph correspond to the matchings
`M \ S` with `k - |S|` edges avoiding the ends of `S`. -/
lemma sum_supersets [Fintype V] (K : SimpleGraph V) {S : Finset (Sym2 V)}
    (hS : S ∈ matchFam (⊤ : SimpleGraph V) Finset.univ) {k : ℕ} (hk : S.card ≤ k) :
    ∑ M ∈ ((matchFam (⊤ : SimpleGraph V) Finset.univ).filter fun M => M.card = k).filter
        (fun M => S ⊆ M), ∏ e ∈ M \ S, ind K e
      = (matchCountIn K (Finset.univ \ cover S) (k - S.card) : ℤ) := by
  rw [matchCountIn_eq_sum_prod]
  refine Finset.sum_nbij' (fun M => M \ S) (fun N => S ∪ N) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M hM
    simp only [Finset.mem_filter] at hM
    obtain ⟨⟨hM, hc⟩, hSM⟩ := hM
    rw [Finset.mem_filter]
    refine ⟨?_, by rw [Finset.card_sdiff_of_subset hSM, hc]⟩
    rw [mem_matchFam] at hM ⊢
    refine ⟨fun e he => ⟨(hM.1 e (Finset.mem_sdiff.mp he).1).1, fun v hv => ?_⟩,
      fun e he f hf => hM.2 e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, fun hcov => ?_⟩
    obtain ⟨f, hf, hvf⟩ := mem_cover.mp hcov
    have hne : e ≠ f := fun h => (Finset.mem_sdiff.mp he).2 (h ▸ hf)
    exact hM.2 e (Finset.mem_sdiff.mp he).1 f (hSM hf) hne v hv hvf
  · intro N hN
    simp only [Finset.mem_filter] at hN
    obtain ⟨hN, hc⟩ := hN
    have hdisj := disjoint_of_avoid hN
    simp only [Finset.mem_filter]
    refine ⟨⟨?_, ?_⟩, Finset.subset_union_left⟩
    · have hS' := mem_matchFam.mp hS
      have hN' := mem_matchFam.mp hN
      have havoid : ∀ e ∈ S, ∀ f ∈ N, ∀ v, v ∈ e → v ∉ f := by
        intro e he f hf v hve hvf
        have h := (hN'.1 f hf).2 v hvf
        rw [Finset.mem_sdiff] at h
        exact h.2 (mem_cover.mpr ⟨e, he, hve⟩)
      rw [mem_matchFam]
      refine ⟨fun e he => ?_, fun e he f hf hef v hve hvf => ?_⟩
      · rcases Finset.mem_union.mp he with he | he
        · exact hS'.1 e he
        · exact ⟨(hN'.1 e he).1, fun v _ => Finset.mem_univ v⟩
      · rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
        · exact hS'.2 e he f hf hef v hve hvf
        · exact havoid e he f hf v hve hvf
        · exact havoid f hf e he v hvf hve
        · exact hN'.2 e he f hf hef v hve hvf
    · rw [Finset.card_union_of_disjoint hdisj, hc]
      omega
  · intro M hM
    simp only [Finset.mem_filter] at hM
    exact Finset.union_sdiff_of_subset hM.2
  · intro N hN
    simp only [Finset.mem_filter] at hN
    exact Finset.union_sdiff_cancel_left (disjoint_of_avoid hN.1)

end

end Edit

open Edit in
/-- **(D.9)** (`proof.md` 757–763): the exact signed expansion over matchings of changed edges. -/
theorem editExpansion : EditExpansion := by
  intro V _ G K k
  -- the matchings of the complete graph with `k` edges, and those with at most `k` edges
  set 𝓣 : Finset (Finset (Sym2 V)) :=
    (matchFam (⊤ : SimpleGraph V) Finset.univ).filter fun M => M.card = k with h𝓣
  set 𝓢 : Finset (Finset (Sym2 V)) :=
    (matchFam (⊤ : SimpleGraph V) Finset.univ).filter fun S => S.card ≤ k with h𝓢
  have h1 : (matchCount G k : ℤ) = ∑ M ∈ 𝓣, ∏ e ∈ M, ind G e := by
    rw [← matchCountIn_univ, matchCountIn_eq_sum_prod]
  have h2 : ∀ M ∈ 𝓣, ∏ e ∈ M, ind G e
      = ∑ S ∈ M.powerset, (∏ e ∈ S, eps G K e) * ∏ e ∈ M \ S, ind K e := by
    intro M _
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun e _ => (eps_add_ind G K e).symm
  have h3 : ∑ M ∈ 𝓣, ∑ S ∈ M.powerset, (∏ e ∈ S, eps G K e) * ∏ e ∈ M \ S, ind K e
      = ∑ S ∈ 𝓢, ∑ M ∈ 𝓣.filter (fun M => S ⊆ M),
          (∏ e ∈ S, eps G K e) * ∏ e ∈ M \ S, ind K e := by
    refine Finset.sum_comm' fun M S => ?_
    simp only [h𝓣, h𝓢, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hM, hc⟩, hSM⟩
      refine ⟨⟨⟨hM, hc⟩, hSM⟩, ?_, hc ▸ Finset.card_le_card hSM⟩
      rw [mem_matchFam] at hM ⊢
      exact ⟨fun e he => hM.1 e (hSM he), fun e he f hf => hM.2 e (hSM he) f (hSM hf)⟩
    · rintro ⟨⟨hM, hSM⟩, -⟩
      exact ⟨hM, hSM⟩
  have h4 : ∀ S ∈ 𝓢, ∑ M ∈ 𝓣.filter (fun M => S ⊆ M),
        (∏ e ∈ S, eps G K e) * ∏ e ∈ M \ S, ind K e
      = (∏ e ∈ S, eps G K e)
          * (matchCountIn K (Finset.univ \ cover S) (k - S.card) : ℤ) := by
    intro S hS
    rw [h𝓢, Finset.mem_filter] at hS
    rw [← Finset.mul_sum, sum_supersets K hS.1 hS.2]
  have hsub : (editFam G K).filter (fun S => S.card ≤ k) ⊆ 𝓢 := by
    intro S hS
    rw [Finset.mem_filter, editFam, mem_matchFam_iff_top] at hS
    rw [h𝓢, Finset.mem_filter]
    exact ⟨hS.1.1, hS.2⟩
  rw [h1, Finset.sum_congr rfl h2, h3, Finset.sum_congr rfl h4]
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_filter, editFam, mem_matchFam_iff_top] at hS
    rw [prod_eps_eq_editSign hS.1.2]
  · intro S hS hnot
    rw [h𝓢, Finset.mem_filter] at hS
    have hex : ∃ e ∈ S, e ∉ (symmDiff G K).edgeSet := by
      by_contra hcon
      have hcon : ∀ e ∈ S, e ∈ (symmDiff G K).edgeSet := fun e he => by
        by_contra hne
        exact hcon ⟨e, he, hne⟩
      exact hnot (Finset.mem_filter.mpr
        ⟨(mem_matchFam_iff_top (symmDiff G K)).mpr ⟨hS.1, hcon⟩, hS.2⟩)
    obtain ⟨e, he, hne⟩ := hex
    rw [prod_eps_eq_zero he hne, zero_mul]

end Fixed

end UpperMatching
