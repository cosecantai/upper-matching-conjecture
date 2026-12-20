import UpperMatching.Interior.Statements
import UpperMatching.Block

/-!
# The last assertion of Lemma 4.4: no local defect means `r · K_{d,d}`

`proof.md`, line 351.  A `d`-regular graph on `2 d r` vertices with no triangle (`T = 0`) and no
three-edge path on four distinct vertices with nonadjacent ends (`U = 0`) is a disjoint union of
`r` copies of `K_{d,d}`; here in the form used later: its matching polynomial is `blockPoly d ^ r`.

* `NoDefectAux.matchPoly_completeBipartite`: the matching polynomial of a complete bipartite piece
  with independent sides of sizes `a`, `b` is `kPoly a b`;
* `NoDefectAux.exists_pow_of_closed`: a vertex set closed under adjacency has `2 d k` vertices
  and matching polynomial `blockPoly d ^ k`, for some `k`;
* `noDefect : NoDefect`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace NoDefectAux

section General

variable {V : Type*} (G : SimpleGraph V)

/-- The matching polynomial of a complete bipartite piece: every vertex of `A` is adjacent to
every vertex of `B`, and neither `A` nor `B` spans an edge. -/
lemma matchPoly_completeBipartite (A : Finset V) :
    ∀ B : Finset V, (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) → (∀ a ∈ A, ∀ a' ∈ A, ¬G.Adj a a') →
      (∀ b ∈ B, ∀ b' ∈ B, ¬G.Adj b b') →
      matchPoly G (A ∪ B) = kPoly A.card B.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro B _ _ hB
    rw [Finset.empty_union, Finset.card_empty, kPoly_zero_left]
    exact matchPoly_eq_one_of_indep _ hB
  | insert v A hvA ih =>
    intro B hAB hA hB
    have hvI : v ∈ insert v A := Finset.mem_insert_self v A
    have hAB' : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha =>
      hAB a (Finset.mem_insert_of_mem ha)
    have hA' : ∀ a ∈ A, ∀ a' ∈ A, ¬G.Adj a a' := fun a ha a' ha' =>
      hA a (Finset.mem_insert_of_mem ha) a' (Finset.mem_insert_of_mem ha')
    have hvB : v ∉ B := fun h => (hAB v hvI v h).ne rfl
    have hvAB : v ∉ A ∪ B := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hvA h
      · exact hvB h
    have hfilter : (A ∪ B).filter (G.Adj v) = B := by
      ext w
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hw | hw, hadj⟩
        · exact absurd hadj (hA v hvI w (Finset.mem_insert_of_mem hw))
        · exact hw
      · intro hw
        exact ⟨Or.inr hw, hAB v hvI w hw⟩
    have hterm : ∀ w ∈ B, X * matchPoly G ((A ∪ B).erase w)
        = X * kPoly A.card (B.card - 1) := by
      intro w hw
      have hwA : w ∉ A := fun h => (hAB' w h w hw).ne rfl
      have he : (A ∪ B).erase w = A ∪ B.erase w := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hx, h | h⟩
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        · rintro (h | h)
          · exact ⟨fun hxw => hwA (hxw ▸ h), Or.inl h⟩
          · exact ⟨h.1, Or.inr h.2⟩
      rw [he, ih (B.erase w)
          (fun a ha b hb => hAB' a ha b (Finset.mem_of_mem_erase hb)) hA'
          (fun b hb b' hb' => hB b (Finset.mem_of_mem_erase hb) b' (Finset.mem_of_mem_erase hb')),
        Finset.card_erase_of_mem hw]
    rw [Finset.insert_union, matchPoly_insert _ hvAB, ih B hAB' hA' hB, hfilter,
      Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_insert_of_notMem hvA, kPoly_succ]

variable [Fintype V]

/-- The neighbourhood of a vertex as a finite set. -/
noncomputable def nb (v : V) : Finset V := Finset.univ.filter (G.Adj v)

variable {G}

lemma mem_nb {v w : V} : w ∈ nb G v ↔ G.Adj v w := by
  rw [nb, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ w, h⟩⟩

/-- In a `d`-regular graph (`d ≥ 1`) with no triangle in which the ends of every three-edge path
on four distinct vertices are adjacent, a set of vertices closed under adjacency has `2 d k`
vertices and matching polynomial `blockPoly d ^ k`, for some `k`: it is a union of `k`
components, each of them a `K_{d,d}`. -/
lemma exists_pow_of_closed {d : ℕ} (hd : 0 < d) (hdeg : ∀ v : V, (nb G v).card = d)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬G.Adj a c)
    (hpath : ∀ a b c e : V, G.Adj a b → G.Adj b c → G.Adj c e → a ≠ c → b ≠ e → a ≠ e →
      G.Adj a e) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → (∀ a ∈ S, ∀ b : V, G.Adj a b → b ∈ S) →
      ∃ k : ℕ, S.card = 2 * d * k ∧ matchPoly G S = blockPoly d ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · exact ⟨0, by simp, by rw [matchPoly_empty, pow_zero]⟩
    -- an edge `uv`
    obtain ⟨v, hv⟩ : (nb G u).Nonempty := by
      rw [← Finset.card_pos, hdeg]; exact hd
    have huv : G.Adj u v := mem_nb.mp hv
    have hvS : v ∈ S := hS u hu v huv
    -- the two sides
    have hAB : ∀ a ∈ nb G v, ∀ b ∈ nb G u, G.Adj a b := by
      intro a ha b hb
      have hva : G.Adj v a := mem_nb.mp ha
      have hub : G.Adj u b := mem_nb.mp hb
      by_cases hau : a = u
      · rw [hau]; exact hub
      by_cases hbv : b = v
      · rw [hbv]; exact hva.symm
      refine hpath a v u b hva.symm huv.symm hub hau (fun h => hbv h.symm) ?_
      rintro rfl
      exact htri v a u hva hub.symm huv.symm
    have hA : ∀ a ∈ nb G v, ∀ a' ∈ nb G v, ¬G.Adj a a' := fun a ha a' ha' =>
      htri a v a' (mem_nb.mp ha).symm (mem_nb.mp ha')
    have hB : ∀ b ∈ nb G u, ∀ b' ∈ nb G u, ¬G.Adj b b' := fun b hb b' hb' =>
      htri b u b' (mem_nb.mp hb).symm (mem_nb.mp hb')
    -- the neighbourhoods of the vertices of the piece
    have hNa : ∀ a ∈ nb G v, nb G a = nb G u := by
      intro a ha
      refine (Finset.eq_of_subset_of_card_le (fun b hb => mem_nb.mpr (hAB a ha b hb)) ?_).symm
      rw [hdeg, hdeg]
    have hNb : ∀ b ∈ nb G u, nb G b = nb G v := by
      intro b hb
      refine (Finset.eq_of_subset_of_card_le
        (fun a ha => mem_nb.mpr (hAB a ha b hb).symm) ?_).symm
      rw [hdeg, hdeg]
    have hdisj : Disjoint (nb G v) (nb G u) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (hAB a ha a hb).ne rfl
    have hcardP : (nb G v ∪ nb G u).card = 2 * d := by
      rw [Finset.card_union_of_disjoint hdisj, hdeg, hdeg]; ring
    have hsub : nb G v ∪ nb G u ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hS v hvS x (mem_nb.mp h)
      · exact hS u hu x (mem_nb.mp h)
    -- no edge leaves the piece
    have hstay : ∀ x ∈ nb G v ∪ nb G u, ∀ y : V, G.Adj x y → y ∈ nb G v ∪ nb G u := by
      intro x hx y hxy
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_right _ (hNa x h ▸ mem_nb.mpr hxy)
      · exact Finset.mem_union_left _ (hNb x h ▸ mem_nb.mpr hxy)
    have hno : ∀ x ∈ nb G v ∪ nb G u, ∀ y ∈ S \ (nb G v ∪ nb G u), ¬G.Adj x y :=
      fun x hx y hy hxy => (Finset.mem_sdiff.mp hy).2 (hstay x hx y hxy)
    have hS' : ∀ a ∈ S \ (nb G v ∪ nb G u), ∀ b : V, G.Adj a b → b ∈ S \ (nb G v ∪ nb G u) := by
      intro a ha b hab
      rw [Finset.mem_sdiff]
      exact ⟨hS a (Finset.mem_sdiff.mp ha).1 b hab, fun hb => hno b hb a ha hab.symm⟩
    have hunion : nb G v ∪ nb G u ∪ S \ (nb G v ∪ nb G u) = S :=
      Finset.union_sdiff_of_subset hsub
    have hcard : S.card = 2 * d + (S \ (nb G v ∪ nb G u)).card := by
      conv_lhs => rw [← hunion]
      rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, hcardP]
    obtain ⟨k, hk1, hk2⟩ := ih (S \ (nb G v ∪ nb G u)).card (by omega) _ rfl hS'
    refine ⟨k + 1, ?_, ?_⟩
    · rw [hcard, hk1]; ring
    · rw [← hunion, matchPoly_union G Finset.disjoint_sdiff hno, hk2,
        matchPoly_completeBipartite G _ _ hAB hA hB, hdeg, hdeg, kPoly_self, pow_succ, mul_comm]

end General

end NoDefectAux

open NoDefectAux in
/-- The last assertion of Lemma 4.4 (`proof.md`, line 351): a `d`-regular graph on `2 d r`
vertices with `T = 0` and `U = 0` has the matching polynomial of `r · K_{d,d}`. -/
theorem noDefect : NoDefect := by
  intro Γ hT hU
  have hdeg : ∀ v : Γ.V, (nb Γ.G v).card = Γ.d := by
    intro v
    rw [← Γ.hreg.degree_eq v, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [mem_nb, SimpleGraph.mem_neighborFinset]
  rcases Nat.eq_zero_or_pos Γ.d with hd | hd
  · -- no edges
    have hindep : ∀ a ∈ (Finset.univ : Finset Γ.V), ∀ b ∈ (Finset.univ : Finset Γ.V),
        ¬Γ.G.Adj a b := by
      intro a _ b _ hab
      have h := hdeg a
      rw [hd, Finset.card_eq_zero] at h
      exact Finset.notMem_empty b (h ▸ mem_nb.mpr hab)
    have hb : blockPoly Γ.d = 1 := by
      rw [hd]; simp [blockPoly]
    rw [matchPoly_eq_one_of_indep _ hindep, hb, one_pow]
  · have htri : ∀ a b c : Γ.V, Γ.G.Adj a b → Γ.G.Adj b c → ¬Γ.G.Adj a c := by
      intro a b c hab hbc hac
      rw [Inst.T, Set.ncard_eq_zero (Set.toFinite _)] at hT
      have hmem : ({a, b, c} : Finset Γ.V) ∈ {t : Finset Γ.V | Γ.G.IsNClique 3 t} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      rw [hT] at hmem
      exact hmem
    have hpath : ∀ a b c e : Γ.V, Γ.G.Adj a b → Γ.G.Adj b c → Γ.G.Adj c e → a ≠ c → b ≠ e →
        a ≠ e → Γ.G.Adj a e := by
      intro a b c e hab hbc hce hac hbe hae
      by_contra hnot
      rw [Inst.U, Set.ncard_eq_zero (Set.toFinite _)] at hU
      have hmem : (a, b, c, e) ∈ {p : Γ.V × Γ.V × Γ.V × Γ.V |
          Γ.G.Adj p.1 p.2.1 ∧ Γ.G.Adj p.2.1 p.2.2.1 ∧ Γ.G.Adj p.2.2.1 p.2.2.2 ∧
            ¬Γ.G.Adj p.1 p.2.2.2 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.1 ≠ p.2.2.2} :=
        ⟨hab, hbc, hce, hnot, hac, hbe, hae⟩
      rw [hU] at hmem
      exact hmem
    obtain ⟨k, hk1, hk2⟩ := exists_pow_of_closed hd hdeg htri hpath _ Finset.univ rfl
      (fun _ _ b _ => Finset.mem_univ b)
    rw [Finset.card_univ, Γ.hV] at hk1
    have hkr : Γ.r = k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * Γ.d) hk1
    rw [hk2, hkr]

end UpperMatching
