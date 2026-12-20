import UpperMatching.Interior.Tree.Paths

/-!
# Lemma 4.4: the low orders and the two local defects

* `sgnSum_two_sum`, `sgnSum_three_sum`: in a `d`-regular graph the sum of the discrepancies
  `sd` over the paths with two edges is `-Tri`, and over the paths with three edges it is
  `Ups - R` with `0 ≤ R ≤ d · Tri` (`proof.md`, line 347).
* `Tri_eq`, `Ups_eq`: `Tri` is six times the number of triangles and `Ups` is the number of
  ordered three-edge paths on four distinct vertices with nonadjacent ends.
* `Tri_blockGraph`, `Ups_blockGraph`: both vanish for `r · K_{d,d}`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Tree

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}

section Regular

variable (hreg : ∀ v, (nbr G v).card = d)
include hreg

lemma sd_two {v w u : V} (hvw : G.Adj v w) (hwu : G.Adj w u) :
    sd G d u [w, v] = -(if G.Adj v u then 1 else 0 : ℤ) := by
  have h1 := card_av_cons (G := G) (v := u) (u := w) (anc := [v])
    (by simpa using G.ne_of_adj hvw.symm)
  have h2 := card_av_cons (G := G) (v := u) (u := v) (anc := []) (by simp)
  rw [av_nil, hreg u] at h2
  simp only [hwu.symm, ite_true, G.adj_comm u v] at h1 h2
  unfold sd alpha
  simp only [List.length_cons, List.length_nil]
  split_ifs at h2 ⊢ <;> omega

lemma sgnSum_two (v : V) : sgnSum G d 2 v [] = -(tau G v : ℤ) := by
  simp only [sgnSum, tau, av_nil]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mem_nbr] at hw
  rw [← Finset.sum_neg_distrib]
  have h1 : ∀ u ∈ av G w [v], sd G d u [w, v] = -(if G.Adj v u then 1 else 0 : ℤ) := by
    intro u hu
    rw [mem_av] at hu
    exact sd_two hreg hw hu.1
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset (av_subset_nbr w [v]) fun u hu hnu => ?_
  rw [mem_nbr] at hu
  have : u = v := by
    by_contra hne
    exact hnu (mem_av.mpr ⟨hu, by simpa using hne⟩)
  subst this
  simp

/-- The paths with two edges: the discrepancies are the triangles (`proof.md`, line 347). -/
theorem sgnSum_two_sum : ∑ v, sgnSum G d 2 v [] = -(Tri G : ℤ) := by
  rw [Finset.sum_congr rfl fun v _ => sgnSum_two hreg v, Finset.sum_neg_distrib, Tri]
  push_cast
  rfl

lemma sd_three {v w u x : V} (hvw : G.Adj v w) (hwu : G.Adj w u) (huv : u ≠ v)
    (hux : G.Adj u x) (hxw : x ≠ w) (hxv : x ≠ v) :
    sd G d x [u, w, v]
      = (if ¬ G.Adj v x then 1 else 0 : ℤ) - (if G.Adj w x then 1 else 0 : ℤ) := by
  have h1 := card_av_cons (G := G) (v := x) (u := u) (anc := [w, v])
    (by simpa using ⟨G.ne_of_adj hwu.symm, huv⟩)
  have h2 := card_av_cons (G := G) (v := x) (u := w) (anc := [v])
    (by simpa using G.ne_of_adj hvw.symm)
  have h3 := card_av_cons (G := G) (v := x) (u := v) (anc := []) (by simp)
  rw [av_nil, hreg x] at h3
  have hd2 : 2 ≤ d := by
    rw [← hreg u, ← Finset.card_pair hxw.symm]
    refine Finset.card_le_card fun y hy => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_nbr.mpr hwu.symm
    · exact mem_nbr.mpr hux
  simp only [hux.symm, ite_true, G.adj_comm x w, G.adj_comm x v] at h1 h2 h3
  unfold sd alpha
  simp only [List.length_cons, List.length_nil]
  split_ifs at h2 h3 ⊢ <;> omega

/-- The paths with three edges (`proof.md`, line 347): the discrepancies are the three-edge
paths with nonadjacent ends, up to `d` times the number of triangles. -/
theorem sgnSum_three_sum :
    ∃ R : ℕ, R ≤ d * Tri G ∧ ∑ v, sgnSum G d 3 v [] = (Ups G : ℤ) - (R : ℤ) := by
  refine ⟨∑ v, ∑ w ∈ av G v [], ∑ u ∈ av G w [v], ∑ x ∈ av G u [w, v],
    (if G.Adj w x then 1 else 0), ?_, ?_⟩
  · calc ∑ v, ∑ w ∈ av G v [], ∑ u ∈ av G w [v], ∑ x ∈ av G u [w, v],
          (if G.Adj w x then 1 else 0)
        ≤ ∑ v, ∑ w ∈ nbr G v, tau G w := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [av_nil]
          refine Finset.sum_le_sum fun w _ => ?_
          rw [tau]
          exact (Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset (av_subset_nbr _ _)).trans
            (Finset.sum_le_sum_of_subset (av_subset_nbr _ _))
      _ ≤ d * Tri G := sum_nbr_le (fun v => (hreg v).le) _
  · rw [Ups]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [sgnSum, ups, av_nil]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [mem_nbr] at hw
    -- the sum over `u`
    have hu : ∀ u ∈ av G w [v], ∑ x ∈ av G u [w, v], sd G d x [u, w, v]
        = ∑ e ∈ nbr G u, (if ¬ G.Adj v e ∧ v ≠ e then 1 else 0 : ℤ)
          - ∑ x ∈ av G u [w, v], (if G.Adj w x then 1 else 0 : ℤ) := by
      intro u hu
      rw [mem_av] at hu
      have huv : u ≠ v := by simpa using hu.2
      have hx : ∀ x ∈ av G u [w, v], sd G d x [u, w, v]
          = (if ¬ G.Adj v x ∧ v ≠ x then 1 else 0 : ℤ) - (if G.Adj w x then 1 else 0 : ℤ) := by
        intro x hx
        rw [mem_av] at hx
        have hx2 : x ≠ w ∧ x ≠ v := by simpa using hx.2
        rw [sd_three hreg hw hu.1 huv hx.1 hx2.1 hx2.2]
        simp [hx2.2.symm]
      rw [Finset.sum_congr rfl hx, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_subset (av_subset_nbr u [w, v]) fun e he hne => ?_
      rw [mem_nbr] at he
      have : e = w ∨ e = v := by
        by_contra hc
        rw [not_or] at hc
        exact hne (mem_av.mpr ⟨he, by simpa using hc⟩)
      rcases this with rfl | rfl
      · simp [hw]
      · simp
    rw [Finset.sum_congr rfl hu, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_subset (av_subset_nbr w [v]) fun u hu hnu => ?_
    rw [mem_nbr] at hu
    have : u = v := by
      by_contra hne
      exact hnu (mem_av.mpr ⟨hu, by simpa using hne⟩)
    subst this
    refine Finset.sum_eq_zero fun e he => ?_
    rw [mem_nbr] at he
    simp [he]

end Regular

/-! ### The two local defects -/

/-- `Ups` is the number of ordered three-edge paths on four distinct vertices with nonadjacent
ends (the definition of `Inst.U`). -/
theorem Ups_eq (G : SimpleGraph V) :
    Ups G = Set.ncard {p : V × V × V × V |
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧
        ¬ G.Adj p.1 p.2.2.2 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.1 ≠ p.2.2.2} := by
  have hset : {p : V × V × V × V |
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧
        ¬ G.Adj p.1 p.2.2.2 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.1 ≠ p.2.2.2}
      = ↑((Finset.univ : Finset (V × V × V × V)).filter fun p =>
          G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧
            ¬ G.Adj p.1 p.2.2.2 ∧ p.1 ≠ p.2.2.2) := by
    ext ⟨a, b, c, e⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3, h4, -, -, h7⟩
      exact ⟨h1, h2, h3, h4, h7⟩
    · rintro ⟨h1, h2, h3, h4, h7⟩
      exact ⟨h1, h2, h3, h4, fun h => h4 (h ▸ h3), fun h => h4 (h ▸ h1), h7⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  simp only [Fintype.sum_prod_type, Ups, ups, nbr, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : G.Adj a b
  · simp only [h1, true_and, ite_true]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h2 : G.Adj b c
    · simp only [h2, true_and, ite_true]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h3 : G.Adj c e <;> simp [h3]
    · simp [h2]
  · simp [h1]

lemma triple_eq {x y z a b c : V} (h : ({a, b, c} : Finset V) = {x, y, z}) :
    (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ (c = x ∨ c = y ∨ c = z) := by
  have ha : a ∈ ({x, y, z} : Finset V) := h ▸ by simp
  have hb : b ∈ ({x, y, z} : Finset V) := h ▸ by simp
  have hc : c ∈ ({x, y, z} : Finset V) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  exact ⟨ha, hb, hc⟩

/-- `Tri` is six times the number of triangles. -/
theorem Tri_eq (G : SimpleGraph V) :
    Tri G = 6 * Set.ncard {t : Finset V | G.IsNClique 3 t} := by
  have hset : {t : Finset V | G.IsNClique 3 t}
      = ↑((Finset.univ : Finset (Finset V)).filter fun t => G.IsNClique 3 t) := by
    ext t
    simp
  rw [hset, Set.ncard_coe_finset]
  -- `Tri` as the number of ordered triangles
  have hT : Tri G = ((Finset.univ : Finset (V × V × V)).filter fun p =>
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type, Tri, tau, nbr, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : G.Adj a b
    · simp only [h1, true_and, ite_true]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h2 : G.Adj b c <;> simp [h2]
    · simp [h1]
  rw [hT, Finset.card_eq_sum_card_fiberwise
    (f := fun p : V × V × V => ({p.1, p.2.1, p.2.2} : Finset V))
    (t := (Finset.univ : Finset (Finset V)).filter fun t => G.IsNClique 3 t)]
  · rw [Finset.sum_congr rfl (g := fun _ => 6), Finset.sum_const, smul_eq_mul, mul_comm]
    intro t ht
    rw [Finset.mem_filter, SimpleGraph.is3Clique_iff] at ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := ht.2
    have nxy := G.ne_of_adj hxy
    have nxz := G.ne_of_adj hxz
    have nyz := G.ne_of_adj hyz
    have hfib : ((Finset.univ : Finset (V × V × V)).filter fun p =>
          G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2).filter
          (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {x, y, z})
        = {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, hbc, hac⟩, h⟩
        have nab := G.ne_of_adj hab
        have nbc := G.ne_of_adj hbc
        have nac := G.ne_of_adj hac
        obtain ⟨ha, hb, hc⟩ := triple_eq h
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;> simp_all
      · have e1 : ({x, z, y} : Finset V) = {x, y, z} := by ext w; simp; tauto
        have e2 : ({y, x, z} : Finset V) = {x, y, z} := by ext w; simp; tauto
        have e3 : ({y, z, x} : Finset V) = {x, y, z} := by ext w; simp; tauto
        have e4 : ({z, x, y} : Finset V) = {x, y, z} := by ext w; simp; tauto
        have e5 : ({z, y, x} : Finset V) = {x, y, z} := by ext w; simp; tauto
        rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨hxy, hyz, hxz⟩, rfl⟩
        · exact ⟨⟨hxz, hyz.symm, hxy⟩, e1⟩
        · exact ⟨⟨hxy.symm, hxz, hyz⟩, e2⟩
        · exact ⟨⟨hyz, hxz.symm, hxy.symm⟩, e3⟩
        · exact ⟨⟨hxz.symm, hxy, hyz.symm⟩, e4⟩
        · exact ⟨⟨hyz.symm, hxy.symm, hxz.symm⟩, e5⟩
    rw [hfib]
    simp [nxy, nxz, nyz, nxy.symm, nxz.symm, nyz.symm]
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hp'.2.1, hp'.2.2.2, hp'.2.2.1⟩

/-! ### The benchmark has no defect -/

lemma blockGraph_adj_two {d r : ℕ} {a b c : Fin r × (Fin d ⊕ Fin d)}
    (h1 : (blockGraph d r).Adj a b) (h2 : (blockGraph d r).Adj b c) :
    ¬ (blockGraph d r).Adj a c := by
  rw [blockGraph_adj] at h1 h2 ⊢
  rcases a with ⟨i, a | a⟩ <;> rcases b with ⟨j, b | b⟩ <;> rcases c with ⟨k, c | c⟩ <;>
    simp_all

lemma blockGraph_adj_three {d r : ℕ} {a b c e : Fin r × (Fin d ⊕ Fin d)}
    (h1 : (blockGraph d r).Adj a b) (h2 : (blockGraph d r).Adj b c)
    (h3 : (blockGraph d r).Adj c e) : (blockGraph d r).Adj a e := by
  rw [blockGraph_adj] at h1 h2 h3 ⊢
  rcases a with ⟨i, a | a⟩ <;> rcases b with ⟨j, b | b⟩ <;> rcases c with ⟨k, c | c⟩ <;>
    rcases e with ⟨l, e | e⟩ <;> simp_all

theorem Tri_blockGraph (d r : ℕ) : Tri (blockGraph d r) = 0 := by
  rw [Tri]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [tau]
  refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
  rw [mem_nbr] at hb hc
  simp [blockGraph_adj_two hb hc]

theorem Ups_blockGraph (d r : ℕ) : Ups (blockGraph d r) = 0 := by
  rw [Ups]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [ups]
  refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc =>
    Finset.sum_eq_zero fun e he => ?_
  rw [mem_nbr] at hb hc he
  simp [blockGraph_adj_three hb hc he]

end Tree

end UpperMatching
