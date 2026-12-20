import UpperMatching.Interior.Round.Classes

/-!
# Rounding the good edges: the two counting contradictions

`proof.md`, lines 469–471.

* `not_rel_gn`: no class is paired with itself, by counting triangles (uses `100 T ≤ d³`);
* `nq_eq`: every class has exactly `d` members, by counting three-edge paths between the ends of
  the missing pairs of paired classes (uses `100 U ≤ d⁴`).
-/

open Finset

open scoped Classical

namespace UpperMatching.Round

variable {Γ : Inst}

/-- The ordered triples of pairwise adjacent vertices are at most `27 T` (in fact `6 T`). -/
lemma card_triples_le :
    (univ.filter fun p : Γ.V × Γ.V × Γ.V =>
      Γ.G.Adj p.1 p.2.1 ∧ Γ.G.Adj p.1 p.2.2 ∧ Γ.G.Adj p.2.1 p.2.2).card ≤ 27 * Γ.T := by
  set S := univ.filter fun p : Γ.V × Γ.V × Γ.V =>
      Γ.G.Adj p.1 p.2.1 ∧ Γ.G.Adj p.1 p.2.2 ∧ Γ.G.Adj p.2.1 p.2.2 with hS
  let f : Γ.V × Γ.V × Γ.V → Finset Γ.V := fun p => {p.1, p.2.1, p.2.2}
  have himg : ∀ t ∈ S.image f, Γ.G.IsNClique 3 t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact SimpleGraph.is3Clique_triple_iff.mpr (Finset.mem_filter.mp hp).2
  have h1 : S.card ≤ 27 * (S.image f).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    have h3 : t.card = 3 := (himg t ht).card_eq
    have hsub : (S.filter fun p => f p = t) ⊆ t ×ˢ t ×ˢ t := by
      intro p hp
      have hpt := (Finset.mem_filter.mp hp).2
      rw [← hpt]
      simp [f]
    calc (S.filter fun p => f p = t).card ≤ (t ×ˢ t ×ˢ t).card := Finset.card_le_card hsub
      _ = 27 := by rw [Finset.card_product, Finset.card_product, h3]
  have h2 : (S.image f).card ≤ Γ.T := by
    unfold Inst.T
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun t ht => himg t (Finset.mem_coe.mp ht)) (Set.toFinite _)
  omega

/-- No class is paired with itself (`proof.md`, line 469). -/
lemma not_rel_gn (h : Hyp Γ) (hT : 100 * Γ.T ≤ Γ.d ^ 3) (u : Γ.V) : ¬ Rel Γ u (gn h u) := by
  intro hself
  have hrel : ∀ x, Rel Γ u x → ∀ y, Good Γ x y → Rel Γ x y := by
    intro x hx y hy
    exact (hx.symm.trans h hself).trans h (rel_nbr h hx (good_gn h u) hy)
  set m := Γ.d - 2 * Γ.b0 with hm
  have hm10 : 9 * Γ.d ≤ 10 * m := by
    have := h.hb; omega
  -- for a member `x`: pairs (good neighbour, common neighbour)
  have hin : ∀ x, Rel Γ u x → m * (9 * Γ.d) ≤ 10 * (univ.filter fun q : Γ.V × Γ.V =>
      Good Γ x q.1 ∧ (Γ.G.Adj x q.2 ∧ Γ.G.Adj q.1 q.2)).card := by
    intro x hx
    have h1 := mul_le_card_filter_prod (fun y => Good Γ x y)
      (fun y z => Γ.G.Adj x z ∧ Γ.G.Adj y z) 10 (9 * Γ.d) (fun y hy => (hrel x hx y hy).cn_ge)
    exact (Nat.mul_le_mul_right _ (le_goodDeg x)).trans h1
  have hout := mul_le_card_filter_prod (fun x => Rel Γ u x)
    (fun x (q : Γ.V × Γ.V) => Good Γ x q.1 ∧ (Γ.G.Adj x q.2 ∧ Γ.G.Adj q.1 q.2)) 10
    (m * (9 * Γ.d)) hin
  have hc : m ≤ (cls Γ u).card := by
    have := card_cls_add h u; omega
  have e1 : m * m * (9 * Γ.d) ≤ 270 * Γ.T := by
    calc m * m * (9 * Γ.d) = m * (m * (9 * Γ.d)) := by ring
      _ ≤ (cls Γ u).card * (m * (9 * Γ.d)) := Nat.mul_le_mul_right _ hc
      _ ≤ _ := hout
      _ ≤ 10 * (27 * Γ.T) := by
          refine Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card ?_) card_triples_le)
          intro p hp
          have hp2 := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2.2.1.1, hp2.2.2.1, hp2.2.2.2⟩
      _ = 270 * Γ.T := by ring
  have e2 : (9 * Γ.d) * (9 * Γ.d) ≤ (10 * m) * (10 * m) := Nat.mul_le_mul hm10 hm10
  have e3 : 729 * Γ.d ^ 3 ≤ 270 * Γ.d ^ 3 := by
    calc 729 * Γ.d ^ 3 = (9 * Γ.d) * (9 * Γ.d) * (9 * Γ.d) := by ring
      _ ≤ (10 * m) * (10 * m) * (9 * Γ.d) := Nat.mul_le_mul_right _ e2
      _ = 100 * (m * m * (9 * Γ.d)) := by ring
      _ ≤ 100 * (270 * Γ.T) := Nat.mul_le_mul_left _ e1
      _ = 270 * (100 * Γ.T) := by ring
      _ ≤ 270 * Γ.d ^ 3 := Nat.mul_le_mul_left _ hT
  have hpos : 0 < Γ.d ^ 3 := pow_pos h.hd 3
  omega

/-- The pairing has no fixed point. -/
lemma sig_ne (h : Hyp Γ) (hT : 100 * Γ.T ≤ Γ.d ^ 3) (q : Quotient (setoid h)) :
    sig h q ≠ q := by
  obtain ⟨u, rfl⟩ := mk_surj h q
  rw [sig_mk]
  intro e
  exact not_rel_gn h hT u ((mk_eq h).mp e).symm

/-- The paths counted by `U` are at least the quadruples `((u, v), (x, y))` with `v` in the
partner class of `u`, `u ≁ v`, `x` a good neighbour of `u` and `y` a common neighbour of `x`
and `v`. -/
lemma card_paths_le (h : Hyp Γ) (hT : 100 * Γ.T ≤ Γ.d ^ 3) :
    (univ.filter fun q : (Γ.V × Γ.V) × (Γ.V × Γ.V) =>
      (Rel Γ (gn h q.1.1) q.1.2 ∧ ¬ Γ.G.Adj q.1.1 q.1.2) ∧
        (Good Γ q.1.1 q.2.1 ∧ (Γ.G.Adj q.2.1 q.2.2 ∧ Γ.G.Adj q.1.2 q.2.2))).card ≤ Γ.U := by
  set S := univ.filter fun q : (Γ.V × Γ.V) × (Γ.V × Γ.V) =>
      (Rel Γ (gn h q.1.1) q.1.2 ∧ ¬ Γ.G.Adj q.1.1 q.1.2) ∧
        (Good Γ q.1.1 q.2.1 ∧ (Γ.G.Adj q.2.1 q.2.2 ∧ Γ.G.Adj q.1.2 q.2.2)) with hS
  let f : (Γ.V × Γ.V) × (Γ.V × Γ.V) → Γ.V × Γ.V × Γ.V × Γ.V :=
    fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hq
    simp only [f, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    rfl
  rw [← Finset.card_image_of_injective S hf, ← Set.ncard_coe_finset]
  unfold Inst.U
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  obtain ⟨⟨hrel, hnadj⟩, hgood, hxy, hvy⟩ := (Finset.mem_filter.mp hq).2
  refine ⟨hgood.1, hxy, hvy.symm, hnadj, ?_, ?_, ?_⟩
  · -- `u ≠ y`: `y` is adjacent to `v`, `u` is not
    intro e
    apply hnadj
    show Γ.G.Adj q.1.1 q.1.2
    have e' : q.1.1 = q.2.2 := e
    rw [e']
    exact hvy.symm
  · -- `x ≠ v`: `x` is adjacent to `u`, `v` is not
    intro e
    apply hnadj
    have e' : q.2.1 = q.1.2 := e
    rw [← e']
    exact hgood.1
  · -- `u ≠ v`: the classes of `u` and of its good neighbours are different
    intro e
    have e' : q.1.1 = q.1.2 := e
    rw [← e'] at hrel
    exact not_rel_gn h hT q.1.1 hrel.symm

/-- Every class has exactly `d` members (`proof.md`, line 471). -/
lemma nq_eq (h : Hyp Γ) (hT : 100 * Γ.T ≤ Γ.d ^ 3) (hU : 100 * Γ.U ≤ Γ.d ^ 4)
    (q : Quotient (setoid h)) : nq h q = Γ.d := by
  by_contra hne
  have hgt : Γ.d < nq h q := lt_of_le_of_ne (d_le_nq h q) (Ne.symm hne)
  set m := Γ.d - 2 * Γ.b0 with hm
  have hm10 : 9 * Γ.d ≤ 10 * m := by
    have := h.hb; omega
  -- the total excess
  set E := ∑ q, (nq h q - Γ.d) with hE
  have hEpos : 0 < E := by
    have h1 : nq h q - Γ.d ≤ E :=
      Finset.single_le_sum (f := fun q => nq h q - Γ.d) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)
    omega
  have hEdvd : Γ.d ∣ E := by
    have h1 : ∑ q, nq h q = Fintype.card (Quotient (setoid h)) * Γ.d + E := by
      rw [hE, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have := d_le_nq h q
      omega
    rw [sum_nq] at h1
    have h2 : Γ.d ∣ Fintype.card (Quotient (setoid h)) * Γ.d + E := by
      rw [← h1]; exact ⟨2 * Γ.r, by ring⟩
    exact (Nat.dvd_add_right (Dvd.intro_left _ rfl)).mp h2
  have hEd : Γ.d ≤ E := Nat.le_of_dvd hEpos hEdvd
  -- the number of missing pairs
  have hmiss : ∀ u, nq h (sig h (mk h u)) - Γ.d
      ≤ (univ.filter fun v => Rel Γ (gn h u) v ∧ ¬ Γ.G.Adj u v).card := by
    intro u
    rw [sig_mk, nq_mk]
    have hsub : cls Γ (gn h u) ⊆ (univ.filter fun v => Rel Γ (gn h u) v ∧ ¬ Γ.G.Adj u v)
        ∪ (univ.filter fun v => Γ.G.Adj u v) := by
      intro v hv
      have hv' := mem_cls.mp hv
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases ha : Γ.G.Adj u v
      · exact Or.inr ha
      · exact Or.inl ⟨hv', ha⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_nbrs] at h1
    omega
  have hpairs : Γ.d * Γ.d
      ≤ (univ.filter fun p : Γ.V × Γ.V => Rel Γ (gn h p.1) p.2 ∧ ¬ Γ.G.Adj p.1 p.2).card := by
    rw [card_filter_prod (fun u v => Rel Γ (gn h u) v ∧ ¬ Γ.G.Adj u v)]
    calc Γ.d * Γ.d ≤ Γ.d * E := Nat.mul_le_mul_left _ hEd
      _ = Γ.d * ∑ q, (nq h (sig h q) - Γ.d) := by
          congr 1
          rw [hE]
          exact (Equiv.sum_comp (Function.Involutive.toPerm (sig h) (sig_sig h))
            (fun q => nq h q - Γ.d)).symm
      _ = ∑ q, Γ.d * (nq h (sig h q) - Γ.d) := Finset.mul_sum _ _ _
      _ ≤ ∑ q, nq h q * (nq h (sig h q) - Γ.d) :=
          Finset.sum_le_sum fun q _ => Nat.mul_le_mul_right _ (d_le_nq h q)
      _ = ∑ u, (nq h (sig h (mk h u)) - Γ.d) :=
          (sum_comp_mk h (fun q => nq h (sig h q) - Γ.d)).symm
      _ ≤ _ := Finset.sum_le_sum fun u _ => hmiss u
  -- the paths between the ends of a missing pair
  have hin : ∀ p : Γ.V × Γ.V, (Rel Γ (gn h p.1) p.2 ∧ ¬ Γ.G.Adj p.1 p.2) →
      m * (9 * Γ.d) ≤ 10 * (univ.filter fun q : Γ.V × Γ.V =>
        Good Γ p.1 q.1 ∧ (Γ.G.Adj q.1 q.2 ∧ Γ.G.Adj p.2 q.2)).card := by
    intro p hp
    have h1 := mul_le_card_filter_prod (fun x => Good Γ p.1 x)
      (fun x y => Γ.G.Adj x y ∧ Γ.G.Adj p.2 y) 10 (9 * Γ.d)
      (fun x hx => ((rel_gn_of_good h hx).symm.trans h hp.1).cn_ge)
    exact (Nat.mul_le_mul_right _ (le_goodDeg p.1)).trans h1
  have hout := mul_le_card_filter_prod
    (fun p : Γ.V × Γ.V => Rel Γ (gn h p.1) p.2 ∧ ¬ Γ.G.Adj p.1 p.2)
    (fun (p : Γ.V × Γ.V) (q : Γ.V × Γ.V) =>
      Good Γ p.1 q.1 ∧ (Γ.G.Adj q.1 q.2 ∧ Γ.G.Adj p.2 q.2)) 10 (m * (9 * Γ.d)) hin
  have e1 : Γ.d * Γ.d * (m * (9 * Γ.d)) ≤ 10 * Γ.U := by
    calc Γ.d * Γ.d * (m * (9 * Γ.d)) ≤ _ := Nat.mul_le_mul_right _ hpairs
      _ ≤ _ := hout
      _ ≤ 10 * Γ.U := by
          refine Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card ?_) (card_paths_le h hT))
          intro p hp
          have hp2 := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩
  have e2 : 81 * Γ.d ^ 4 ≤ Γ.d ^ 4 := by
    calc 81 * Γ.d ^ 4 = Γ.d * Γ.d * ((9 * Γ.d) * (9 * Γ.d)) := by ring
      _ ≤ Γ.d * Γ.d * ((10 * m) * (9 * Γ.d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm10)
      _ = 10 * (Γ.d * Γ.d * (m * (9 * Γ.d))) := by ring
      _ ≤ 10 * (10 * Γ.U) := Nat.mul_le_mul_left _ e1
      _ = 100 * Γ.U := by ring
      _ ≤ Γ.d ^ 4 := hU
  have hpos : 0 < Γ.d ^ 4 := pow_pos h.hd 4
  omega

end UpperMatching.Round
