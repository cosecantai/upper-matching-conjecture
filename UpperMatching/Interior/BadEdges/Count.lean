import UpperMatching.Interior.Statements

/-!
# Lemma 4.7, step 1: the deterministic count

Counting lemmas for dependent choices, and the count of the configurations
`u ~ w`, `v ~ z`, `w ~ s`, `s ~ t`, `t ≁ z` on six distinct vertices attached to an oriented
bad edge `(u, v)` (`proof.md`, lines 436–440): there are at least `d⁴ / 80` of them when
`d ≥ 800`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching.BadEdges

/-! ### Counting dependent choices -/

section Counting

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- The number of elements with a property (no decidability instance in the statement). -/
noncomputable def cnt (p : α → Prop) : ℕ :=
  (@Finset.filter α p (Classical.decPred p) Finset.univ).card

lemma cnt_eq_card (p : α → Prop) [DecidablePred p] : cnt p = (univ.filter p).card := by
  unfold cnt
  congr 1
  exact Finset.filter_congr_decidable _ _ _

lemma cnt_mono {p q : α → Prop} (h : ∀ x, p x → q x) : cnt p ≤ cnt q :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun x _ => h x)

lemma cnt_congr {p q : α → Prop} (h : ∀ x, p x ↔ q x) : cnt p = cnt q :=
  le_antisymm (cnt_mono fun x => (h x).mp) (cnt_mono fun x => (h x).mpr)

lemma cnt_eq_sum (p : α → Prop) : cnt p = ∑ x, if p x then 1 else 0 := by
  rw [cnt, Finset.card_filter]

lemma cnt_cast (p : α → Prop) : (cnt p : ℝ) = ∑ x, if p x then (1 : ℝ) else 0 := by
  rw [cnt_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

lemma cnt_pair (a : α → Prop) (b : α → β → Prop) :
    cnt (fun p : α × β => a p.1 ∧ b p.1 p.2) = ∑ x, if a x then cnt (b x) else 0 := by
  rw [cnt_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : a x
  · simp only [hx, true_and, ite_true]
    rw [cnt_eq_sum]
  · simp [hx]

lemma cnt_pair_le (a : α → Prop) (b : α → β → Prop) {A B : ℕ}
    (hA : cnt a ≤ A) (hB : ∀ x, a x → cnt (b x) ≤ B) :
    cnt (fun p : α × β => a p.1 ∧ b p.1 p.2) ≤ A * B := by
  rw [cnt_pair]
  calc (∑ x, if a x then cnt (b x) else 0) ≤ ∑ x, (if a x then 1 else 0) * B :=
        Finset.sum_le_sum fun x _ => by
          by_cases hx : a x
          · simpa [hx] using hB x hx
          · simp [hx]
    _ = cnt a * B := by rw [← Finset.sum_mul, ← cnt_eq_sum]
    _ ≤ A * B := Nat.mul_le_mul_right _ hA

lemma cnt_pair_ge (a : α → Prop) (b : α → β → Prop) {A B : ℕ}
    (hA : A ≤ cnt a) (hB : ∀ x, a x → B ≤ cnt (b x)) :
    A * B ≤ cnt (fun p : α × β => a p.1 ∧ b p.1 p.2) := by
  rw [cnt_pair]
  calc A * B ≤ cnt a * B := Nat.mul_le_mul_right _ hA
    _ = ∑ x, (if a x then 1 else 0) * B := by rw [← Finset.sum_mul, ← cnt_eq_sum]
    _ ≤ ∑ x, if a x then cnt (b x) else 0 :=
        Finset.sum_le_sum fun x _ => by
          by_cases hx : a x
          · simpa [hx] using hB x hx
          · simp [hx]

lemma cnt_quad_le (a : α → Prop) (b : α → β → Prop) (c : α → β → γ → Prop)
    (e : α → β → γ → δ → Prop) {A B C E : ℕ}
    (hA : cnt a ≤ A) (hB : ∀ x, a x → cnt (b x) ≤ B)
    (hC : ∀ x y, a x → b x y → cnt (c x y) ≤ C)
    (hE : ∀ x y z, a x → b x y → c x y z → cnt (e x y z) ≤ E) :
    cnt (fun p : α × β × γ × δ =>
      a p.1 ∧ b p.1 p.2.1 ∧ c p.1 p.2.1 p.2.2.1 ∧ e p.1 p.2.1 p.2.2.1 p.2.2.2)
      ≤ A * B * C * E := by
  have h := cnt_pair_le a
    (fun x (q : β × γ × δ) => b x q.1 ∧ c x q.1 q.2.1 ∧ e x q.1 q.2.1 q.2.2) (B := B * (C * E)) hA
    (fun x hx => cnt_pair_le (b x) (fun y (q : γ × δ) => c x y q.1 ∧ e x y q.1 q.2)
      (B := C * E) (hB x hx)
      (fun y hy => cnt_pair_le (c x y) (e x y) (hC x y hx hy) (fun z hz => hE x y z hx hy hz)))
  calc _ ≤ A * (B * (C * E)) := h
    _ = A * B * C * E := by ring

/-- The same bound for any predicate that implies a chain of dependent choices. -/
lemma cnt_quad_le' (q : α × β × γ × δ → Prop) (a : α → Prop) (b : α → β → Prop)
    (c : α → β → γ → Prop) (e : α → β → γ → δ → Prop) {A B C E : ℕ}
    (hq : ∀ p, q p → a p.1 ∧ b p.1 p.2.1 ∧ c p.1 p.2.1 p.2.2.1 ∧ e p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hA : cnt a ≤ A) (hB : ∀ x, a x → cnt (b x) ≤ B)
    (hC : ∀ x y, a x → b x y → cnt (c x y) ≤ C)
    (hE : ∀ x y z, a x → b x y → c x y z → cnt (e x y z) ≤ E) :
    cnt q ≤ A * B * C * E :=
  (cnt_mono hq).trans (cnt_quad_le a b c e hA hB hC hE)

lemma cnt_quad_ge (a : α → Prop) (b : α → β → Prop) (c : α → β → γ → Prop)
    (e : α → β → γ → δ → Prop) {A B C E : ℕ}
    (hA : A ≤ cnt a) (hB : ∀ x, a x → B ≤ cnt (b x))
    (hC : ∀ x y, a x → b x y → C ≤ cnt (c x y))
    (hE : ∀ x y z, a x → b x y → c x y z → E ≤ cnt (e x y z)) :
    A * B * C * E ≤ cnt (fun p : α × β × γ × δ =>
      a p.1 ∧ b p.1 p.2.1 ∧ c p.1 p.2.1 p.2.2.1 ∧ e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h := cnt_pair_ge a
    (fun x (q : β × γ × δ) => b x q.1 ∧ c x q.1 q.2.1 ∧ e x q.1 q.2.1 q.2.2) (B := B * (C * E)) hA
    (fun x hx => cnt_pair_ge (b x) (fun y (q : γ × δ) => c x y q.1 ∧ e x y q.1 q.2)
      (B := C * E) (hB x hx)
      (fun y hy => cnt_pair_ge (c x y) (e x y) (hC x y hx hy) (fun z hz => hE x y z hx hy hz)))
  calc A * B * C * E = A * (B * (C * E)) := by ring
    _ ≤ _ := h

lemma cnt_or_le (p q : α → Prop) : cnt (fun x => p x ∨ q x) ≤ cnt p + cnt q := by
  rw [cnt_eq_sum, cnt_eq_sum p, cnt_eq_sum q, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

lemma cnt_le_of_subset {p : α → Prop} (t : Finset α) (h : ∀ x, p x → x ∈ t) :
    cnt p ≤ t.card :=
  Finset.card_le_card fun x hx => h x (Finset.mem_filter.mp hx).2

lemma cnt_le_one {p : α → Prop} (h : ∀ x y, p x → p y → x = y) : cnt p ≤ 1 :=
  Finset.card_le_one.mpr fun x hx y hy =>
    h x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

lemma cnt_eq_or_le₂ (p : α → Prop) (x y : α) :
    cnt (fun a => p a ∧ (a = x ∨ a = y)) ≤ 2 :=
  (cnt_le_of_subset {x, y} fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact ha.2).trans Finset.card_le_two

lemma cnt_eq_or_le₃ (p : α → Prop) (x y z : α) :
    cnt (fun a => p a ∧ (a = x ∨ a = y ∨ a = z)) ≤ 3 :=
  (cnt_le_of_subset {x, y, z} fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact ha.2).trans Finset.card_le_three

lemma cnt_eq_or_le₄ (p : α → Prop) (x y z w : α) :
    cnt (fun a => p a ∧ (a = x ∨ a = y ∨ a = z ∨ a = w)) ≤ 4 :=
  (cnt_le_of_subset {x, y, z, w} fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact ha.2).trans Finset.card_le_four

lemma cnt_eq_le₁ (p : α → Prop) (x : α) : cnt (fun a => p a ∧ a = x) ≤ 1 :=
  cnt_le_one fun a b ha hb => by rw [ha.2, hb.2]

end Counting

/-! ### Oriented bad edges and the configurations of step 1 -/

variable (Γ : Inst)

/-- An oriented bad edge: `u ~ v` with fewer than `(39/40) d⁴` walks with five edges from `u`
to `v`. -/
def BadO (p : Γ.V × Γ.V) : Prop :=
  Γ.G.Adj p.1 p.2 ∧ 40 * Γ.walk5 p.1 p.2 < 39 * Γ.d ^ 4

/-- The number of oriented bad edges. -/
noncomputable def NO : ℕ := cnt (BadO Γ)

/-- Every bad edge has a bad orientation. -/
lemma b0_le_NO : Γ.b0 ≤ NO Γ := by
  have hsub : Γ.badEdges ⊆
      ((univ.filter (BadO Γ)).image fun p : Γ.V × Γ.V => s(p.1, p.2) : Finset (Sym2 Γ.V)) := by
    rintro e ⟨u, v, rfl, hadj, hw⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hw⟩, rfl⟩
  calc Γ.b0 ≤ ((univ.filter (BadO Γ)).image fun p : Γ.V × Γ.V => s(p.1, p.2)).card := by
        rw [Inst.b0, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ (univ.filter (BadO Γ)).card := Finset.card_image_le
    _ = NO Γ := (cnt_eq_card _).symm

lemma cnt_adj (u : Γ.V) : cnt (fun w => Γ.G.Adj u w) = Γ.d := by
  rw [← Γ.hreg.degree_eq u, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, cnt_eq_card]

/-- The configuration of `proof.md`, line 436: six distinct vertices with
`uw, vz, ws, st ∈ E(G)` and `tz ∉ E(G)`.  (`u ≠ v` is not recorded; it holds when `u ~ v`.) -/
structure Geo (u v w z s t : Γ.V) : Prop where
  uw : Γ.G.Adj u w
  vz : Γ.G.Adj v z
  ws : Γ.G.Adj w s
  st : Γ.G.Adj s t
  ntz : ¬ Γ.G.Adj t z
  wv : w ≠ v
  zu : z ≠ u
  zw : z ≠ w
  su : s ≠ u
  sv : s ≠ v
  sz : s ≠ z
  tu : t ≠ u
  tv : t ≠ v
  tw : t ≠ w
  tz : t ≠ z

/-- The walks `u, w, s, t, z, v` are among the walks counted by `walk5`. -/
lemma card_walk_le (u v : Γ.V) :
    cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      Γ.G.Adj u q.1 ∧ Γ.G.Adj v q.2.1 ∧ Γ.G.Adj q.1 q.2.2.1 ∧ Γ.G.Adj q.2.2.1 q.2.2.2 ∧
        Γ.G.Adj q.2.2.2 q.2.1) ≤ Γ.walk5 u v := by
  rw [Inst.walk5, cnt, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn
    (fun q : Γ.V × Γ.V × Γ.V × Γ.V => (q.1, q.2.2.1, q.2.2.2, q.2.1)) ?_ ?_ (Set.toFinite _)
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    exact ⟨h1, h3, h4, h5, h2.symm⟩
  · rintro ⟨w, z, s, t⟩ - ⟨w', z', s', t'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp [h1, h2, h3, h4]

/-- Step 1 (`proof.md`, lines 436–440): for an oriented bad edge `(u, v)` and `d ≥ 800` there
are at least `d⁴ / 80` configurations.  (Without distinctness there are `d⁴ - walk5 u v`; the ten
possible coincidences remove at most `10 d³`.) -/
theorem geo_count {u v : Γ.V} (h : BadO Γ (u, v)) (hd : 800 ≤ Γ.d) :
    Γ.d ^ 4 ≤ 80 * cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      Geo Γ u v q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  set d := Γ.d with hd_def
  have hadj : ∀ x : Γ.V, cnt (fun w => Γ.G.Adj x w) = d := cnt_adj Γ
  -- all choices
  have hA : d * d * d * d ≤ cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      Γ.G.Adj u q.1 ∧ Γ.G.Adj v q.2.1 ∧ Γ.G.Adj q.1 q.2.2.1 ∧ Γ.G.Adj q.2.2.1 q.2.2.2) :=
    cnt_quad_ge (fun w => Γ.G.Adj u w) (fun _ z => Γ.G.Adj v z) (fun w _ s => Γ.G.Adj w s)
      (fun _ _ s t => Γ.G.Adj s t) (hadj u).ge (fun _ _ => (hadj v).ge)
      (fun w _ _ _ => (hadj w).ge) (fun _ _ s _ _ _ => (hadj s).ge)
  -- the coincidences
  have hC1 : cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      (Γ.G.Adj u q.1 ∧ Γ.G.Adj v q.2.1 ∧ Γ.G.Adj q.1 q.2.2.1 ∧ Γ.G.Adj q.2.2.1 q.2.2.2) ∧
        q.1 = v) ≤ 1 * d * d * d :=
    cnt_quad_le' _ (fun w => Γ.G.Adj u w ∧ w = v) (fun _ z => Γ.G.Adj v z)
      (fun w _ s => Γ.G.Adj w s) (fun _ _ s t => Γ.G.Adj s t)
      (fun q hq => ⟨⟨hq.1.1, hq.2⟩, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2⟩)
      (cnt_eq_le₁ _ _) (fun _ _ => (hadj v).le)
      (fun w _ _ _ => (hadj w).le) (fun _ _ s _ _ _ => (hadj s).le)
  have hC2 : cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      (Γ.G.Adj u q.1 ∧ Γ.G.Adj v q.2.1 ∧ Γ.G.Adj q.1 q.2.2.1 ∧ Γ.G.Adj q.2.2.1 q.2.2.2) ∧
        (q.2.1 = u ∨ q.2.1 = q.1)) ≤ d * 2 * d * d :=
    cnt_quad_le' _ (fun w => Γ.G.Adj u w) (fun w z => Γ.G.Adj v z ∧ (z = u ∨ z = w))
      (fun w _ s => Γ.G.Adj w s) (fun _ _ s t => Γ.G.Adj s t)
      (fun q hq => ⟨hq.1.1, ⟨hq.1.2.1, hq.2⟩, hq.1.2.2.1, hq.1.2.2.2⟩)
      (hadj u).le (fun _ _ => cnt_eq_or_le₂ _ _ _)
      (fun w _ _ _ => (hadj w).le) (fun _ _ s _ _ _ => (hadj s).le)
  have hC3 : cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      (Γ.G.Adj u q.1 ∧ Γ.G.Adj v q.2.1 ∧ Γ.G.Adj q.1 q.2.2.1 ∧ Γ.G.Adj q.2.2.1 q.2.2.2) ∧
        (q.2.2.1 = u ∨ q.2.2.1 = v ∨ q.2.2.1 = q.2.1)) ≤ d * d * 3 * d :=
    cnt_quad_le' _ (fun w => Γ.G.Adj u w) (fun _ z => Γ.G.Adj v z)
      (fun w z s => Γ.G.Adj w s ∧ (s = u ∨ s = v ∨ s = z)) (fun _ _ s t => Γ.G.Adj s t)
      (fun q hq => ⟨hq.1.1, hq.1.2.1, ⟨hq.1.2.2.1, hq.2⟩, hq.1.2.2.2⟩)
      (hadj u).le (fun _ _ => (hadj v).le)
      (fun _ _ _ _ => cnt_eq_or_le₃ _ _ _ _) (fun _ _ s _ _ _ => (hadj s).le)
  have hC4 : cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      (Γ.G.Adj u q.1 ∧ Γ.G.Adj v q.2.1 ∧ Γ.G.Adj q.1 q.2.2.1 ∧ Γ.G.Adj q.2.2.1 q.2.2.2) ∧
        (q.2.2.2 = u ∨ q.2.2.2 = v ∨ q.2.2.2 = q.1 ∨ q.2.2.2 = q.2.1)) ≤ d * d * d * 4 :=
    cnt_quad_le' _ (fun w => Γ.G.Adj u w) (fun _ z => Γ.G.Adj v z)
      (fun w _ s => Γ.G.Adj w s) (fun w z s t => Γ.G.Adj s t ∧ (t = u ∨ t = v ∨ t = w ∨ t = z))
      (fun q hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2, hq.2⟩)
      (hadj u).le (fun _ _ => (hadj v).le)
      (fun w _ _ _ => (hadj w).le) (fun _ _ _ _ _ _ => cnt_eq_or_le₄ _ _ _ _ _)
  have hB := card_walk_le Γ u v
  -- every choice is a configuration, a walk, or has a coincidence
  have hcover : cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
      Γ.G.Adj u q.1 ∧ Γ.G.Adj v q.2.1 ∧ Γ.G.Adj q.1 q.2.2.1 ∧ Γ.G.Adj q.2.2.1 q.2.2.2)
      ≤ cnt (fun q : Γ.V × Γ.V × Γ.V × Γ.V =>
          Geo Γ u v q.1 q.2.1 q.2.2.1 q.2.2.2) + (Γ.walk5 u v
          + (1 * d * d * d + (d * 2 * d * d + (d * d * 3 * d + d * d * d * 4)))) := by
    refine (cnt_mono ?_).trans
      ((cnt_or_le _ _).trans (Nat.add_le_add_left
        ((cnt_or_le _ _).trans (Nat.add_le_add hB
          ((cnt_or_le _ _).trans (Nat.add_le_add hC1
            ((cnt_or_le _ _).trans (Nat.add_le_add hC2
              ((cnt_or_le _ _).trans (Nat.add_le_add hC3 hC4)))))))) _))
    rintro ⟨w, z, s, t⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    by_cases h5 : Γ.G.Adj t z
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)
    by_cases c1 : w = v
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3, h4⟩, c1⟩))
    by_cases c2 : z = u ∨ z = w
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3, h4⟩, c2⟩)))
    by_cases c3 : s = u ∨ s = v ∨ s = z
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3, h4⟩, c3⟩))))
    by_cases c4 : t = u ∨ t = v ∨ t = w ∨ t = z
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h1, h2, h3, h4⟩, c4⟩))))
    push Not at c2 c3 c4
    exact Or.inl ⟨h1, h2, h3, h4, h5, c1, c2.1, c2.2, c3.1, c3.2.1, c3.2.2, c4.1, c4.2.1,
      c4.2.2.1, c4.2.2.2⟩
  have hw : 40 * Γ.walk5 u v < 39 * d ^ 4 := h.2
  have h3 : 800 * (d * d * d) ≤ d * (d * d * d) := Nat.mul_le_mul_right _ hd
  have e4 : d ^ 4 = d * (d * d * d) := by ring
  have e4' : d * d * d * d = d * (d * d * d) := by ring
  have e1 : 1 * d * d * d = d * d * d := by ring
  have e2 : d * 2 * d * d = 2 * (d * d * d) := by ring
  have e3 : d * d * 3 * d = 3 * (d * d * d) := by ring
  have e5 : d * d * d * 4 = 4 * (d * d * d) := by ring
  rw [e4] at hw ⊢
  rw [e4'] at hA
  rw [e1, e2, e3, e5] at hcover
  generalize d * (d * d * d) = X at *
  generalize d * d * d = Y at *
  omega

end UpperMatching.BadEdges
