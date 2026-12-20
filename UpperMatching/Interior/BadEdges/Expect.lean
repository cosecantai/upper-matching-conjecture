import UpperMatching.Interior.BadEdges.Count

/-!
# Lemma 3.9: expectations, the weights `W_{uv}`, and matched pairs

Linearity and monotonicity of `Inst.expect`, elementary bounds for `Inst.Wedge` and `Inst.W`,
and basic facts about the edges of a matching.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching.BadEdges

variable (Γ : Inst)

/-! ### Expectations -/

lemma Zpos {y : ℝ} (hy : 0 ≤ y) : 0 < ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card := by
  have := Γ.FG_eval_pos hy
  rwa [Γ.FG_eval] at this

lemma expect_congr {y : ℝ} {f g : Finset (Sym2 Γ.V) → ℝ}
    (h : ∀ M ∈ matchFam Γ.G Finset.univ, f M = g M) : Γ.expect y f = Γ.expect y g := by
  unfold Inst.expect
  congr 1
  exact Finset.sum_congr rfl fun M hM => by rw [h M hM]

lemma expect_mono {y : ℝ} (hy : 0 ≤ y) {f g : Finset (Sym2 Γ.V) → ℝ}
    (h : ∀ M ∈ matchFam Γ.G Finset.univ, f M ≤ g M) : Γ.expect y f ≤ Γ.expect y g := by
  unfold Inst.expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun M hM =>
    mul_le_mul_of_nonneg_left (h M hM) (pow_nonneg hy _)) (Zpos Γ hy).le

lemma expect_add (y : ℝ) (f g : Finset (Sym2 Γ.V) → ℝ) :
    Γ.expect y (fun M => f M + g M) = Γ.expect y f + Γ.expect y g := by
  unfold Inst.expect
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun M _ => by ring

lemma expect_sub (y : ℝ) (f g : Finset (Sym2 Γ.V) → ℝ) :
    Γ.expect y (fun M => f M - g M) = Γ.expect y f - Γ.expect y g := by
  unfold Inst.expect
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun M _ => by ring

lemma expect_const_mul (y c : ℝ) (f : Finset (Sym2 Γ.V) → ℝ) :
    Γ.expect y (fun M => c * f M) = c * Γ.expect y f := by
  unfold Inst.expect
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun M _ => by ring

lemma expect_sum {ι : Type*} (y : ℝ) (s : Finset ι) (f : ι → Finset (Sym2 Γ.V) → ℝ) :
    Γ.expect y (fun M => ∑ i ∈ s, f i M) = ∑ i ∈ s, Γ.expect y (f i) := by
  unfold Inst.expect
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_const {y : ℝ} (hy : 0 ≤ y) (c : ℝ) : Γ.expect y (fun _ => c) = c := by
  unfold Inst.expect
  rw [← Finset.sum_mul, mul_comm, mul_div_assoc, div_self (Zpos Γ hy).ne', mul_one]

lemma expect_nonneg {y : ℝ} (hy : 0 ≤ y) {f : Finset (Sym2 Γ.V) → ℝ}
    (h : ∀ M ∈ matchFam Γ.G Finset.univ, 0 ≤ f M) : 0 ≤ Γ.expect y f := by
  unfold Inst.expect
  exact div_nonneg (Finset.sum_nonneg fun M hM => mul_nonneg (pow_nonneg hy _) (h M hM))
    (Zpos Γ hy).le

/-- Markov-type exchange: the expectation of a count is the sum of the probabilities. -/
lemma expect_cnt {α : Type*} [Fintype α] (y : ℝ) (p : Finset (Sym2 Γ.V) → α → Prop) :
    Γ.expect y (fun M => (cnt (p M) : ℝ))
      = ∑ x : α, Γ.expect y (fun M => if p M x then 1 else 0) := by
  rw [← expect_sum]
  exact expect_congr Γ fun M _ => cnt_cast _

/-! ### The weights -/

lemma Wedge_nonneg (M : Finset (Sym2 Γ.V)) (u v : Γ.V) : 0 ≤ Γ.Wedge M u v := by
  unfold Inst.Wedge
  positivity

lemma two_W (M : Finset (Sym2 Γ.V)) :
    2 * Γ.W M = ∑ p : Γ.V × Γ.V, if s(p.1, p.2) ∈ M then Γ.Wedge M p.1 p.2 else 0 := by
  unfold Inst.W
  rw [Fintype.sum_prod_type]
  ring

lemma W_nonneg (M : Finset (Sym2 Γ.V)) : 0 ≤ Γ.W M := by
  have h : 0 ≤ 2 * Γ.W M := by
    rw [two_W]
    exact Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact Wedge_nonneg Γ M _ _
      · exact le_rfl
  linarith

/-- At most `2 W / θ` ordered matched pairs have weight at least `θ`. -/
lemma cnt_wedge_le (M : Finset (Sym2 Γ.V)) (θ : ℝ) :
    θ * cnt (fun p : Γ.V × Γ.V => s(p.1, p.2) ∈ M ∧ θ ≤ Γ.Wedge M p.1 p.2) ≤ 2 * Γ.W M := by
  rw [two_W, cnt_cast, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h1 : s(p.1, p.2) ∈ M
  · by_cases h2 : θ ≤ Γ.Wedge M p.1 p.2
    · simp [h1, h2]
    · simp [h1, h2, Wedge_nonneg]
  · simp [h1]

lemma one_le_num {a b c : ℕ} (h : ((a : ℝ) - b) ^ 2 + c ≠ 0) : 1 ≤ ((a : ℝ) - b) ^ 2 + c := by
  have hz : (1 : ℤ) ≤ ((a : ℤ) - b) ^ 2 + c := by
    have h0 : (0 : ℤ) ≤ ((a : ℤ) - b) ^ 2 + c := by positivity
    have hne : ((a : ℤ) - b) ^ 2 + c ≠ 0 := by
      intro h'
      apply h
      have : (((((a : ℤ) - b) ^ 2 + c : ℤ)) : ℝ) = 0 := by rw [h']; simp
      push_cast at this
      exact this
    omega
  have : ((1 : ℤ) : ℝ) ≤ (((a : ℤ) - b) ^ 2 + c : ℤ) := by exact_mod_cast hz
  push_cast at this
  exact this

/-- A weight with numerator at least `1` and free degrees at most `K` is at least
`1 / (1 + K)²`. -/
lemma wedge_lower {a b c K : ℕ} (ha : a ≤ K) (hb : b ≤ K) (h : 1 ≤ ((a : ℝ) - b) ^ 2 + c) :
    1 / (1 + (K : ℝ)) ^ 2 ≤ (((a : ℝ) - b) ^ 2 + c) / ((1 + a) * (1 + b)) := by
  have ha' : (a : ℝ) ≤ K := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ K := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hden : (1 + (a : ℝ)) * (1 + b) ≤ (1 + (K : ℝ)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hpos : (0 : ℝ) < (1 + (a : ℝ)) * (1 + b) := by positivity
  calc 1 / (1 + (K : ℝ)) ^ 2 ≤ 1 / ((1 + (a : ℝ)) * (1 + b)) :=
        one_div_le_one_div_of_le hpos hden
    _ ≤ (((a : ℝ) - b) ^ 2 + c) / ((1 + a) * (1 + b)) :=
        div_le_div_of_nonneg_right h hpos.le

lemma Wedge_eq_zero {M : Finset (Sym2 Γ.V)} {s t : Γ.V} (h : Γ.Wedge M s t = 0) :
    Γ.freeDeg M s = Γ.freeDeg M t ∧ Γ.commonFree M s t = 0 := by
  unfold Inst.Wedge at h
  have hpos : (0 : ℝ) < (1 + (Γ.freeDeg M s : ℝ)) * (1 + Γ.freeDeg M t) := by positivity
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · have h1 : (0 : ℝ) ≤ ((Γ.freeDeg M s : ℝ) - Γ.freeDeg M t) ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) ≤ (Γ.commonFree M s t : ℝ) := Nat.cast_nonneg _
    have h3 : ((Γ.freeDeg M s : ℝ) - Γ.freeDeg M t) ^ 2 = 0 := by linarith
    have h4 : (Γ.commonFree M s t : ℝ) = 0 := by linarith
    have h5 : (Γ.freeDeg M s : ℝ) - Γ.freeDeg M t = 0 := by
      rwa [sq_eq_zero_iff] at h3
    exact ⟨by exact_mod_cast sub_eq_zero.mp h5, by exact_mod_cast h4⟩
  · exact absurd h hpos.ne'

/-- A nonzero weight with free degrees at most `L` is at least `1 / (1 + L)²`. -/
lemma Wedge_ge_of_ne_zero {M : Finset (Sym2 Γ.V)} {s t : Γ.V} {L : ℕ}
    (hs : Γ.freeDeg M s ≤ L) (ht : Γ.freeDeg M t ≤ L) (h : Γ.Wedge M s t ≠ 0) :
    1 / (1 + (L : ℝ)) ^ 2 ≤ Γ.Wedge M s t := by
  unfold Inst.Wedge at h ⊢
  refine wedge_lower hs ht (one_le_num fun h0 => h ?_)
  rw [h0, zero_div]

/-! ### Edges of a matching -/

variable {Γ}

lemma eq_of_shared {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ)
    {e f : Sym2 Γ.V} (he : e ∈ M) (hf : f ∈ M) {x : Γ.V} (hxe : x ∈ e) (hxf : x ∈ f) :
    e = f := by
  by_contra hne
  exact (mem_matchFam.mp hM).2 e he f hf hne x hxe hxf

lemma adj_of_mem {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ) {a b : Γ.V}
    (h : s(a, b) ∈ M) : Γ.G.Adj a b := by
  have := ((mem_matchFam.mp hM).1 _ h).1
  rwa [SimpleGraph.mem_edgeSet] at this

lemma partner_unique {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ) {a b c : Γ.V}
    (h1 : s(a, b) ∈ M) (h2 : s(a, c) ∈ M) : b = c := by
  have h := eq_of_shared hM h1 h2 (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a c)
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨_, h4⟩
  · exact h
  · exact absurd h4.symm (adj_of_mem hM h1).ne

lemma mem_cover_left {M : Finset (Sym2 Γ.V)} {a b : Γ.V} (h : s(a, b) ∈ M) : a ∈ cover M :=
  mem_cover.mpr ⟨_, h, Sym2.mem_mk_left a b⟩

lemma mem_cover_right {M : Finset (Sym2 Γ.V)} {a b : Γ.V} (h : s(a, b) ∈ M) : b ∈ cover M :=
  mem_cover.mpr ⟨_, h, Sym2.mem_mk_right a b⟩

/-- A subfamily of a matching is a matching. -/
lemma subset_mem_matchFam {M L : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ)
    (h : L ⊆ M) : L ∈ matchFam Γ.G Finset.univ := by
  rw [mem_matchFam] at hM ⊢
  exact ⟨fun e he => hM.1 e (h he), fun e he f hf hne => hM.2 e (h he) f (h hf) hne⟩

lemma freeDeg_eq_cnt (M : Finset (Sym2 Γ.V)) (x : Γ.V) :
    Γ.freeDeg M x = cnt (fun a => Γ.G.Adj x a ∧ a ∉ cover M) := by
  unfold Inst.freeDeg
  rw [cnt_eq_card]

lemma commonFree_eq_cnt (M : Finset (Sym2 Γ.V)) (x x' : Γ.V) :
    Γ.commonFree M x x' = cnt (fun a => Γ.G.Adj x a ∧ Γ.G.Adj x' a ∧ a ∉ cover M) := by
  unfold Inst.commonFree
  rw [cnt_eq_card]

lemma cnt_and_le {α : Type*} [Fintype α] {p : α → Prop} {Q : Prop} {K : ℕ}
    (h : Q → cnt p ≤ K) : cnt (fun a => p a ∧ Q) ≤ K := by
  by_cases hQ : Q
  · exact (cnt_mono fun a ha => ha.1).trans (h hQ)
  · refine le_trans (le_of_eq ?_) (Nat.zero_le K)
    rw [cnt_eq_sum]
    exact Finset.sum_eq_zero fun a _ => by simp [hQ]

lemma cnt_succ_le {α : Type*} [Fintype α] {p q : α → Prop} (w : α) (hw : ¬ p w) (hqw : q w)
    (h : ∀ x, p x → q x) : cnt p + 1 ≤ cnt q := by
  refine Nat.succ_le_of_lt (Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun x _ => h x,
    fun hts => hw ?_⟩)
  exact (Finset.mem_filter.mp (hts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqw⟩))).2

end UpperMatching.BadEdges
