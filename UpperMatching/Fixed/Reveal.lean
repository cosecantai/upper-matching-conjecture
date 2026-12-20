import UpperMatching.Fixed.Statements

/-!
# Section 6.1: the random reveal (Lemma 6.2, (D.1))

This file proves the three propositions of `UpperMatching/Fixed/Statements.lean` about the
random reveal (`proof.md` lines 612–665, article Section 6.1):

* `revealDivergenceBounds : RevealDivergenceBounds`, the two pointwise inequalities of (D.1);
* `revealIdentity : RevealIdentity`, the identity `B₀(Ω) = ∫₀¹ J(p) dp / p`;
* `revealWindow : RevealWindow`, the lower bound `m log (b / a) ≤ B₀(Ω)` when `J ≥ m` on
  `[a, b] ⊆ (0, 1]`.

## The route

* The scalar inequality `x log (x / y) - x + y ≥ (x - y)² / (2 (x + y))` (`kl_term`) comes from
  `log t ≥ 2 (t - 1) / (t + 1)` for `t ≥ 1` and `log u ≤ (u - u⁻¹) / 2` for `u ≥ 1`.
* `Q` has unit row sums on `R` and unit column sums on `σ R`; `U` has row sums at most one.
  The second inequality of (D.1) is Sedrakyan's form of the Cauchy–Schwarz inequality.
* The identity.  For a fixed set `R` of retained rows the average of `K` over `σ ∈ Ω` is
  `∑_{i ∈ R}` of the average of `log |Ω(σ, R \ i)| - log |Ω(σ, R)| + log s_i(σ, R)`
  (`sum_revealK`), where `Ω(σ, R) = condFam Ω σ R`.  For a function `c` of the retained set,
  `p (d/dp) 𝔼_p c = 𝔼_p ∑_{i ∈ R} (c R - c (R \ i))` (`bernE_sum_erase`), so `J(p) / p` is the
  derivative of the polynomial `revealPrim`, and the integral is the difference of its values at
  `1` and `0`: there `𝔼_p c` is `c univ` and `c ∅`.

The source instead gives the rows independent uniform times and conditions on the time of one
row; the derivative formula above is the same computation, without random orders.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Reveal

/-! ### The scalar inequality -/

lemma two_mul_div_le_log {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    2 * ((x - y) / (x + y)) ≤ Real.log (x / y) := by
  have hs : 0 < x + y := by linarith
  have h0 : 0 ≤ (x - y) / (x + y) := div_nonneg (by linarith) hs.le
  have h1 : (x - y) / (x + y) < 1 := by
    rw [div_lt_one hs]
    linarith
  have h := Real.sum_range_le_log_div h0 h1 1
  have e : (1 + (x - y) / (x + y)) / (1 - (x - y) / (x + y)) = x / y := by
    have e1 : 1 + (x - y) / (x + y) = 2 * x / (x + y) := by
      field_simp
      ring
    have e2 : 1 - (x - y) / (x + y) = 2 * y / (x + y) := by
      field_simp
      ring
    rw [e1, e2, div_div_div_cancel_right₀ hs.ne']
    exact mul_div_mul_left x y two_ne_zero
  rw [e] at h
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at h
  linarith

lemma log_le_half_sub_inv {u : ℝ} (hu : 1 ≤ u) : Real.log u ≤ (u - u⁻¹) / 2 := by
  have hpos : 0 < u := by linarith
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg hu)
  rwa [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos] at h

/-- `x log (x / y) - x + y ≥ (x - y)² / (2 (x + y))`, with the conventions of the reals at
zero. -/
lemma kl_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ 0 → 0 < y) :
    1 / 2 * ((x - y) ^ 2 / (x + y)) ≤ x * Real.log (x / y) - x + y := by
  rcases hx.eq_or_lt with rfl | hx'
  · rcases hy.eq_or_lt with rfl | hy'
    · simp
    · have : (0 - y) ^ 2 / (0 + y) = y := by
        field_simp
        ring
      rw [this]
      simp only [zero_mul, zero_sub]
      linarith
  · have hy' : 0 < y := hxy hx'.ne'
    have hs : 0 < x + y := by linarith
    rcases le_total y x with h | h
    · have h1 := two_mul_div_le_log hy' h
      have h2 : x * (2 * ((x - y) / (x + y))) ≤ x * Real.log (x / y) :=
        mul_le_mul_of_nonneg_left h1 hx
      have h3 : x * (2 * ((x - y) / (x + y))) - x + y = (x - y) ^ 2 / (x + y) := by
        field_simp
        ring
      have h4 : 0 ≤ (x - y) ^ 2 / (x + y) := by positivity
      linarith
    · have hu : 1 ≤ y / x := by
        rw [le_div_iff₀ hx']
        linarith
      have h1 := log_le_half_sub_inv hu
      have h2 : Real.log (x / y) = -Real.log (y / x) := by
        rw [← Real.log_inv, inv_div]
      have h3 : x * (-((y / x - (y / x)⁻¹) / 2)) ≤ x * Real.log (x / y) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left (by linarith) hx
      have h4 : x * (-((y / x - (y / x)⁻¹) / 2)) - x + y = (x - y) ^ 2 / (2 * y) := by
        field_simp
        ring
      have h5 : (x - y) ^ 2 / (x + y) ≤ (x - y) ^ 2 / y :=
        div_le_div_of_nonneg_left (sq_nonneg _) hy' (by linarith)
      have h6 : (x - y) ^ 2 / (2 * y) = 1 / 2 * ((x - y) ^ 2 / y) := by
        field_simp
      linarith

/-! ### The conditional families -/

section Basic

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma mem_condFam {Ω : Finset (Equiv.Perm W)} {σ σ' : Equiv.Perm W} {R : Finset W} :
    σ' ∈ condFam Ω σ R ↔ σ' ∈ Ω ∧ ∀ i, i ∉ R → σ' i = σ i := by
  simp [condFam]

lemma self_mem_condFam {Ω : Finset (Equiv.Perm W)} {σ : Equiv.Perm W} (hσ : σ ∈ Ω)
    (R : Finset W) : σ ∈ condFam Ω σ R :=
  mem_condFam.2 ⟨hσ, fun _ _ => rfl⟩

lemma condFam_card_pos {Ω : Finset (Equiv.Perm W)} {σ : Equiv.Perm W} (hσ : σ ∈ Ω)
    (R : Finset W) : 0 < (condFam Ω σ R).card :=
  Finset.card_pos.2 ⟨σ, self_mem_condFam hσ R⟩

lemma condFam_eq_of_mem {Ω : Finset (Equiv.Perm W)} {σ σ' : Equiv.Perm W} {R : Finset W}
    (h : σ' ∈ condFam Ω σ R) : condFam Ω σ' R = condFam Ω σ R := by
  have h' := (mem_condFam.1 h).2
  ext τ
  simp only [mem_condFam]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => (h2 i hi).trans (h' i hi)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => (h2 i hi).trans (h' i hi).symm⟩

lemma mem_condFam_symm {Ω : Finset (Equiv.Perm W)} {σ σ' : Equiv.Perm W} {R : Finset W}
    (hσ : σ ∈ Ω) (h : σ' ∈ condFam Ω σ R) : σ ∈ condFam Ω σ' R := by
  rw [condFam_eq_of_mem h]
  exact self_mem_condFam hσ R

lemma condFam_univ (Ω : Finset (Equiv.Perm W)) (σ : Equiv.Perm W) :
    condFam Ω σ Finset.univ = Ω := by
  ext τ
  simp [mem_condFam]

lemma condFam_empty {Ω : Finset (Equiv.Perm W)} {σ : Equiv.Perm W} (hσ : σ ∈ Ω) :
    condFam Ω σ ∅ = {σ} := by
  ext τ
  rw [mem_condFam, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact Equiv.ext fun i => h i (Finset.notMem_empty i)
  · rintro rfl
    exact ⟨hσ, fun _ _ => rfl⟩

/-- Two permutations that agree outside `R` send `R` to the same set. -/
lemma apply_mem_image_of_agree {σ σ' : Equiv.Perm W} {R : Finset W}
    (h : ∀ i, i ∉ R → σ' i = σ i) {i : W} (hi : i ∈ R) : σ' i ∈ R.image σ := by
  by_contra hc
  have hk : σ.symm (σ' i) ∉ R := fun hk => hc (Finset.mem_image.2 ⟨_, hk, by simp⟩)
  have h1 := h _ hk
  rw [Equiv.apply_symm_apply] at h1
  have h2 : σ.symm (σ' i) = i := σ'.injective h1
  rw [h2] at hk
  exact hk hi

lemma image_eq_of_agree {σ σ' : Equiv.Perm W} {R : Finset W}
    (h : ∀ i, i ∉ R → σ' i = σ i) : R.image σ' = R.image σ := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact apply_mem_image_of_agree h hi
  · rw [Finset.card_image_of_injective _ σ.injective,
      Finset.card_image_of_injective _ σ'.injective]

lemma symm_apply_mem_of_agree {σ σ' : Equiv.Perm W} {R : Finset W}
    (h : ∀ i, i ∉ R → σ' i = σ i) {j : W} (hj : j ∈ R.image σ) : σ'.symm j ∈ R := by
  rw [← image_eq_of_agree h] at hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
  simpa using hi

/-! ### The matrices `Q` and `U` -/

lemma revealQ_nonneg (Ω : Finset (Equiv.Perm W)) (σ : Equiv.Perm W) (R : Finset W) (i j : W) :
    0 ≤ revealQ Ω σ R i j := by
  unfold revealQ
  positivity

lemma exists_of_revealQ_ne_zero {Ω : Finset (Equiv.Perm W)} {σ : Equiv.Perm W} {R : Finset W}
    {i j : W} (h : revealQ Ω σ R i j ≠ 0) : ∃ σ' ∈ condFam Ω σ R, σ' i = j := by
  unfold revealQ at h
  have h1 : ((condFam Ω σ R).filter fun σ' => σ' i = j).card ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  obtain ⟨σ', hσ'⟩ := Finset.card_ne_zero.1 h1
  rw [Finset.mem_filter] at hσ'
  exact ⟨σ', hσ'.1, hσ'.2⟩

/-- `Q` has unit row sums on the retained rows. -/
lemma sum_revealQ_row {Ω : Finset (Equiv.Perm W)} {σ : Equiv.Perm W} (hσ : σ ∈ Ω)
    {R : Finset W} {i : W} (hi : i ∈ R) : ∑ j ∈ R.image σ, revealQ Ω σ R i j = 1 := by
  unfold revealQ
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := fun σ' : Equiv.Perm W => σ' i)]
  · exact div_self (Nat.cast_ne_zero.2 (condFam_card_pos hσ R).ne')
  · intro σ' hσ'
    exact apply_mem_image_of_agree (mem_condFam.1 hσ').2 hi

/-- `Q` has unit column sums on the available columns. -/
lemma sum_revealQ_col {Ω : Finset (Equiv.Perm W)} {σ : Equiv.Perm W} (hσ : σ ∈ Ω)
    {R : Finset W} {j : W} (hj : j ∈ R.image σ) : ∑ i ∈ R, revealQ Ω σ R i j = 1 := by
  unfold revealQ
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h1 : ∑ i ∈ R, ((condFam Ω σ R).filter fun σ' => σ' i = j).card
      = ∑ i ∈ R, ((condFam Ω σ R).filter fun σ' : Equiv.Perm W => σ'.symm j = i).card := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.filter_congr fun σ' _ => ?_
    rw [Equiv.symm_apply_eq, eq_comm]
  rw [h1, ← Finset.card_eq_sum_card_fiberwise (f := fun σ' : Equiv.Perm W => σ'.symm j)]
  · exact div_self (Nat.cast_ne_zero.2 (condFam_card_pos hσ R).ne')
  · intro σ' hσ'
    exact symm_apply_mem_of_agree (mem_condFam.1 hσ').2 hj

variable (H : SimpleGraph W) [DecidableRel H.Adj]

lemma revealU_nonneg (σ : Equiv.Perm W) (R : Finset W) (i j : W) :
    0 ≤ revealU H σ R i j := by
  unfold revealU
  split_ifs
  · positivity
  · exact le_rfl

lemma revealS_eq_card_image (σ : Equiv.Perm W) (R : Finset W) (i : W) :
    revealS H σ R i = ((R.image σ).filter fun j => H.Adj i j).card := by
  unfold revealS
  rw [Finset.filter_image, Finset.card_image_of_injective _ σ.injective]

lemma sum_revealU_row (σ : Equiv.Perm W) (R : Finset W) (i : W) :
    ∑ j ∈ R.image σ, revealU H σ R i j
      = (revealS H σ R i : ℝ) * ((revealS H σ R i : ℝ))⁻¹ := by
  unfold revealU
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← revealS_eq_card_image]

lemma sum_revealU_row_le_one (σ : Equiv.Perm W) (R : Finset W) (i : W) :
    ∑ j ∈ R.image σ, revealU H σ R i j ≤ 1 := by
  rw [sum_revealU_row]
  exact mul_inv_le_one

lemma revealS_pos_of_adj {σ : Equiv.Perm W} {R : Finset W} {i j : W} (hj : j ∈ R.image σ)
    (hadj : H.Adj i j) : 0 < revealS H σ R i := by
  rw [revealS_eq_card_image, Finset.card_pos]
  exact ⟨j, Finset.mem_filter.2 ⟨hj, hadj⟩⟩

lemma revealU_pos_of_revealQ_ne_zero {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H)
    {σ : Equiv.Perm W} {R : Finset W} {i j : W} (hi : i ∈ R)
    (h : revealQ Ω σ R i j ≠ 0) : 0 < revealU H σ R i j := by
  obtain ⟨σ', hσ', rfl⟩ := exists_of_revealQ_ne_zero h
  have hadj : H.Adj i (σ' i) := mem_suppPerms.1 (hΩ (mem_condFam.1 hσ').1) i
  have hj : σ' i ∈ R.image σ := apply_mem_image_of_agree (mem_condFam.1 hσ').2 hi
  unfold revealU
  simp only [hadj, ↓reduceIte]
  have := revealS_pos_of_adj H hj hadj
  positivity

/-! ### The divergence bounds -/

lemma half_sum_le_revealK {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H)
    {σ : Equiv.Perm W} (hσ : σ ∈ Ω) (R : Finset W) :
    (1 / 2 : ℝ) * ∑ i ∈ R, ∑ j ∈ R.image σ,
        (revealQ Ω σ R i j - revealU H σ R i j) ^ 2
          / (revealQ Ω σ R i j + revealU H σ R i j)
      ≤ revealK H Ω σ R := by
  have h1 : ∀ i ∈ R, ∀ j ∈ R.image σ,
      1 / 2 * ((revealQ Ω σ R i j - revealU H σ R i j) ^ 2
          / (revealQ Ω σ R i j + revealU H σ R i j))
        ≤ revealQ Ω σ R i j * Real.log (revealQ Ω σ R i j / revealU H σ R i j)
          - revealQ Ω σ R i j + revealU H σ R i j := fun i hi j _ =>
    kl_term (revealQ_nonneg Ω σ R i j) (revealU_nonneg H σ R i j)
      (revealU_pos_of_revealQ_ne_zero H hΩ hi)
  have h2 : ∀ i ∈ R,
      1 / 2 * ∑ j ∈ R.image σ, (revealQ Ω σ R i j - revealU H σ R i j) ^ 2
          / (revealQ Ω σ R i j + revealU H σ R i j)
        ≤ ∑ j ∈ R.image σ,
          revealQ Ω σ R i j * Real.log (revealQ Ω σ R i j / revealU H σ R i j) := by
    intro i hi
    have h3 := Finset.sum_le_sum (h1 i hi)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_revealQ_row hσ hi] at h3
    have h4 := sum_revealU_row_le_one H σ R i
    linarith
  unfold revealK
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h2

lemma col_le_sum {Ω : Finset (Equiv.Perm W)} {σ : Equiv.Perm W} (hσ : σ ∈ Ω)
    (R : Finset W) {j : W} (hj : j ∈ R.image σ) :
    (1 - revealT H σ R j) ^ 2 / (1 + revealT H σ R j)
      ≤ ∑ i ∈ R, (revealQ Ω σ R i j - revealU H σ R i j) ^ 2
          / (revealQ Ω σ R i j + revealU H σ R i j) := by
  have hT : 0 ≤ revealT H σ R j := Finset.sum_nonneg fun i _ => revealU_nonneg H σ R i j
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul R
    (r := fun i => revealQ Ω σ R i j - revealU H σ R i j)
    (f := fun i => (revealQ Ω σ R i j - revealU H σ R i j) ^ 2
          / (revealQ Ω σ R i j + revealU H σ R i j))
    (g := fun i => revealQ Ω σ R i j + revealU H σ R i j)
    (fun i _ => div_nonneg (sq_nonneg _)
      (add_nonneg (revealQ_nonneg Ω σ R i j) (revealU_nonneg H σ R i j)))
    (fun i _ => add_nonneg (revealQ_nonneg Ω σ R i j) (revealU_nonneg H σ R i j))
    (fun i _ => by
      have hq := revealQ_nonneg Ω σ R i j
      have hu := revealU_nonneg H σ R i j
      rcases (add_nonneg hq hu).eq_or_lt with h0 | h0
      · have hq0 : revealQ Ω σ R i j = 0 := by linarith
        have hu0 : revealU H σ R i j = 0 := by linarith
        simp [hq0, hu0]
      · rw [div_mul_cancel₀ _ h0.ne'])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_revealQ_col hσ hj] at h
  rw [div_le_iff₀ (by linarith)]
  exact h

end Basic

/-! ### Independent retention: the derivative in `p` -/

section Bernoulli

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma bernE_eq_sum (p : ℝ) (F : Finset W → ℝ) :
    bernE p F
      = ∑ R : Finset W, p ^ R.card * (1 - p) ^ (Fintype.card W - R.card) * F R := by
  unfold bernE
  rw [Finset.powerset_univ]

lemma bernE_sum {ι : Type*} (s : Finset ι) (p : ℝ) (F : ι → Finset W → ℝ) :
    bernE p (fun R => ∑ x ∈ s, F x R) = ∑ x ∈ s, bernE p (F x) := by
  simp only [bernE_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma bernE_sub (p : ℝ) (F F' : Finset W → ℝ) :
    bernE p (fun R => F R - F' R) = bernE p F - bernE p F' := by
  simp only [bernE_eq_sum, mul_sub, Finset.sum_sub_distrib]

lemma bernE_one (F : Finset W → ℝ) : bernE 1 F = F Finset.univ := by
  rw [bernE_eq_sum, Finset.sum_eq_single Finset.univ]
  · simp
  · intro R _ hR
    have h : R.card < Fintype.card W := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hR)
    have h' : Fintype.card W - R.card ≠ 0 := by omega
    simp [h']
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma bernE_zero (F : Finset W → ℝ) : bernE 0 F = F ∅ := by
  rw [bernE_eq_sum, Finset.sum_eq_single ∅]
  · simp
  · intro R _ hR
    have h' : R.card ≠ 0 := by
      rw [Finset.card_ne_zero]
      exact Finset.nonempty_iff_ne_empty.2 hR
    simp [h']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The derivative in `p` of `bernE p F`. -/
noncomputable def bernD (p : ℝ) (F : Finset W → ℝ) : ℝ :=
  ∑ R : Finset W,
    ((R.card : ℝ) * p ^ (R.card - 1) * (1 - p) ^ (Fintype.card W - R.card)
      - p ^ R.card * ((Fintype.card W - R.card : ℕ) : ℝ)
          * (1 - p) ^ (Fintype.card W - R.card - 1)) * F R

lemma hasDerivAt_bernE (F : Finset W → ℝ) (p : ℝ) :
    HasDerivAt (fun q => bernE q F) (bernD p F) p := by
  have h0 : (fun q => bernE q F) = fun q =>
      ∑ R : Finset W, q ^ R.card * (1 - q) ^ (Fintype.card W - R.card) * F R :=
    funext fun q => bernE_eq_sum q F
  rw [h0]
  unfold bernD
  refine HasDerivAt.fun_sum fun R _ => ?_
  have h1 := hasDerivAt_pow R.card p
  have h2 := ((hasDerivAt_id p).const_sub 1).fun_pow (Fintype.card W - R.card)
  have h3 := (h1.mul h2).mul_const (F R)
  convert h3 using 1
  · funext q
    simp only [Pi.mul_apply, id]
  · simp only [id]
    ring

lemma continuous_bernD (F : Finset W → ℝ) : Continuous fun p => bernD p F := by
  unfold bernD
  fun_prop

/-- Reindexing pairs `(R, i ∈ R)` by `(R \ i, i)`. -/
lemma sum_sum_mem_eq (g : Finset W → W → ℝ) :
    ∑ R : Finset W, ∑ i ∈ R, g R i = ∑ R : Finset W, ∑ i ∈ Rᶜ, g (insert i R) i := by
  have h1 : ∑ R : Finset W, ∑ i ∈ R, g R i
      = ∑ i : W, ∑ R ∈ Finset.univ.filter (fun R : Finset W => i ∈ R), g R i :=
    Finset.sum_comm' (by simp)
  have h2 : ∑ R : Finset W, ∑ i ∈ Rᶜ, g (insert i R) i
      = ∑ i : W, ∑ R ∈ Finset.univ.filter (fun R : Finset W => i ∉ R), g (insert i R) i :=
    Finset.sum_comm' (by simp)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_nbij' (fun R => R.erase i) (fun R => insert i R) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    simp
  · intro R hR
    simp
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    simp [Finset.insert_erase hR]
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    simp [Finset.erase_insert hR]
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    simp [Finset.insert_erase hR]

/-- `p (d/dp) 𝔼_p F = 𝔼_p ∑_{i ∈ R} (F R - F (R \ i))`. -/
lemma mul_bernD (p : ℝ) (F : Finset W → ℝ) :
    p * bernD p F = bernE p (fun R => ∑ i ∈ R, (F R - F (R.erase i))) := by
  rw [bernE_eq_sum]
  have h1 : ∀ R : Finset W,
      p ^ R.card * (1 - p) ^ (Fintype.card W - R.card) * ∑ i ∈ R, (F R - F (R.erase i))
        = (R.card : ℝ) * p ^ R.card * (1 - p) ^ (Fintype.card W - R.card) * F R
          - ∑ i ∈ R, p ^ R.card * (1 - p) ^ (Fintype.card W - R.card) * F (R.erase i) := by
    intro R
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, sum_sum_mem_eq
    (fun R i => p ^ R.card * (1 - p) ^ (Fintype.card W - R.card) * F (R.erase i))]
  have h2 : ∀ R : Finset W,
      ∑ i ∈ Rᶜ, p ^ (insert i R).card * (1 - p) ^ (Fintype.card W - (insert i R).card)
          * F ((insert i R).erase i)
        = ((Fintype.card W - R.card : ℕ) : ℝ) * (p ^ (R.card + 1)
            * (1 - p) ^ (Fintype.card W - R.card - 1) * F R) := by
    intro R
    have h3 : ∀ i ∈ Rᶜ,
        p ^ (insert i R).card * (1 - p) ^ (Fintype.card W - (insert i R).card)
            * F ((insert i R).erase i)
          = p ^ (R.card + 1) * (1 - p) ^ (Fintype.card W - R.card - 1) * F R := by
      intro i hi
      rw [Finset.mem_compl] at hi
      rw [Finset.card_insert_of_notMem hi, Finset.erase_insert hi, Nat.sub_add_eq]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_compl, nsmul_eq_mul]
  simp_rw [h2]
  unfold bernD
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h4 : (R.card : ℝ) * p * p ^ (R.card - 1) = (R.card : ℝ) * p ^ R.card := by
    rcases Nat.eq_zero_or_pos R.card with h | h
    · simp [h]
    · rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
  linear_combination ((1 - p) ^ (Fintype.card W - R.card) * F R) * h4

/-- Exchangeability: the retention law is invariant under the transposition of two rows. -/
lemma bernE_swap (p : ℝ) (D : Finset W) {i i' : W} (hi : i ∈ D) (hi' : i' ∈ D) (g : ℕ → ℝ) :
    bernE p (fun R => if i ∈ R then g (R ∩ D).card else 0)
      = bernE p (fun R => if i' ∈ R then g (R ∩ D).card else 0) := by
  rw [bernE_eq_sum, bernE_eq_sum]
  have hD : D.map (Equiv.swap i i').toEmbedding = D := by
    ext x
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]
      exact ⟨fun _ => hi, fun _ => hi'⟩
    · rw [h2]
      exact ⟨fun _ => hi', fun _ => hi⟩
    · exact Iff.rfl
  refine Fintype.sum_equiv (Equiv.finsetCongr (Equiv.swap i i')) _ _ fun R => ?_
  have h1 : (Equiv.finsetCongr (Equiv.swap i i') R).card = R.card := by
    rw [Equiv.finsetCongr_apply, Finset.card_map]
  have h2 : (i' ∈ Equiv.finsetCongr (Equiv.swap i i') R) ↔ i ∈ R := by
    rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_swap,
      Equiv.swap_apply_right]
  have h3 : (Equiv.finsetCongr (Equiv.swap i i') R ∩ D).card = (R ∩ D).card := by
    rw [Equiv.finsetCongr_apply]
    conv_lhs => rw [← hD]
    rw [← Finset.map_inter, Finset.card_map]
  rw [h1, h3]
  simp only [h2]

/-- A row of a set `D` of `|D|` rows sees, at its turn, a number of retained rows of `D` whose
law gives `log (|D|!) / |D|` after integration: here in differentiated form. -/
lemma bernE_log_inter (p : ℝ) (D : Finset W) {i : W} (hi : i ∈ D) :
    (D.card : ℝ) * bernE p (fun R => if i ∈ R then Real.log ((R ∩ D).card : ℝ) else 0)
      = p * bernD p (fun R => Real.log (((R ∩ D).card.factorial : ℕ) : ℝ)) := by
  rw [mul_bernD]
  have h1 : ∀ R : Finset W,
      ∑ i' ∈ R, (Real.log (((R ∩ D).card.factorial : ℕ) : ℝ)
          - Real.log ((((R.erase i') ∩ D).card.factorial : ℕ) : ℝ))
        = ∑ i' ∈ D, if i' ∈ R then Real.log ((R ∩ D).card : ℝ) else 0 := by
    intro R
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm D R,
      ← Finset.sum_subset (Finset.inter_subset_left (s₁ := R) (s₂ := D))]
    · refine Finset.sum_congr rfl fun i' hi' => ?_
      have h2 : (R.erase i') ∩ D = (R ∩ D).erase i' := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [h2, Finset.card_erase_of_mem hi']
      have hpos : 0 < (R ∩ D).card := Finset.card_pos.2 ⟨i', hi'⟩
      obtain ⟨m, hm⟩ : ∃ m, (R ∩ D).card = m + 1 := ⟨(R ∩ D).card - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      ring
    · intro i' hi' hni
      have h2 : (R.erase i') ∩ D = R ∩ D := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨-, h⟩, h'⟩
          exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          refine ⟨⟨?_, h⟩, h'⟩
          rintro rfl
          exact hni (Finset.mem_inter.2 ⟨hi', h'⟩)
      rw [h2, sub_self]
  simp_rw [h1]
  rw [bernE_sum]
  rw [Finset.sum_congr rfl fun i' hi' =>
    bernE_swap p D hi' hi (fun m => Real.log (m : ℝ))]
  rw [Finset.sum_const, nsmul_eq_mul]

end Bernoulli

/-! ### The average of `K` over `σ` -/

section Identity

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Averaging over the conditional families: for a function `G σ` that depends on `σ` only
through its conditional family, the sum over `σ ∈ Ω` of `∑_j Q_ij G σ j` is the sum of
`G σ (σ i)`. -/
lemma sum_revealQ_mul {Ω : Finset (Equiv.Perm W)} {R : Finset W} {i : W} (hi : i ∈ R)
    (G : Equiv.Perm W → W → ℝ) (hG : ∀ σ ∈ Ω, ∀ σ' ∈ condFam Ω σ R, G σ' = G σ) :
    ∑ σ ∈ Ω, ∑ j ∈ R.image σ, revealQ Ω σ R i j * G σ j = ∑ σ ∈ Ω, G σ (σ i) := by
  have h1 : ∀ σ ∈ Ω, ∑ j ∈ R.image σ, revealQ Ω σ R i j * G σ j
      = ∑ σ' ∈ condFam Ω σ R, G σ' (σ' i) / ((condFam Ω σ' R).card : ℝ) := by
    intro σ hσ
    have h2 : ∑ σ' ∈ condFam Ω σ R, G σ' (σ' i) / ((condFam Ω σ' R).card : ℝ)
        = ∑ σ' ∈ condFam Ω σ R, G σ (σ' i) / ((condFam Ω σ R).card : ℝ) :=
      Finset.sum_congr rfl fun σ' hσ' => by rw [hG σ hσ σ' hσ', condFam_eq_of_mem hσ']
    rw [h2, ← Finset.sum_fiberwise_of_maps_to (g := fun σ' : Equiv.Perm W => σ' i)
      (t := R.image σ) (fun σ' hσ' => apply_mem_image_of_agree (mem_condFam.1 hσ').2 hi)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : ∀ σ' ∈ (condFam Ω σ R).filter (fun σ' : Equiv.Perm W => σ' i = j),
        G σ (σ' i) / ((condFam Ω σ R).card : ℝ) = G σ j / ((condFam Ω σ R).card : ℝ) := by
      intro σ' hσ'
      rw [(Finset.mem_filter.1 hσ').2]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    unfold revealQ
    ring
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comm' (s' := fun σ' => condFam Ω σ' R) (t' := Ω)]
  · refine Finset.sum_congr rfl fun σ' hσ' => ?_
    rw [Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (condFam_card_pos hσ' R).ne')]
  · intro σ σ'
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨mem_condFam_symm h h', (mem_condFam.1 h').1⟩
    · rintro ⟨h, h'⟩
      exact ⟨(mem_condFam.1 h).1, mem_condFam_symm h' h⟩

lemma condFam_filter_eq (Ω : Finset (Equiv.Perm W)) (σ : Equiv.Perm W) (R : Finset W) (i : W) :
    ((condFam Ω σ R).filter fun σ' => σ' i = σ i) = condFam Ω σ (R.erase i) := by
  ext τ
  simp only [Finset.mem_filter, mem_condFam, Finset.mem_erase, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun k hk => ?_⟩
    by_cases hki : k = i
    · rw [hki]
      exact h3
    · exact h2 k (hk hki)
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun k hk => h2 k fun _ => hk⟩, h2 i fun h => absurd rfl h⟩

variable (H : SimpleGraph W) [DecidableRel H.Adj]

lemma revealS_eq_of_mem_condFam {Ω : Finset (Equiv.Perm W)} {σ σ' : Equiv.Perm W}
    {R : Finset W} (h : σ' ∈ condFam Ω σ R) (i : W) :
    revealS H σ' R i = revealS H σ R i := by
  rw [revealS_eq_card_image, revealS_eq_card_image, image_eq_of_agree (mem_condFam.1 h).2]

/-- The sum of `K` over `σ ∈ Ω`, for a fixed set `R` of retained rows: each retained row
contributes the logarithm of its number of available columns minus its conditional entropy,
the latter written with the sizes of the conditional families. -/
lemma sum_revealK {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) (R : Finset W) :
    ∑ σ ∈ Ω, revealK H Ω σ R
      = ∑ σ ∈ Ω, ∑ i ∈ R, (Real.log (revealS H σ R i : ℝ)
          - (Real.log ((condFam Ω σ R).card : ℝ)
              - Real.log ((condFam Ω σ (R.erase i)).card : ℝ))) := by
  have key : ∀ i ∈ R,
      ∑ σ ∈ Ω, ∑ j ∈ R.image σ,
          revealQ Ω σ R i j * Real.log (revealQ Ω σ R i j / revealU H σ R i j)
        = ∑ σ ∈ Ω, (Real.log (revealS H σ R i : ℝ)
          - (Real.log ((condFam Ω σ R).card : ℝ)
              - Real.log ((condFam Ω σ (R.erase i)).card : ℝ))) := by
    intro i hi
    rw [sum_revealQ_mul hi
      (fun σ j => Real.log (revealQ Ω σ R i j / revealU H σ R i j))]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      have hadj : H.Adj i (σ i) := mem_suppPerms.1 (hΩ hσ) i
      have hs : 0 < revealS H σ R i :=
        revealS_pos_of_adj H (Finset.mem_image_of_mem σ hi) hadj
      have ha : 0 < (condFam Ω σ (R.erase i)).card := condFam_card_pos hσ _
      have hb : 0 < (condFam Ω σ R).card := condFam_card_pos hσ _
      have hQ : revealQ Ω σ R i (σ i)
          = ((condFam Ω σ (R.erase i)).card : ℝ) / ((condFam Ω σ R).card : ℝ) := by
        unfold revealQ
        rw [condFam_filter_eq]
      have hU : revealU H σ R i (σ i) = ((revealS H σ R i : ℝ))⁻¹ := by
        unfold revealU
        simp only [hadj, ↓reduceIte]
      rw [hQ, hU, div_inv_eq_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      ring
    · intro σ _ σ' hσ'
      funext j
      unfold revealQ revealU
      rw [condFam_eq_of_mem hσ', revealS_eq_of_mem_condFam H hσ']
  unfold revealK
  rw [Finset.sum_comm, Finset.sum_congr rfl key, Finset.sum_comm]

/-- The rows `h` whose image `σ h` is a neighbour of `i`. -/
def nbrRows (σ : Equiv.Perm W) (i : W) : Finset W :=
  Finset.univ.filter fun h => H.Adj i (σ h)

lemma revealS_eq_inter (σ : Equiv.Perm W) (R : Finset W) (i : W) :
    revealS H σ R i = (R ∩ nbrRows H σ i).card := by
  unfold revealS nbrRows
  congr 1
  ext h
  simp

lemma card_nbrRows (σ : Equiv.Perm W) (i : W) : (nbrRows H σ i).card = H.degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ σ.injective]
  congr 1
  ext j
  simp only [nbrRows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hh
  · intro hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

lemma self_mem_nbrRows {σ : Equiv.Perm W} (hσ : ∀ v, H.Adj v (σ v)) (i : W) :
    i ∈ nbrRows H σ i := by
  simp [nbrRows, hσ i]

/-! ### The primitive of `J(p) / p` -/

/-- A polynomial in `p` whose derivative is `J(p) / p`:
`𝔼_σ [∑_i 𝔼_p log (s_i!) / d_i - 𝔼_p log |Ω(σ, R)|]`. -/
noncomputable def revealPrim (Ω : Finset (Equiv.Perm W)) (p : ℝ) : ℝ :=
  ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω,
    (∑ i : W, ((H.degree i : ℝ))⁻¹
        * bernE p (fun R => Real.log (((R ∩ nbrRows H σ i).card.factorial : ℕ) : ℝ))
      - bernE p (fun R => Real.log ((condFam Ω σ R).card : ℝ)))

/-- The derivative of `revealPrim`; it equals `J(p) / p` for `p ≠ 0` (`revealJ_eq`). -/
noncomputable def revealPrimD (Ω : Finset (Equiv.Perm W)) (p : ℝ) : ℝ :=
  ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω,
    (∑ i : W, ((H.degree i : ℝ))⁻¹
        * bernD p (fun R => Real.log (((R ∩ nbrRows H σ i).card.factorial : ℕ) : ℝ))
      - bernD p (fun R => Real.log ((condFam Ω σ R).card : ℝ)))

lemma hasDerivAt_revealPrim (Ω : Finset (Equiv.Perm W)) (p : ℝ) :
    HasDerivAt (revealPrim H Ω) (revealPrimD H Ω p) p := by
  have h0 : revealPrim H Ω = fun p => ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω,
      (∑ i : W, ((H.degree i : ℝ))⁻¹
          * bernE p (fun R => Real.log (((R ∩ nbrRows H σ i).card.factorial : ℕ) : ℝ))
        - bernE p (fun R => Real.log ((condFam Ω σ R).card : ℝ))) := rfl
  rw [h0]
  unfold revealPrimD
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun σ _ =>
    HasDerivAt.sub (HasDerivAt.fun_sum fun i _ => (hasDerivAt_bernE _ p).const_mul _)
      (hasDerivAt_bernE _ p))

lemma continuous_revealPrimD (Ω : Finset (Equiv.Perm W)) :
    Continuous (revealPrimD H Ω) := by
  have h0 : revealPrimD H Ω = fun p => ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω,
      (∑ i : W, ((H.degree i : ℝ))⁻¹
          * bernD p (fun R => Real.log (((R ∩ nbrRows H σ i).card.factorial : ℕ) : ℝ))
        - bernD p (fun R => Real.log ((condFam Ω σ R).card : ℝ))) := rfl
  rw [h0]
  exact continuous_const.mul (continuous_finsetSum _ fun σ _ =>
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_bernD _)).sub
      (continuous_bernD _))

/-- `J(p) = p (d/dp) revealPrim`. -/
lemma revealJ_eq {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) (p : ℝ) :
    revealJ H Ω p = p * revealPrimD H Ω p := by
  unfold revealJ revealE
  have h1 : (fun R => ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, revealK H Ω σ R)
      = fun R => ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, ∑ i ∈ R, (Real.log (revealS H σ R i : ℝ)
          - (Real.log ((condFam Ω σ R).card : ℝ)
              - Real.log ((condFam Ω σ (R.erase i)).card : ℝ))) :=
    funext fun R => by rw [sum_revealK H hΩ R]
  rw [h1, bernE_const_mul, bernE_sum Ω p]
  unfold revealPrimD
  rw [mul_left_comm p, Finset.mul_sum Ω _ p]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have h2 : (fun R : Finset W => ∑ i ∈ R, (Real.log (revealS H σ R i : ℝ)
          - (Real.log ((condFam Ω σ R).card : ℝ)
              - Real.log ((condFam Ω σ (R.erase i)).card : ℝ))))
      = fun R => (∑ i : W, if i ∈ R then Real.log ((R ∩ nbrRows H σ i).card : ℝ) else 0)
          - ∑ i ∈ R, (Real.log ((condFam Ω σ R).card : ℝ)
              - Real.log ((condFam Ω σ (R.erase i)).card : ℝ)) := by
    funext R
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    simp only [revealS_eq_inter]
  rw [h2, bernE_sub, ← mul_bernD p (fun R => Real.log ((condFam Ω σ R).card : ℝ)),
    bernE_sum Finset.univ p, mul_sub, Finset.mul_sum Finset.univ _ p]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := bernE_log_inter p (nbrRows H σ i) (self_mem_nbrRows H (mem_suppPerms.1 (hΩ hσ)) i)
  rw [card_nbrRows] at h3
  have hd : (H.degree i : ℝ) ≠ 0 := by
    have : 0 < (nbrRows H σ i).card :=
      Finset.card_pos.2 ⟨i, self_mem_nbrRows H (mem_suppPerms.1 (hΩ hσ)) i⟩
    rw [card_nbrRows] at this
    exact Nat.cast_ne_zero.2 this.ne'
  rw [mul_left_comm, ← h3, inv_mul_cancel_left₀ hd]

lemma revealPrim_one {Ω : Finset (Equiv.Perm W)} (hne : Ω.Nonempty) :
    revealPrim H Ω 1 = gapB0 H Ω := by
  unfold revealPrim gapB0
  simp only [bernE_one, Finset.univ_inter, card_nbrRows, condFam_univ]
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne')]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logFactDiv, div_eq_inv_mul]

lemma revealPrim_zero {Ω : Finset (Equiv.Perm W)} : revealPrim H Ω 0 = 0 := by
  unfold revealPrim
  simp only [bernE_zero, Finset.empty_inter, Finset.card_empty, Nat.factorial_zero,
    Nat.cast_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_sub]
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ hσ
  rw [condFam_empty hσ, Finset.card_singleton, Nat.cast_one, Real.log_one, neg_zero]

/-- `B₀(Ω)` is the integral over `[0, 1]` of the continuous function `revealPrimD`. -/
lemma gapB0_eq_integral {Ω : Finset (Equiv.Perm W)} (hne : Ω.Nonempty) :
    gapB0 H Ω = ∫ p in (0 : ℝ)..1, revealPrimD H Ω p := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_revealPrim H Ω x)
    ((continuous_revealPrimD H Ω).intervalIntegrable 0 1),
    revealPrim_one H hne, revealPrim_zero, sub_zero]

lemma revealK_nonneg {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H)
    {σ : Equiv.Perm W} (hσ : σ ∈ Ω) (R : Finset W) : 0 ≤ revealK H Ω σ R := by
  refine le_trans ?_ (half_sum_le_revealK H hΩ hσ R)
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact div_nonneg (sq_nonneg _)
    (add_nonneg (revealQ_nonneg Ω σ R i j) (revealU_nonneg H σ R i j))

/-- `J ≥ 0` on `[0, 1]`. -/
lemma revealJ_nonneg {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ revealJ H Ω p := by
  unfold revealJ revealE
  have h := bernE_mono (W := W) hp0 hp1 (F := fun _ => 0)
    (F' := fun R => ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, revealK H Ω σ R) fun R =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun σ hσ => revealK_nonneg H hΩ hσ R)
  rwa [bernE_const] at h

end Identity

end Reveal

open Reveal in
/-- **Lemma 6.2, the two inequalities of (D.1).** -/
theorem revealDivergenceBounds : RevealDivergenceBounds := by
  intro W _ _ H _ Ω hΩ σ hσ R
  refine ⟨?_, half_sum_le_revealK H hΩ hσ R⟩
  rw [Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j hj => col_le_sum H hσ R hj) (by norm_num)

open Reveal in
/-- **Lemma 6.2, the first identity of (D.1)**: `B₀(Ω) = ∫₀¹ J(p) dp / p`. -/
theorem revealIdentity : RevealIdentity := by
  intro W _ _ H _ Ω hne hΩ
  rw [gapB0_eq_integral H hne, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun p hp => ?_
  have hp0 : p ≠ 0 := hp.1.ne'
  simp only [revealJ_eq H hΩ]
  rw [mul_div_cancel_left₀ _ hp0]

open Reveal in
/-- **Lemma 6.2, the window form of (D.1)**: if `J ≥ m` on `[a, b] ⊆ (0, 1]` then
`m log (b / a) ≤ B₀(Ω)`. -/
theorem revealWindow : RevealWindow := by
  intro W _ _ H _ Ω hne hΩ a b m ha hab hb hJ
  have hint : ∀ x y : ℝ, IntervalIntegrable (revealPrimD H Ω) MeasureTheory.volume x y :=
    fun x y => (continuous_revealPrimD H Ω).intervalIntegrable x y
  have hnn : ∀ p : ℝ, 0 < p → p ≤ 1 → 0 ≤ revealPrimD H Ω p := by
    intro p hp hp1
    have h1 : 0 ≤ revealJ H Ω p := revealJ_nonneg H hΩ hp.le hp1
    rw [revealJ_eq H hΩ] at h1
    exact nonneg_of_mul_nonneg_right h1 hp
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  rw [gapB0_eq_integral H hne]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)
  have n1 : 0 ≤ ∫ p in (0 : ℝ)..a, revealPrimD H Ω p := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ha.le
      (intervalIntegrable_const (c := (0 : ℝ))) (hint 0 a)
      (fun x hx => hnn x hx.1 (by linarith [hx.2]))
    simpa using h
  have n2 : 0 ≤ ∫ p in b..1, revealPrimD H Ω p := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hb
      (intervalIntegrable_const (c := (0 : ℝ))) (hint b 1)
      (fun x hx => hnn x (by linarith [hx.1]) hx.2.le)
    simpa using h
  have n3 : m * Real.log (b / a) ≤ ∫ p in a..b, revealPrimD H Ω p := by
    rw [← integral_inv_of_pos ha hb0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ?_ (hint a b) fun p hp => ?_
    · refine (intervalIntegral.intervalIntegrable_inv (f := fun x => x) ?_
        continuousOn_id).const_mul m
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact (lt_of_lt_of_le ha hx.1).ne'
    · have hp0 : 0 < p := lt_of_lt_of_le ha hp.1
      have h1 := hJ p hp.1 hp.2
      rw [revealJ_eq H hΩ] at h1
      rw [← div_eq_mul_inv, div_le_iff₀ hp0]
      linarith
  linarith

end Fixed

end UpperMatching
