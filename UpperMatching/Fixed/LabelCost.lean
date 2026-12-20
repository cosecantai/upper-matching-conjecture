import UpperMatching.Fixed.MarginalBound

/-!
# Section 6.1: the label cost (Lemma 6.2, last assertion)

This file proves `labelCost : LabelCost` (`proof.md` lines 649–653, proof 665):
`𝔼 |D| ≤ C₁ (√(J(p) 𝔼 V) + J(p))` with `C₁ = 4`, for real column labels `|f_j| ≤ 1`.

## The route (that of the source)

For every `σ ∈ Ω` and every set `R` of retained rows, with `a_ij = f_j - g_i`:

* `D = ∑_{i ∈ R, j ∈ σR} (U_ij - Q_ij) a_ij` (`labelD_eq`).  This holds pointwise, not only on
  average: `∑_{i ∈ R} f_{σ i} = ∑_{j ∈ σR} f_j`, `Q` has unit column sums on `σR`, and `Q` and `U`
  both have unit row sums on `R`.
* With `W = ∑ (Q + U) a²` and `A = ∑ |Q - U| |a|`: `|D| ≤ A`, `A² ≤ 2 K W` (Cauchy–Schwarz and
  the first inequality of (D.1)), `W ≤ 2 V + 2 A` (as `|a| ≤ 2`), hence `W ≤ 4 V + 8 K` and
  `|D| ≤ √(8 K V) + 4 K` (`abs_sum_le`).
* The Cauchy–Schwarz inequality for the expectation (`Marginal.revealE_cs`) gives
  `𝔼 √(8 K V) ≤ 4 √(J(p) 𝔼 V)`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label0

open Reveal Marginal

/-! ### The scalar core -/

/-- The deterministic core of the label cost: if `½ ∑ (q - u)² / (q + u) ≤ K` and `|a| ≤ 2` then
`|∑ (u - q) a| ≤ √(8 K ∑ u a²) + 4 K`. -/
lemma abs_sum_le {ι : Type*} (s : Finset ι) (q u a : ι → ℝ) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hu : ∀ x ∈ s, 0 ≤ u x) (ha : ∀ x ∈ s, |a x| ≤ 2) {K : ℝ}
    (hK : 1 / 2 * ∑ x ∈ s, (q x - u x) ^ 2 / (q x + u x) ≤ K) :
    |∑ x ∈ s, (u x - q x) * a x| ≤ Real.sqrt (8 * K * ∑ x ∈ s, u x * a x ^ 2) + 4 * K := by
  set S := ∑ x ∈ s, (q x - u x) ^ 2 / (q x + u x) with hS
  set V := ∑ x ∈ s, u x * a x ^ 2 with hV
  set Wp := ∑ x ∈ s, (q x + u x) * a x ^ 2 with hWp
  set A := ∑ x ∈ s, |q x - u x| * |a x| with hA
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x hx =>
    div_nonneg (sq_nonneg _) (add_nonneg (hq x hx) (hu x hx))
  have hK0 : 0 ≤ K := by linarith
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x hx => mul_nonneg (hu x hx) (sq_nonneg _)
  have hW0 : 0 ≤ Wp := Finset.sum_nonneg fun x hx =>
    mul_nonneg (add_nonneg (hq x hx) (hu x hx)) (sq_nonneg _)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  -- Cauchy–Schwarz
  have hcs : A ^ 2 ≤ S * Wp := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun x hx => div_nonneg (sq_nonneg _) (add_nonneg (hq x hx) (hu x hx)))
      (fun x hx => mul_nonneg (add_nonneg (hq x hx) (hu x hx)) (sq_nonneg _))
      (fun x hx => ?_)
    have h1 := Marginal.sq_sub_le_div_mul (hq x hx) (hu x hx)
    calc (|q x - u x| * |a x|) ^ 2 = (q x - u x) ^ 2 * a x ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
      _ ≤ (q x - u x) ^ 2 / (q x + u x) * (q x + u x) * a x ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (q x - u x) ^ 2 / (q x + u x) * ((q x + u x) * a x ^ 2) := by ring
  have hAK : A ^ 2 ≤ 2 * K * Wp :=
    hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hW0)
  -- `|D| ≤ A`
  have hD : |∑ x ∈ s, (u x - q x) * a x| ≤ A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_sub_comm]
  -- `W ≤ 2 V + 2 A`
  have hW : Wp ≤ 2 * V + 2 * A := by
    rw [hWp, hV, hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 : (q x - u x) * a x ^ 2 ≤ |q x - u x| * |a x| * 2 := by
      calc (q x - u x) * a x ^ 2 ≤ |q x - u x| * a x ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ = |q x - u x| * |a x| * |a x| := by rw [← sq_abs (a x)]; ring
        _ ≤ |q x - u x| * |a x| * 2 :=
            mul_le_mul_of_nonneg_left (ha x hx) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  -- `W ≤ 4 V + 8 K`
  have hW' : Wp ≤ 4 * V + 8 * K := by
    by_contra hc
    rw [not_le] at hc
    have ht : 2 * V + 8 * K < Wp - 2 * V := by linarith
    have ht0 : 0 < Wp - 2 * V := by linarith
    have h1 : (Wp - 2 * V) ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ ht0.le (by linarith) 2
    have h2 : (Wp - 2 * V) * (2 * V + 8 * K) < (Wp - 2 * V) * (Wp - 2 * V) :=
      mul_lt_mul_of_pos_left ht ht0
    have h3 : 2 * V * (8 * K) ≤ 2 * V * (Wp - 2 * V) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  -- conclusion
  have hDsq : (∑ x ∈ s, (u x - q x) * a x) ^ 2 ≤ 8 * K * V + 16 * K ^ 2 := by
    have h1 : (∑ x ∈ s, (u x - q x) * a x) ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have h2 : 2 * K * Wp ≤ 2 * K * (4 * V + 8 * K) :=
      mul_le_mul_of_nonneg_left hW' (by linarith)
    linarith
  have hKV : 0 ≤ 8 * K * V := by positivity
  refine abs_le_of_sq_le_sq ?_ (add_nonneg (Real.sqrt_nonneg _) (by linarith))
  have h5 : (Real.sqrt (8 * K * V) + 4 * K) ^ 2
      = 8 * K * V + 8 * K * Real.sqrt (8 * K * V) + 16 * K ^ 2 := by
    rw [add_sq, Real.sq_sqrt hKV]
    ring
  have h6 : 0 ≤ 8 * K * Real.sqrt (8 * K * V) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

/-! ### The pointwise bound -/

section Pointwise

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- Retained rows of a supported permutation have unit row sums of `U`. -/
lemma sum_revealU_row_eq_one {σ : Equiv.Perm W} (hσ : σ ∈ suppPerms H) {R : Finset W} {i : W}
    (hi : i ∈ R) : ∑ j ∈ R.image σ, revealU H σ R i j = 1 := by
  rw [sum_revealU_row]
  have hs : 0 < revealS H σ R i :=
    revealS_pos_of_adj H (Finset.mem_image_of_mem σ hi) (mem_suppPerms.1 hσ i)
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs.ne')

lemma abs_labelG_le (σ : Equiv.Perm W) (R : Finset W) {f : W → ℝ} (hf : ∀ j, |f j| ≤ 1)
    (i : W) : |labelG H σ R f i| ≤ 1 := by
  unfold labelG
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_revealU_row_le_one H σ R i)
  rw [abs_mul, abs_of_nonneg (revealU_nonneg H σ R i j)]
  exact mul_le_of_le_one_right (revealU_nonneg H σ R i j) (hf j)

/-- `D = ∑_{i ∈ R, j ∈ σR} (U_ij - Q_ij) (f_j - g_i)`, for every `σ ∈ Ω` and every `R`. -/
lemma labelD_eq {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) {σ : Equiv.Perm W}
    (hσ : σ ∈ Ω) (R : Finset W) (f : W → ℝ) :
    labelD H σ R f
      = ∑ x ∈ R ×ˢ R.image σ,
          (revealU H σ R x.1 x.2 - revealQ Ω σ R x.1 x.2) * (f x.2 - labelG H σ R f x.1) := by
  rw [Finset.sum_product]
  have h1 : ∀ i ∈ R, ∑ j ∈ R.image σ,
      (revealU H σ R i j - revealQ Ω σ R i j) * (f j - labelG H σ R f i)
        = labelG H σ R f i - ∑ j ∈ R.image σ, revealQ Ω σ R i j * f j := by
    intro i hi
    have e : ∀ j ∈ R.image σ,
        (revealU H σ R i j - revealQ Ω σ R i j) * (f j - labelG H σ R f i)
          = revealU H σ R i j * f j - revealQ Ω σ R i j * f j
            - (revealU H σ R i j - revealQ Ω σ R i j) * labelG H σ R f i := fun j _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_sub_distrib, sum_revealU_row_eq_one H (hΩ hσ) hi,
      sum_revealQ_row hσ hi, sub_self, zero_mul, sub_zero]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_comm]
  have h2 : ∀ j ∈ R.image σ, ∑ i ∈ R, revealQ Ω σ R i j * f j = f j := by
    intro j hj
    rw [← Finset.sum_mul, sum_revealQ_col hσ hj, one_mul]
  rw [Finset.sum_congr rfl h2, Finset.sum_image fun x _ y _ h => σ.injective h]
  unfold labelD
  rw [Finset.sum_sub_distrib]

/-- `|D| ≤ √(8 K V) + 4 K`, for every `σ ∈ Ω` and every `R`. -/
lemma abs_labelD_le {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) {σ : Equiv.Perm W}
    (hσ : σ ∈ Ω) (R : Finset W) {f : W → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    |labelD H σ R f|
      ≤ Real.sqrt (8 * revealK H Ω σ R * labelV H σ R f) + 4 * revealK H Ω σ R := by
  have hV : labelV H σ R f
      = ∑ x ∈ R ×ˢ R.image σ, revealU H σ R x.1 x.2 * (f x.2 - labelG H σ R f x.1) ^ 2 := by
    rw [Finset.sum_product]
    rfl
  have hK : 1 / 2 * ∑ x ∈ R ×ˢ R.image σ,
      (revealQ Ω σ R x.1 x.2 - revealU H σ R x.1 x.2) ^ 2
        / (revealQ Ω σ R x.1 x.2 + revealU H σ R x.1 x.2) ≤ revealK H Ω σ R := by
    rw [Finset.sum_product]
    exact half_sum_le_revealK H hΩ hσ R
  rw [labelD_eq H hΩ hσ R f, hV]
  refine abs_sum_le (R ×ˢ R.image σ) (fun x => revealQ Ω σ R x.1 x.2)
    (fun x => revealU H σ R x.1 x.2) (fun x => f x.2 - labelG H σ R f x.1)
    (fun x _ => revealQ_nonneg Ω σ R x.1 x.2) (fun x _ => revealU_nonneg H σ R x.1 x.2)
    (fun x _ => ?_) hK
  have h1 := hf x.2
  have h2 := abs_labelG_le H σ R hf x.1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma labelV_nonneg (σ : Equiv.Perm W) (R : Finset W) (f : W → ℝ) : 0 ≤ labelV H σ R f := by
  unfold labelV
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (revealU_nonneg H σ R i j) (sq_nonneg _)

end Pointwise

end Label0

open Reveal Marginal Label0 in
/-- **Lemma 6.2, the label cost**: `𝔼 |D| ≤ 4 (√(J(p) 𝔼 V) + J(p))`. -/
theorem labelCost : LabelCost := by
  refine ⟨4, ?_⟩
  intro W _ _ H _ Ω hne hΩ f hf p hp hp1
  have hp0 : 0 ≤ p := hp.le
  have hp1' : p ≤ 1 := hp1.le
  have hJ0 : 0 ≤ revealJ H Ω p := revealJ_nonneg H hΩ hp0 hp1'
  have hV0 : 0 ≤ revealE Ω p (fun σ R => labelV H σ R f) :=
    revealE_nonneg hp0 hp1' fun σ _ R => labelV_nonneg H σ R f
  -- pointwise bound, then linearity
  have h1 : revealE Ω p (fun σ R => |labelD H σ R f|)
      ≤ revealE Ω p (fun σ R => Real.sqrt (8 * revealK H Ω σ R * labelV H σ R f)
          + 4 * revealK H Ω σ R) :=
    revealE_mono hp0 hp1' fun σ hσ R => abs_labelD_le H hΩ hσ R hf
  rw [revealE_add, revealE_const_mul] at h1
  -- Cauchy–Schwarz for the expectation
  have h2 := revealE_cs (Ω := Ω) hp0 hp1'
    (r := fun σ R => Real.sqrt (8 * revealK H Ω σ R * labelV H σ R f))
    (f := fun σ R => 8 * revealK H Ω σ R) (g := fun σ R => labelV H σ R f)
    (fun σ hσ R => mul_nonneg (by norm_num) (revealK_nonneg H hΩ hσ R))
    (fun σ _ R => labelV_nonneg H σ R f)
    (fun σ hσ R => by
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (revealK_nonneg H hΩ hσ R))
        (labelV_nonneg H σ R f))])
  rw [revealE_const_mul] at h2
  have hJ : revealE Ω p (fun σ R => revealK H Ω σ R) = revealJ H Ω p := rfl
  rw [hJ] at h1 h2
  have hx : 0 ≤ revealJ H Ω p * revealE Ω p (fun σ R => labelV H σ R f) := mul_nonneg hJ0 hV0
  have h3 : revealE Ω p (fun σ R => Real.sqrt (8 * revealK H Ω σ R * labelV H σ R f))
      ≤ 4 * Real.sqrt (revealJ H Ω p * revealE Ω p (fun σ R => labelV H σ R f)) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    rw [mul_pow, Real.sq_sqrt hx]
    linarith
  linarith

end Fixed

end UpperMatching
