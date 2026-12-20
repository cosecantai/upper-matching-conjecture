import UpperMatching.Interior.Results

/-!
# Lemma 4.3, step 5: from (C.4) to (C.1) (`proof.md`, lines 321–325)

Deterministic statements at one saddle.

* `one_sub_pvar_mul_sq_le`: `|φ(x, t)|² ≥ 1 - V t²` for a law of independent trials.
* `fourierJ_le_of_arc`: if on the arc `|t| ≤ τ` the two characteristic functions satisfy
  `φ_G = φ_H e^w` with `|w| ≤ η D` (this is (C.4)), `η D ≤ 1/50`, `V_H ≥ m/5` and
  `m τ² ≥ 1`, then
  `∫_{-π}^{π} |φ_H - φ_G| ≤ 18 η D / √m + 4π exp(-m τ² / 150)`.
  The value `t₀ = m^{-1/2}` gives `V_G ≥ m/30`, which bounds `φ_G` off the arc.
* `C1_of_fourierJ`: (C.1) with the factor `ε` follows from
  `∫ |φ_H - φ_G| ≤ 2π ε c D / √m` and `p_H(x, k) √m ≥ c`.
* `C1_of_large`: (C.1) when `D ≥ log m` (`proof.md`, line 311).
-/

open Polynomial Finset Filter MeasureTheory

open scoped Classical Real Topology

namespace UpperMatching.LargeDef

open _root_.UpperMatching.Bernoulli

/-! ### A lower bound for the characteristic function -/

lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) ∧ ∏ i ∈ s, (1 - a i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hj0 := h0 j (Finset.mem_insert_self j s)
    have hj1 := h1 j (Finset.mem_insert_self j s)
    have hP : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    constructor
    · nlinarith [ih'.1, ih'.2]
    · nlinarith [ih'.1, ih'.2]

/-- `|φ(x, t)|² ≥ 1 - V t²` for a law of independent trials. -/
lemma one_sub_pvar_mul_sq_le {P : ℝ[X]} {n : ℕ} (h : Factored P n) {x : ℝ} (hx : 0 ≤ x)
    (t : ℝ) : 1 - pvar P x * t ^ 2 ≤ ‖pchar P x t‖ ^ 2 := by
  obtain ⟨l, hl, rfl⟩ := h
  have hl' : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ l i := fun i _ => hl i
  rw [pchar_prod_linear hl' hx, pvar_prod_linear hl' hx, norm_prod, ← Finset.prod_pow]
  simp_rw [norm_sq_trial]
  have hs1 : Real.sin (t / 2) ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith [sq_nonneg (Real.cos (t / 2))]
  have hs2 : Real.sin (t / 2) ^ 2 ≤ t ^ 2 / 4 := by
    have := Real.sin_sq_le_sq (x := t / 2)
    nlinarith
  have hv : ∀ i, 0 ≤ prob (l i) x * (1 - prob (l i) x) ∧
      prob (l i) x * (1 - prob (l i) x) ≤ 1 / 4 := fun i => by
    have h0 := prob_nonneg (hl i) hx
    have h1 := prob_le_one (hl i) hx
    exact ⟨mul_nonneg h0 (by linarith), by nlinarith [sq_nonneg (prob (l i) x - 1 / 2)]⟩
  have hprod := (one_sub_sum_le_prod Finset.univ
    (fun i => 4 * (prob (l i) x * (1 - prob (l i) x)) * Real.sin (t / 2) ^ 2)
    (fun i _ => by have := (hv i).1; positivity)
    (fun i _ => by
      have h1 := (hv i).1
      have h2 := (hv i).2
      nlinarith [sq_nonneg (Real.sin (t / 2))])).1
  refine le_trans ?_ hprod
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hV : 0 ≤ ∑ i, prob (l i) x * (1 - prob (l i) x) :=
    Finset.sum_nonneg fun i _ => (hv i).1
  nlinarith

/-! ### The integral over the circle -/

lemma exp_neg_le_inv {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 / (1 + y) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])

lemma pi_sq_le_ten : π ^ 2 ≤ 10 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  nlinarith

/-- The Gaussian integral over `[-π, π]`. -/
lemma integral_gauss_le {b : ℝ} (hb : 0 < b) :
    ∫ t in (-π)..π, Real.exp (-b * t ^ 2) ≤ √(π / b) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_gaussian b]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall fun t => (Real.exp_pos _).le)

/-- The bound for `∫ |φ_H - φ_G|` from the arc estimate (C.4). -/
theorem fourierJ_le_of_arc (Γ : Inst) {x m τ η D : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hV : m / 5 ≤ pvar Γ.FH x) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hmτ : 1 ≤ m * τ ^ 2)
    (hηD0 : 0 ≤ η * D) (hηD : η * D ≤ 1 / 50)
    (harc : ∀ t : ℝ, |t| ≤ τ →
      ∃ w : ℂ, pchar Γ.FG x t = pchar Γ.FH x t * Complex.exp w ∧ ‖w‖ ≤ η * D) :
    ∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ 18 * (η * D) / √m + 4 * π * Real.exp (-(m * τ ^ 2 / 150)) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi10 := pi_sq_le_ten
  have hpisq : 0 < π ^ 2 := by positivity
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  -- the benchmark
  have hH : ∀ t : ℝ, |t| ≤ π → ‖pchar Γ.FH x t‖ ≤ Real.exp (-(m / 25) * t ^ 2) := by
    intro t ht
    refine ((factored_FH Γ).norm_pchar_le_gauss hx.le ht).trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_iff₀ hpisq]
    have ht2 := sq_nonneg t
    nlinarith [mul_nonneg hm.le ht2, mul_le_mul_of_nonneg_right hV ht2]
  -- the variance of `G`
  have hVG : m / 30 ≤ pvar Γ.FG x := by
    set t₀ : ℝ := 1 / √m with ht₀
    have ht₀sq : t₀ ^ 2 = 1 / m := by rw [ht₀, div_pow, one_pow, Real.sq_sqrt hm.le]
    have ht₀0 : 0 < t₀ := by rw [ht₀]; positivity
    have ht₀τ : |t₀| ≤ τ := by
      rw [abs_of_pos ht₀0]
      refine (pow_le_pow_iff_left₀ ht₀0.le hτ0.le two_ne_zero).mp ?_
      rw [ht₀sq, div_le_iff₀ hm]
      linarith
    obtain ⟨w, hw, hwn⟩ := harc t₀ ht₀τ
    have h1 := hH t₀ (by linarith)
    have h2 : ‖pchar Γ.FG x t₀‖ ≤ Real.exp (-(1 / 50)) := by
      rw [hw, norm_mul, Complex.norm_exp]
      have h3 : Real.exp w.re ≤ Real.exp (1 / 50) :=
        Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (hwn.trans hηD))
      have h4 : -(m / 25) * t₀ ^ 2 = -(1 / 25) := by
        rw [ht₀sq]; field_simp
      rw [h4] at h1
      calc ‖pchar Γ.FH x t₀‖ * Real.exp w.re
          ≤ Real.exp (-(1 / 25)) * Real.exp (1 / 50) :=
            mul_le_mul h1 h3 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-(1 / 50)) := by rw [← Real.exp_add]; norm_num
    have h5 : ‖pchar Γ.FG x t₀‖ ^ 2 ≤ 25 / 26 := by
      calc ‖pchar Γ.FG x t₀‖ ^ 2 ≤ Real.exp (-(1 / 50)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = Real.exp (-(1 / 25)) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 1 / (1 + 1 / 25) := exp_neg_le_inv (by norm_num)
        _ = 25 / 26 := by norm_num
    have h6 := one_sub_pvar_mul_sq_le (factored_FG Γ) hx.le t₀
    rw [ht₀sq] at h6
    have h7 : 1 - pvar Γ.FG x * (1 / m) ≤ 25 / 26 := h6.trans h5
    have h8 : pvar Γ.FG x * (1 / m) = pvar Γ.FG x / m := by ring
    rw [h8] at h7
    have h9 : 1 / 26 ≤ pvar Γ.FG x / m := by linarith
    rw [le_div_iff₀ hm] at h9
    linarith
  have hG : ∀ t : ℝ, |t| ≤ π → ‖pchar Γ.FG x t‖ ≤ Real.exp (-(m / 150) * t ^ 2) := by
    intro t ht
    refine ((factored_FG Γ).norm_pchar_le_gauss hx.le ht).trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_iff₀ hpisq]
    have ht2 := sq_nonneg t
    nlinarith [mul_nonneg hm.le ht2, mul_le_mul_of_nonneg_right hVG ht2]
  -- the pointwise bound
  set E : ℝ := Real.exp (-(m * τ ^ 2 / 150)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hpt : ∀ t ∈ Set.Icc (-π) π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ 2 * (η * D) * Real.exp (-(m / 25) * t ^ 2) + 2 * E := by
    intro t ht
    have htπ : |t| ≤ π := abs_le.mpr ht
    rcases le_or_gt |t| τ with hc | hc
    · obtain ⟨w, hw, hwn⟩ := harc t hc
      have e : pchar Γ.FH x t - pchar Γ.FG x t = pchar Γ.FH x t * (1 - Complex.exp w) := by
        rw [hw]; ring
      have h1 : ‖1 - Complex.exp w‖ ≤ 2 * (η * D) := by
        rw [norm_sub_rev]
        exact (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
      rw [e, norm_mul]
      calc ‖pchar Γ.FH x t‖ * ‖1 - Complex.exp w‖
          ≤ Real.exp (-(m / 25) * t ^ 2) * (2 * (η * D)) :=
            mul_le_mul (hH t htπ) h1 (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ 2 * (η * D) * Real.exp (-(m / 25) * t ^ 2) + 2 * E := by linarith
    · have hsq : τ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hτ0.le hc.le 2
      have h1 : ‖pchar Γ.FH x t‖ ≤ E :=
        (hH t htπ).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hm.le (sq_nonneg τ)]))
      have h2 : ‖pchar Γ.FG x t‖ ≤ E :=
        (hG t htπ).trans (Real.exp_le_exp.mpr (by nlinarith))
      have h3 : 0 ≤ 2 * (η * D) * Real.exp (-(m / 25) * t ^ 2) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      exact (norm_sub_le _ _).trans (by linarith)
  -- integration
  have hle : (-π : ℝ) ≤ π := by linarith
  have hint1 : IntervalIntegrable (fun t : ℝ => ‖pchar Γ.FH x t - pchar Γ.FG x t‖) volume
      (-π) π :=
    (((continuous_pchar Γ.FH x).sub (continuous_pchar Γ.FG x)).norm).intervalIntegrable _ _
  have hcont : Continuous fun t : ℝ => Real.exp (-(m / 25) * t ^ 2) := by fun_prop
  have hint2 : IntervalIntegrable
      (fun t : ℝ => 2 * (η * D) * Real.exp (-(m / 25) * t ^ 2) + 2 * E) volume (-π) π :=
    ((continuous_const.mul hcont).add continuous_const).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 hpt
  have hcalc : ∫ t in (-π)..π, (2 * (η * D) * Real.exp (-(m / 25) * t ^ 2) + 2 * E)
      = 2 * (η * D) * (∫ t in (-π)..π, Real.exp (-(m / 25) * t ^ 2)) + 2 * E * (π - -π) := by
    have hi1 : IntervalIntegrable
        (fun t : ℝ => 2 * (η * D) * Real.exp (-(m / 25) * t ^ 2)) volume (-π) π :=
      (continuous_const.mul hcont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun _ : ℝ => 2 * E) volume (-π) π :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hgauss : ∫ t in (-π)..π, Real.exp (-(m / 25) * t ^ 2) ≤ 9 / √m := by
    refine (integral_gauss_le (by positivity : (0 : ℝ) < m / 25)).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hm.le, div_div_eq_mul_div, div_le_div_iff_of_pos_right hm]
    nlinarith [Real.pi_lt_d2]
  rw [hcalc] at hmono
  refine hmono.trans ?_
  have h1 : 2 * (η * D) * (∫ t in (-π)..π, Real.exp (-(m / 25) * t ^ 2))
      ≤ 2 * (η * D) * (9 / √m) := mul_le_mul_of_nonneg_left hgauss (by linarith)
  have h2 : 2 * (η * D) * (9 / √m) = 18 * (η * D) / √m := by ring
  have h3 : 2 * E * (π - -π) = 4 * π * E := by ring
  linarith

/-! ### From the integral to (C.1) -/

/-- (C.1) with the factor `ε` from `∫ |φ_H - φ_G| ≤ 2π ε c D / √m` and `p_H √m ≥ c`. -/
theorem C1_of_fourierJ (Γ : Inst) {k : ℕ} {x ε c m : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hc : 0 ≤ c) (hm : 0 < m) (hp : c ≤ pprob Γ.FH x k * √m)
    (hJ : ∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ 2 * π * (ε * c * Γ.deficit x / √m)) : Γ.C1 ε k x := by
  have hD := deficit_nonneg oneBlockCoeffNonneg Γ hx.le
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm
  have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
  refine C1_of_bound Γ hx.le hε hD le_rfl (div_nonneg hc hsm.le)
    ((div_le_iff₀ hsm).mpr hp) ?_
  have hJ' : (∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖) / (2 * π)
      ≤ ε * c * Γ.deficit x / √m := by
    rw [div_le_iff₀ hpi]
    linarith
  have hexp : Real.exp (-Γ.deficit x) * Γ.deficit x ≤ 1 - Real.exp (-Γ.deficit x) := by
    have h1 := Real.add_one_le_exp (Γ.deficit x)
    have h2 : Real.exp (-Γ.deficit x) * Real.exp (Γ.deficit x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-Γ.deficit x)]
  have he : 0 < Real.exp (-Γ.deficit x) := Real.exp_pos _
  rw [Inst.fourierInt, ← Γ.exp_neg_deficit hx.le]
  calc Real.exp (-Γ.deficit x)
        * ((∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖) / (2 * π))
      ≤ Real.exp (-Γ.deficit x) * (ε * c * Γ.deficit x / √m) :=
        mul_le_mul_of_nonneg_left hJ' he.le
    _ = ε * (Real.exp (-Γ.deficit x) * Γ.deficit x * (c / √m)) := by ring
    _ ≤ ε * ((1 - Real.exp (-Γ.deficit x)) * (c / √m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp (div_nonneg hc hsm.le)) hε.le

/-- (C.1) with the factor `ε` when `D ≥ log m` (`proof.md`, line 311). -/
theorem C1_of_large (Γ : Inst) {k : ℕ} {x ε c m : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hc : 0 ≤ c) (hm : 2 ≤ m) (hp : c ≤ pprob Γ.FH x k * √m)
    (hD : Real.log m ≤ Γ.deficit x) (hbig : 4 ≤ ε * c * √m) : Γ.C1 ε k x := by
  have hm0 : 0 < m := by linarith
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm0
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  refine C1_of_bound Γ hx.le hε hlog hD (div_nonneg hc hsm.le)
    ((div_le_iff₀ hsm).mpr hp) ?_
  have h1 := fourierInt_le_exp Γ hx.le
  have h2 : Real.exp (-Γ.deficit x) ≤ 1 / m := by
    calc Real.exp (-Γ.deficit x) ≤ Real.exp (-Real.log m) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / m := by rw [Real.exp_neg, Real.exp_log hm0, one_div]
  have h3 : Real.exp (-Real.log m) = 1 / m := by rw [Real.exp_neg, Real.exp_log hm0, one_div]
  rw [h3]
  have h4 : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
  have hsq : √m * √m = m := Real.mul_self_sqrt hm0.le
  -- `2 / m ≤ ε (1/2) (c / √m)` since `4 ≤ ε c √m`
  have h5 : 2 * (1 / m) ≤ ε * ((1 / 2) * (c / √m)) := by
    have e1 : 2 * (1 / m) = 2 / (√m * √m) := by rw [hsq]; ring
    have e2 : ε * ((1 / 2) * (c / √m)) = (ε * c * √m / 2) / (√m * √m) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hsm hsm).le
  have h6 : ε * ((1 / 2) * (c / √m)) ≤ ε * ((1 - 1 / m) * (c / √m)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc hsm.le)) hε.le
  linarith

end UpperMatching.LargeDef
