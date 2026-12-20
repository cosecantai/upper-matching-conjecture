import UpperMatching.Interior.LargeDef.Transfer
import UpperMatching.Interior.LargeDef.Continuation
import UpperMatching.Interior.LargeDef.Arc

/-!
# Lemma 4.3 at one saddle (`proof.md`, lines 307–325)

* `arc_estimate`: equation (C.4) in explicit form.  At a saddle with `m = min(k, N - k)`,
  `D = D(x)`, a degree `ℓ ≥ 3` with `ℓ² ≤ m`, `D ≤ m`, `D m^A ≥ 1` and `m^{A+2} ≤ 2^ℓ`: for
  every real `t` with `|t| ≤ ℓ^{-8}` there is a logarithm `w` of `φ_G(x, t) / φ_H(x, t)` with
  `|w| ≤ (156 / ℓ²) D`.
* `C1_of_scale`: (C.1) with the factor `ε` at a saddle, under explicit inequalities between
  `m`, `ℓ`, `A`, `ε` and the constant `c` of the central mass.

The arc is `|t| ≤ ℓ^{-8}` with `ℓ` of the order of `log m`, instead of `|t| ≤ m^{-1/3}` in the
source: only natural powers occur, and the two requirements on the arc (`m τ² / log m → ∞` and
`ℓ² √τ log m → 0`) hold in the same way.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching.LargeDef

/-- Equation (C.4), explicit. -/
theorem arc_estimate (Γ : Inst) {k : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x) (A ℓ : ℕ)
    (hℓ : 3 ≤ ℓ) (hmℓ : (ℓ : ℝ) ^ 2 ≤ Γ.mIn k) (hDm : Γ.deficit x ≤ Γ.mIn k)
    (hDlow : 1 ≤ Γ.deficit x * Γ.mIn k ^ A) (hpow : Γ.mIn k ^ (A + 2) ≤ 2 ^ ℓ)
    {t : ℝ} (ht : |t| ≤ 1 / (ℓ : ℝ) ^ 8) :
    ∃ w : ℂ, pchar Γ.FG x t = pchar Γ.FH x t * Complex.exp w ∧
      ‖w‖ ≤ 156 / (ℓ : ℝ) ^ 2 * Γ.deficit x := by
  have hx := hs.1
  set m := Γ.mIn k with hm
  set D := Γ.deficit x with hD
  have h30 := oneBlockCoeffNonneg
  have hD0 : 0 ≤ D := deficit_nonneg h30 Γ hx.le
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ2 : (9 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  have hℓ3' : (27 : ℝ) ≤ (ℓ : ℝ) ^ 3 := by nlinarith
  have hℓ4 : (81 : ℝ) ≤ (ℓ : ℝ) ^ 4 := by nlinarith
  have hm9 : (9 : ℝ) ≤ m := hℓ2.trans hmℓ
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨L, hL⟩ := exists_continuation_saddle Γ hs
  -- the three hypotheses of the transfer
  have hf : DiffContOnCl ℂ L (Metric.ball 0 (1 / 4)) :=
    hL.diff.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num))
  have hM : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖L z‖ ≤ 3 * D + 3 * m := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := hL.bound z hz.le
    have e : L z = (L z - (D : ℂ)) + (D : ℂ) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD0]
    linarith
  have hDb : ∀ r : ℝ, -(1 / 8) ≤ r → r ≤ 0 → ‖L (r : ℂ)‖ ≤ D := by
    intro r h1 h2
    have hy : 0 ≤ x * Real.exp r := mul_nonneg hx.le (Real.exp_pos r).le
    rw [hL.real r (by rw [abs_lt]; constructor <;> linarith), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (deficit_nonneg h30 Γ hy)]
    refine deficit_mono h30 Γ hy ?_
    have : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr h2
    nlinarith
  have hL0 : L 0 = (D : ℂ) := by
    have h := hL.real 0 (by norm_num)
    simpa using h
  -- the parameters
  set σ : ℝ := 6 / (ℓ : ℝ) ^ 4 with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσ, div_le_one (by positivity)]
    linarith
  have ht' : 32 * |t| ≤ σ ^ 2 := by
    have e : σ ^ 2 = 36 * (1 / (ℓ : ℝ) ^ 8) := by
      rw [hσ, div_pow, ← pow_mul]
      norm_num
      ring
    have h8 : (0 : ℝ) ≤ 1 / (ℓ : ℝ) ^ 8 := by positivity
    rw [e]
    linarith
  have htr := transfer hf hM hDb hσ0 hσ1 ℓ ht'
  rw [hL0] at htr
  have ht2 : |t| < 1 / 2 := by
    have h8 : 1 / (ℓ : ℝ) ^ 8 ≤ 1 / 9 := by
      apply one_div_le_one_div_of_le (by norm_num)
      calc (9 : ℝ) ≤ (ℓ : ℝ) ^ 2 := hℓ2
        _ ≤ (ℓ : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  refine ⟨(D : ℂ) - L ((t : ℂ) * Complex.I), hL.char t ht2, ?_⟩
  rw [norm_sub_rev]
  refine htr.trans ?_
  -- the truncation error
  set E : ℝ := (3 * D + 3 * m) / 2 ^ ℓ with hE
  have hE0 : 0 ≤ E := by positivity
  have hEm : E ≤ 6 * D / m := by
    have hpos : (0 : ℝ) < m ^ (A + 2) := by positivity
    have h1 : E ≤ 6 * m / m ^ (A + 2) :=
      div_le_div₀ (by positivity) (by linarith) hpos hpow
    refine h1.trans ?_
    rw [div_le_div_iff₀ hpos hm0, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hDlow (sq_nonneg m)]
  have hmD : 6 * D / m ≤ D := by
    rw [div_le_iff₀ hm0]
    nlinarith
  have hE2 : 2 * E ≤ 12 / (ℓ : ℝ) ^ 2 * D := by
    have h1 : 6 * D / m ≤ 6 * D / (ℓ : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hmℓ
    have e : 12 / (ℓ : ℝ) ^ 2 * D = 2 * (6 * D / (ℓ : ℝ) ^ 2) := by ring
    rw [e]
    linarith
  -- the power
  have hpw : (1 + 2 * σ) ^ ℓ - 1 ≤ 24 / (ℓ : ℝ) ^ 3 := by
    have h1 : (1 + 2 * σ) ^ ℓ ≤ Real.exp (12 / (ℓ : ℝ) ^ 3) := by
      calc (1 + 2 * σ) ^ ℓ ≤ Real.exp (2 * σ) ^ ℓ :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * σ)]) ℓ
        _ = Real.exp (12 / (ℓ : ℝ) ^ 3) := by
            rw [← Real.exp_nat_mul]
            congr 1
            rw [hσ]
            field_simp
            ring
    have h2 : (0 : ℝ) ≤ 12 / (ℓ : ℝ) ^ 3 := by positivity
    have h3 : 12 / (ℓ : ℝ) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h4 := Real.abs_exp_sub_one_le (x := 12 / (ℓ : ℝ) ^ 3) (by rw [abs_of_nonneg h2]; exact h3)
    rw [abs_of_nonneg h2] at h4
    have h5 := le_abs_self (Real.exp (12 / (ℓ : ℝ) ^ 3) - 1)
    have e : 24 / (ℓ : ℝ) ^ 3 = 2 * (12 / (ℓ : ℝ) ^ 3) := by ring
    rw [e]
    linarith
  have hpw0 : 0 ≤ (1 + 2 * σ) ^ ℓ - 1 := by
    have := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + 2 * σ) (n := ℓ)
    linarith
  have hfirst : (D + E) * (2 * (ℓ : ℝ) + 1) * ((1 + 2 * σ) ^ ℓ - 1)
      ≤ 144 / (ℓ : ℝ) ^ 2 * D := by
    have h1 : D + E ≤ 2 * D := by linarith
    have h2 : 2 * (ℓ : ℝ) + 1 ≤ 3 * ℓ := by linarith
    calc (D + E) * (2 * (ℓ : ℝ) + 1) * ((1 + 2 * σ) ^ ℓ - 1)
        ≤ (2 * D) * (3 * ℓ) * (24 / (ℓ : ℝ) ^ 3) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hpw hpw0 (by positivity)
      _ = 144 / (ℓ : ℝ) ^ 2 * D := by
          field_simp
          ring
  have e : 156 / (ℓ : ℝ) ^ 2 * D = 144 / (ℓ : ℝ) ^ 2 * D + 12 / (ℓ : ℝ) ^ 2 * D := by ring
  rw [e]
  linarith

/-- (C.1) at a saddle when `D ≤ log m`, under explicit inequalities. -/
theorem C1_of_moderate (Γ : Inst) {k : ℕ} {x ε c : ℝ} (hs : Γ.IsSaddle k x) (hε : 0 < ε)
    (hc : 0 < c) (A ℓ : ℕ) (hp : c ≤ pprob Γ.FH x k * √(Γ.mIn k))
    (hDlow : 1 ≤ Γ.deficit x * Γ.mIn k ^ A) (hDup : Γ.deficit x ≤ Real.log (Γ.mIn k))
    (h1 : (1950 : ℝ) ≤ ℓ) (h2 : Real.log (Γ.mIn k) ≤ ℓ / 4) (h3 : (ℓ : ℝ) ^ 18 ≤ Γ.mIn k)
    (h4 : Γ.mIn k ^ (A + 2) ≤ 2 ^ ℓ) (h5 : 936 ≤ ε * c * (ℓ : ℝ) ^ 2)
    (h6 : ((A : ℝ) + 1) * (ℓ / 4) + Real.log (4 / (ε * c)) ≤ (ℓ : ℝ) ^ 2 / 150) :
    Γ.C1 ε k x := by
  have hx := hs.1
  set m := Γ.mIn k with hm
  set D := Γ.deficit x with hD
  have hD0 : 0 ≤ D := deficit_nonneg oneBlockCoeffNonneg Γ hx.le
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ3 : 3 ≤ ℓ := by
    have : ((3 : ℕ) : ℝ) ≤ ℓ := by push_cast; linarith
    exact_mod_cast this
  have hp16 : (ℓ : ℝ) ^ 16 ≤ (ℓ : ℝ) ^ 18 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hp2 : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 18 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hp1 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 18 := by
    simpa using pow_le_pow_right₀ hℓ1 (show 1 ≤ 18 by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm0
  have hDℓ : D ≤ ℓ / 4 := hDup.trans h2
  have hDm : D ≤ m := by linarith
  -- the arc
  set τ : ℝ := 1 / (ℓ : ℝ) ^ 8 with hτ
  set η : ℝ := 156 / (ℓ : ℝ) ^ 2 with hη
  have hη0 : 0 ≤ η := by positivity
  have harc : ∀ t : ℝ, |t| ≤ τ →
      ∃ w : ℂ, pchar Γ.FG x t = pchar Γ.FH x t * Complex.exp w ∧ ‖w‖ ≤ η * D :=
    fun t ht => arc_estimate Γ hs A ℓ hℓ3 (hp2.trans h3) hDm hDlow h4 ht
  have hηD : η * D ≤ 1 / 50 := by
    have h : η * D ≤ 156 / (ℓ : ℝ) ^ 2 * (ℓ / 4) := mul_le_mul_of_nonneg_left hDℓ hη0
    have e : 156 / (ℓ : ℝ) ^ 2 * (ℓ / 4) = 39 / ℓ := by
      field_simp
      ring
    rw [e] at h
    refine h.trans ?_
    rw [div_le_div_iff₀ hℓ0 (by norm_num)]
    linarith
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one (by positivity)]
    exact one_le_pow₀ hℓ1
  have hτsq : τ ^ 2 = 1 / (ℓ : ℝ) ^ 16 := by
    rw [hτ, div_pow, one_pow, ← pow_mul]
  have hmτ : 1 ≤ m * τ ^ 2 := by
    rw [hτsq, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hV := (saddleVariance Γ k x hs).1
  have hJ := fourierJ_le_of_arc Γ hx hm0 hV hτ0 hτ1 hmτ (mul_nonneg hη0 hD0) hηD harc
  refine C1_of_fourierJ Γ hx hε hc.le hm0 hp (hJ.trans ?_)
  have hpi3 := Real.pi_gt_three
  have hεc : 0 < ε * c := mul_pos hε hc
  -- the central part
  have hcen : 18 * (η * D) / √m ≤ π * (ε * c * D / √m) := by
    have h : 18 * η ≤ π * (ε * c) := by
      have e : 18 * η = 2808 / (ℓ : ℝ) ^ 2 := by rw [hη]; ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    have e1 : 18 * (η * D) / √m = (18 * η) * (D / √m) := by ring
    have e2 : π * (ε * c * D / √m) = (π * (ε * c)) * (D / √m) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h (div_nonneg hD0 hsm.le)
  -- the tail
  have htail : 4 * π * Real.exp (-(m * τ ^ 2 / 150)) ≤ π * (ε * c * D / √m) := by
    have hexp : (ℓ : ℝ) ^ 2 / 150 ≤ m * τ ^ 2 / 150 := by
      rw [hτsq, mul_one_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [le_div_iff₀ (by positivity), ← pow_add]
      exact h3
    have hlog : ((A + 1 : ℕ) : ℝ) * Real.log m + Real.log (4 / (ε * c)) ≤ m * τ ^ 2 / 150 := by
      have : ((A + 1 : ℕ) : ℝ) * Real.log m ≤ ((A : ℝ) + 1) * (ℓ / 4) := by
        push_cast
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hE : Real.exp (-(m * τ ^ 2 / 150)) ≤ (m ^ (A + 1))⁻¹ * (ε * c / 4) := by
      calc Real.exp (-(m * τ ^ 2 / 150))
          ≤ Real.exp (-(((A + 1 : ℕ) : ℝ) * Real.log m + Real.log (4 / (ε * c)))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (m ^ (A + 1))⁻¹ * (ε * c / 4) := by
            rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul,
              Real.exp_log hm0, Real.exp_log (by positivity), inv_div]
    have hmA : (m ^ A)⁻¹ ≤ D := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      exact hDlow
    have hsm1 : m⁻¹ ≤ (√m)⁻¹ := by
      apply inv_anti₀ hsm
      rw [Real.sqrt_le_iff]
      exact ⟨hm0.le, by nlinarith⟩
    have hkey : (m ^ (A + 1))⁻¹ ≤ D / √m := by
      rw [pow_succ, mul_inv, div_eq_mul_inv]
      exact mul_le_mul hmA hsm1 (by positivity) hD0
    calc 4 * π * Real.exp (-(m * τ ^ 2 / 150))
        ≤ 4 * π * ((m ^ (A + 1))⁻¹ * (ε * c / 4)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = π * (ε * c * (m ^ (A + 1))⁻¹) := by ring
      _ ≤ π * (ε * c * (D / √m)) := by
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
          exact mul_le_mul_of_nonneg_left hkey hεc.le
      _ = π * (ε * c * D / √m) := by ring
  linarith

/-- (C.1) with the factor `ε` at a saddle, under explicit inequalities between `m`, the
degree `ℓ`, the exponent `A`, `ε` and the constant `c` of the central mass. -/
theorem C1_of_scale (Γ : Inst) {k : ℕ} {x ε c : ℝ} (hs : Γ.IsSaddle k x) (hε : 0 < ε)
    (hc : 0 < c) (A ℓ : ℕ) (hp : c ≤ pprob Γ.FH x k * √(Γ.mIn k))
    (hDlow : 1 ≤ Γ.deficit x * Γ.mIn k ^ A)
    (h1 : (1950 : ℝ) ≤ ℓ) (h2 : Real.log (Γ.mIn k) ≤ ℓ / 4) (h3 : (ℓ : ℝ) ^ 18 ≤ Γ.mIn k)
    (h4 : Γ.mIn k ^ (A + 2) ≤ 2 ^ ℓ) (h5 : 936 ≤ ε * c * (ℓ : ℝ) ^ 2)
    (h6 : ((A : ℝ) + 1) * (ℓ / 4) + Real.log (4 / (ε * c)) ≤ (ℓ : ℝ) ^ 2 / 150) :
    Γ.C1 ε k x := by
  rcases le_or_gt (Γ.deficit x) (Real.log (Γ.mIn k)) with hD | hD
  · exact C1_of_moderate Γ hs hε hc A ℓ hp hDlow hD h1 h2 h3 h4 h5 h6
  · have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
    have hp2 : (ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 18 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have hℓ4 : (2 : ℝ) ≤ (ℓ : ℝ) ^ 4 := by
      have : (1950 : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      linarith [show (2 : ℝ) ≤ 1950 ^ 4 by norm_num]
    have hm2 : (2 : ℝ) ≤ Γ.mIn k := by linarith
    have hsq : (ℓ : ℝ) ^ 2 ≤ √(Γ.mIn k) := by
      apply Real.le_sqrt_of_sq_le
      have e : ((ℓ : ℝ) ^ 2) ^ 2 = (ℓ : ℝ) ^ 4 := by ring
      rw [e]
      linarith
    refine C1_of_large Γ hs.1 hε hc.le hm2 hp hD.le ?_
    have hεc : 0 < ε * c := mul_pos hε hc
    nlinarith [mul_le_mul_of_nonneg_left hsq hεc.le]

end UpperMatching.LargeDef
