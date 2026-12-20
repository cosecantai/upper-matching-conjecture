import UpperMatching.Basic

/-!
# Coefficient extraction on the circle and the Fourier criterion (article, §4.1)

For a real polynomial `P` and `x > 0`, integrating `e^{-ikt} P(x e^{it})` over `[-π, π]`
returns `2π · [z^k]P · x^k`.  The Fourier criterion compares one coefficient of two
polynomials with positive values at `x` through the integral of the absolute difference of
their normalized values on the circle of radius `x`.
-/

open Polynomial MeasureTheory intervalIntegral

open scoped Real

namespace UpperMatching

/-- `∫_{-π}^{π} e^{int} dt = 0` for a nonzero integer `n`. -/
lemma integral_exp_int_mul_I {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (-π)..π, Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) = 0 := by
  have hc : (n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have h : Complex.exp ((n : ℂ) * Complex.I * ((π : ℝ) : ℂ))
      = Complex.exp ((n : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩
  rw [h, sub_self, zero_div]

/-- The value of a real polynomial at the point `x e^{it}` of the circle of radius `x`. -/
noncomputable def circleValue (P : ℝ[X]) (x t : ℝ) : ℂ :=
  (P.map (algebraMap ℝ ℂ)).eval ((x : ℂ) * Complex.exp (Complex.I * (t : ℂ)))

lemma continuous_circleValue (P : ℝ[X]) (x : ℝ) : Continuous fun t : ℝ => circleValue P x t := by
  unfold circleValue
  exact (P.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop)

/-- Coefficient extraction: `∫_{-π}^{π} e^{-ikt} P(x e^{it}) dt = 2π [z^k]P x^k`. -/
theorem integral_circleValue (P : ℝ[X]) (x : ℝ) (k : ℕ) :
    ∫ t in (-π)..π, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t
      = 2 * π * ((P.coeff k : ℂ) * (x : ℂ) ^ k) := by
  set N := max P.natDegree k + 1 with hN
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_map_le) (by omega)
  have hterm : ∀ t : ℝ, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t
      = ∑ j ∈ Finset.range N, ((P.coeff j : ℂ) * (x : ℂ) ^ j)
          * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    intro t
    rw [circleValue, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, mul_pow, ← Complex.exp_nat_mul]
    have : Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
        = Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ)))
          * Complex.exp ((j : ℂ) * (Complex.I * (t : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    have hc : (algebraMap ℝ ℂ) (P.coeff j) = ((P.coeff j : ℝ) : ℂ) := rfl
    rw [hc]
    ring
  simp_rw [hterm]
  rw [intervalIntegral.integral_finsetSum]
  · have hint : ∀ j ∈ Finset.range N,
        ∫ t in (-π)..π, ((P.coeff j : ℂ) * (x : ℂ) ^ j)
            * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
          = if j = k then 2 * π * ((P.coeff k : ℂ) * (x : ℂ) ^ k) else 0 := by
      intro j _
      rw [intervalIntegral.integral_const_mul]
      split_ifs with h
      · subst h
        simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero]
        rw [intervalIntegral.integral_const]
        simp only [sub_neg_eq_add, Complex.real_smul, mul_one]
        push_cast
        ring
      · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by
          intro h0
          exact h (by omega)
        rw [integral_exp_int_mul_I hne, mul_zero]
    rw [Finset.sum_congr rfl hint, Finset.sum_ite_eq' (Finset.range N) k]
    have hkN : k < N := by omega
    simp [hkN]
  · intro j _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The absolute value of a coefficient term is at most the mean of the absolute value on the
circle: `2π |a_k| x^k ≤ ∫ |P(x e^{it})| dt`. -/
lemma two_pi_mul_coeff_le (P : ℝ[X]) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    2 * π * (|P.coeff k| * x ^ k) ≤ ∫ t in (-π)..π, ‖circleValue P x t‖ := by
  have h := integral_circleValue P x k
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t : ℝ => Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t) hle
  rw [h] at hn
  have h1 : ‖(2 * π * ((P.coeff k : ℂ) * (x : ℂ) ^ k) : ℂ)‖ = 2 * π * (|P.coeff k| * x ^ k) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, abs_of_nonneg hx]
    simp
  have h2 : ∀ t : ℝ, ‖Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t‖
      = ‖circleValue P x t‖ := by
    intro t
    rw [norm_mul]
    have : -((k : ℂ) * Complex.I * (t : ℂ)) = ((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h1] at hn
  simp_rw [h2] at hn
  exact hn

/-- **Fourier criterion** (article, §4.1).  Let `P`, `Q` be real polynomials with positive
values at `x > 0`.  Write `1 - δ = P(x)/Q(x)`.  If
`(1 - δ) ∫ |Q(x e^{it})/Q(x) - P(x e^{it})/P(x)| dt/(2π) ≤ δ · [z^k]Q x^k / Q(x)`,
then `[z^k]P ≤ [z^k]Q`. -/
theorem coeff_le_of_fourier (P Q : ℝ[X]) {x : ℝ} (hx : 0 < x) (hP : 0 < P.eval x)
    (hQ : 0 < Q.eval x) (k : ℕ)
    (h : P.eval x / Q.eval x *
          ((∫ t in (-π)..π,
            ‖circleValue Q x t / ((Q.eval x : ℝ) : ℂ) - circleValue P x t / ((P.eval x : ℝ) : ℂ)‖) / (2 * π))
        ≤ (1 - P.eval x / Q.eval x) * (Q.coeff k * x ^ k / Q.eval x)) :
    P.coeff k ≤ Q.coeff k := by
  -- the polynomial `R = P / P(x) - Q / Q(x)` has circle value the difference of the two
  set R : ℝ[X] := C (P.eval x)⁻¹ * P - C (Q.eval x)⁻¹ * Q with hR
  have hRval : ∀ t : ℝ, circleValue R x t
      = circleValue P x t / ((P.eval x : ℝ) : ℂ) - circleValue Q x t / ((Q.eval x : ℝ) : ℂ) := by
    intro t
    simp only [circleValue, hR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hc : ∀ a : ℝ, (algebraMap ℝ ℂ) a = (a : ℂ) := fun _ => rfl
    simp only [hc, Complex.ofReal_inv]
    ring
  have hcoef : R.coeff k = P.coeff k / P.eval x - Q.coeff k / Q.eval x := by
    simp only [hR, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    ring
  have hmain := two_pi_mul_coeff_le R hx.le k
  have hnorm : ∀ t : ℝ, ‖circleValue R x t‖
      = ‖circleValue Q x t / ((Q.eval x : ℝ) : ℂ) - circleValue P x t / ((P.eval x : ℝ) : ℂ)‖ := by
    intro t
    rw [hRval, ← norm_neg]
    congr 1
    ring
  simp_rw [hnorm] at hmain
  set I := ∫ t in (-π)..π,
    ‖circleValue Q x t / ((Q.eval x : ℝ) : ℂ) - circleValue P x t / ((P.eval x : ℝ) : ℂ)‖ with hI
  have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
  have hxk : 0 < x ^ k := pow_pos hx k
  -- `(p_P - p_Q) ≤ I / (2π)`
  have h3 : (P.coeff k / P.eval x - Q.coeff k / Q.eval x) * x ^ k ≤ I / (2 * π) := by
    rw [le_div_iff₀ hpi]
    have := le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_abs_self (R.coeff k)) hxk.le) hpi.le) hmain
    rw [hcoef] at this
    linarith
  have hratio : 0 < P.eval x / Q.eval x := div_pos hP hQ
  have h4 := le_trans (mul_le_mul_of_nonneg_left h3 hratio.le) h
  -- clear denominators
  have h5 : P.eval x / Q.eval x * ((P.coeff k / P.eval x - Q.coeff k / Q.eval x) * x ^ k)
      - (1 - P.eval x / Q.eval x) * (Q.coeff k * x ^ k / Q.eval x)
      = (P.coeff k - Q.coeff k) * (x ^ k / Q.eval x) := by
    field_simp
    ring
  have h6 : (P.coeff k - Q.coeff k) * (x ^ k / Q.eval x) ≤ 0 := by
    rw [← h5]; linarith
  have h7 : 0 < x ^ k / Q.eval x := div_pos hxk hQ
  nlinarith [h6, h7]

end UpperMatching
