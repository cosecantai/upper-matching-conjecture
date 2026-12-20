import UpperMatching.Fourier

/-!
# Lemma 4.3, step 4: the polynomial transfer (`proof.md`, lines 315–321)

Pure complex analysis.  The main result is `transfer`: a function `f` holomorphic on the disc
`|s| < 1/4`, bounded by `M` on the circle `|s| = 1/4` and by `D` on the real segment
`[-1/8, 0]`, satisfies, for every degree `ℓ`, every `σ ∈ [0, 1]` and every real `t` with
`32 |t| ≤ σ²`,

`|f(it) - f(0)| ≤ (D + M 2^{-ℓ}) (2ℓ + 1) ((1 + 2σ)^ℓ - 1) + 2 M 2^{-ℓ}`.

The route is that of the source, with the Chebyshev expansion written in the Joukowski
variable: the Taylor polynomial `P` of degree `ℓ` of `f` differs from `f` by at most `M 2^{-ℓ}`
on `|s| ≤ 1/8` (Cauchy estimates); under `s = (α/4)(ζ + ζ⁻¹ - 2)`, `α = 1/8`, the function
`ζ^ℓ P(s)` is a polynomial `Q` of degree at most `2ℓ` in `ζ`, bounded on the unit circle by the
bound of `P` on `[-α, 0]`, so all its coefficients have this bound; finally `P(s) - P(0)` is
the sum of `q_j (ζ^{j-ℓ} - 1)`, and for `s = α u / 4` the two solutions `ζ, ζ⁻¹` are within
`2 √|u|` of `1`.  (The coefficients `q_j` are the Chebyshev coefficients of `P` halved, and
`(ζ^j + ζ^{-j})/2 = T_j(1 + u/2)`.)
-/

open Polynomial Finset

open scoped Classical Real Topology

namespace UpperMatching.LargeDef

/-! ### Coefficients of a complex polynomial bounded on the unit circle -/

/-- Coefficient extraction on the unit circle for a complex polynomial:
`∫_{-π}^{π} e^{-ikt} Q(e^{it}) dt = 2π [z^k]Q`. -/
theorem integral_eval_circle (Q : ℂ[X]) (k : ℕ) :
    ∫ t in (-π)..π, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ)))
        * Q.eval (Complex.exp (Complex.I * (t : ℂ)))
      = 2 * π * Q.coeff k := by
  set N := max Q.natDegree k + 1 with hN
  have hdeg : Q.natDegree < N := by omega
  have hterm : ∀ t : ℝ, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ)))
        * Q.eval (Complex.exp (Complex.I * (t : ℂ)))
      = ∑ j ∈ Finset.range N, Q.coeff j
          * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    intro t
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    have : Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
        = Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ)))
          * Complex.exp ((j : ℂ) * (Complex.I * (t : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  simp_rw [hterm]
  rw [intervalIntegral.integral_finsetSum]
  · have hint : ∀ j ∈ Finset.range N,
        ∫ t in (-π)..π, Q.coeff j
            * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
          = if j = k then 2 * π * Q.coeff k else 0 := by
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

/-- A complex polynomial bounded by `B` on the unit circle has all coefficients bounded by
`B`. -/
lemma norm_coeff_le_of_circle (Q : ℂ[X]) {B : ℝ}
    (h : ∀ t : ℝ, ‖Q.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ B) (k : ℕ) :
    ‖Q.coeff k‖ ≤ B := by
  have hint := integral_eval_circle Q k
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := B)
    (f := fun t : ℝ => Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ)))
        * Q.eval (Complex.exp (Complex.I * (t : ℂ)))) (fun t _ => by
      rw [norm_mul]
      have : -((k : ℂ) * Complex.I * (t : ℂ)) = ((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h t)
  rw [hint] at hb
  have h3 : |π - -π| = 2 * π := by
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring
  rw [h3] at hb
  have h4 : ‖(2 * π * Q.coeff k : ℂ)‖ = 2 * π * ‖Q.coeff k‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    simp
  rw [h4] at hb
  have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
  exact le_of_mul_le_mul_left (by linarith) hpi

/-! ### Powers near `1` and the Joukowski variable -/

lemma norm_pow_sub_one_le {z : ℂ} {ρ : ℝ} (h : ‖z - 1‖ ≤ ρ) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (1 + ρ) ^ n - 1 := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h
  have hz : ‖z‖ ≤ 1 + ρ := by
    have e : z = 1 + (z - 1) := by ring
    calc ‖z‖ = ‖1 + (z - 1)‖ := by rw [← e]
      _ ≤ ‖(1 : ℂ)‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ 1 + ρ := by rw [norm_one]; linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have e : z ^ (n + 1) - 1 = z ^ n * (z - 1) + (z ^ n - 1) := by ring
    rw [e]
    calc ‖z ^ n * (z - 1) + (z ^ n - 1)‖ ≤ ‖z ^ n * (z - 1)‖ + ‖z ^ n - 1‖ := norm_add_le _ _
      _ ≤ (1 + ρ) ^ n * ρ + ((1 + ρ) ^ n - 1) := by
          rw [norm_mul, norm_pow]
          gcongr
      _ = (1 + ρ) ^ (n + 1) - 1 := by ring

lemma one_add_pow_sub_one_mono {ρ : ℝ} (hρ : 0 ≤ ρ) {n m : ℕ} (h : n ≤ m) :
    (1 + ρ) ^ n - 1 ≤ (1 + ρ) ^ m - 1 := by
  have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ρ) h
  linarith

/-- The two solutions of `ζ + ζ⁻¹ = 2 + u` are within `2σ` of `1` when `|u| ≤ σ² ≤ 1`. -/
lemma exists_joukowski {u : ℂ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hu : ‖u‖ ≤ σ ^ 2) :
    ∃ ζ ζ' : ℂ, ζ * ζ' = 1 ∧ ζ + ζ' = 2 + u ∧ ‖ζ - 1‖ ≤ 2 * σ ∧ ‖ζ' - 1‖ ≤ 2 * σ := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (u + u ^ 2 / 4) (n := 2) two_pos
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  have hσσ : σ ^ 2 ≤ σ := by nlinarith
  have hy2 : ‖y‖ ^ 2 ≤ (3 / 2 * σ) ^ 2 := by
    rw [← norm_pow, hy]
    calc ‖u + u ^ 2 / 4‖ ≤ ‖u‖ + ‖u ^ 2 / 4‖ := norm_add_le _ _
      _ = ‖u‖ + ‖u‖ ^ 2 / 4 := by rw [norm_div, norm_pow]; norm_num
      _ ≤ σ ^ 2 + (σ ^ 2) ^ 2 / 4 := by gcongr
      _ ≤ (3 / 2 * σ) ^ 2 := by nlinarith [sq_nonneg σ, sq_nonneg (σ ^ 2)]
  have hyn : ‖y‖ ≤ 3 / 2 * σ :=
    (pow_le_pow_iff_left₀ (norm_nonneg y) (by positivity) two_ne_zero).mp hy2
  have hu2 : ‖u / 2‖ ≤ σ / 2 := by
    rw [norm_div]
    norm_num
    linarith
  refine ⟨1 + u / 2 + y, 1 + u / 2 - y, by linear_combination (-1 : ℂ) * hy, by ring, ?_, ?_⟩
  · have e : 1 + u / 2 + y - 1 = u / 2 + y := by ring
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  · have e : 1 + u / 2 - y - 1 = u / 2 - y := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)

/-! ### The polynomial inequality -/

/-- A polynomial `P` of degree at most `ℓ` bounded by `B` on `[-α, 0]` satisfies
`|P(α u / 4) - P(0)| ≤ B (2ℓ + 1) ((1 + 2σ)^ℓ - 1)` for complex `u` with `|u| ≤ σ² ≤ 1`. -/
theorem poly_transfer (a : ℕ → ℂ) (ℓ : ℕ) {α B σ : ℝ}
    (hB : ∀ r : ℝ, -α ≤ r → r ≤ 0 → ‖∑ n ∈ range (ℓ + 1), a n * (r : ℂ) ^ n‖ ≤ B)
    (hα : 0 ≤ α) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ σ ^ 2) :
    ‖∑ n ∈ range (ℓ + 1), a n * (((α / 4 : ℝ) : ℂ) * u) ^ n
        - ∑ n ∈ range (ℓ + 1), a n * (0 : ℂ) ^ n‖
      ≤ B * (2 * ℓ + 1) * ((1 + 2 * σ) ^ ℓ - 1) := by
  set β : ℂ := ((α / 4 : ℝ) : ℂ) with hβ
  set Q : ℂ[X] := ∑ n ∈ range (ℓ + 1), C (a n * β ^ n) * (X - C 1) ^ (2 * n) * X ^ (ℓ - n)
    with hQ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by linarith) le_rfl)
  -- the substitution
  have hQeval : ∀ ζ ζ' : ℂ, ζ * ζ' = 1 →
      Q.eval ζ * ζ' ^ ℓ = ∑ n ∈ range (ℓ + 1), a n * (β * (ζ + ζ' - 2)) ^ n := by
    intro ζ ζ' h
    rw [hQ, eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    have h1 : ζ' ^ ℓ = ζ' ^ (ℓ - n) * ζ' ^ n := by rw [← pow_add, Nat.sub_add_cancel hn']
    have h2 : ζ ^ (ℓ - n) * ζ' ^ (ℓ - n) = 1 := by rw [← mul_pow, h, one_pow]
    have h3 : (ζ - 1) ^ 2 * ζ' = ζ + ζ' - 2 := by linear_combination (ζ - 2) * h
    calc a n * β ^ n * (ζ - 1) ^ (2 * n) * ζ ^ (ℓ - n) * ζ' ^ ℓ
        = a n * β ^ n * (ζ - 1) ^ (2 * n) * ζ' ^ n * (ζ ^ (ℓ - n) * ζ' ^ (ℓ - n)) := by
          rw [h1]; ring
      _ = a n * (β * ((ζ - 1) ^ 2 * ζ')) ^ n := by
          rw [h2, mul_pow, mul_pow, ← pow_mul]; ring
      _ = a n * (β * (ζ + ζ' - 2)) ^ n := by rw [h3]
  -- the bound on the unit circle
  have hcirc : ∀ t : ℝ, ‖Q.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ B := by
    intro t
    set ζ := Complex.exp (Complex.I * (t : ℂ)) with hζ
    set ζ' := Complex.exp (-(Complex.I * (t : ℂ))) with hζ'
    have hmul : ζ * ζ' = 1 := by rw [hζ, hζ', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hn' : ‖ζ'‖ = 1 := by
      have : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hζ', this, Complex.norm_exp_ofReal_mul_I]
    have hsum : ζ + ζ' = ((2 * Real.cos t : ℝ) : ℂ) := by
      have h2 := Complex.two_cos (t : ℂ)
      rw [hζ, hζ']
      push_cast
      rw [h2]
      congr 2 <;> ring
    have hr : β * (ζ + ζ' - 2) = ((α / 4 * (2 * Real.cos t - 2) : ℝ) : ℂ) := by
      rw [hsum, hβ]; push_cast; ring
    have h1 := hQeval ζ ζ' hmul
    have h2 : ‖Q.eval ζ‖ = ‖Q.eval ζ * ζ' ^ ℓ‖ := by
      rw [norm_mul, norm_pow, hn', one_pow, mul_one]
    rw [h2, h1, hr]
    have hc1 := Real.cos_le_one t
    have hc2 := Real.neg_one_le_cos t
    exact hB _ (by nlinarith) (by nlinarith)
  have hcoef : ∀ j, ‖Q.coeff j‖ ≤ B := norm_coeff_le_of_circle Q hcirc
  -- the degree
  have hdeg : Q.natDegree < 2 * ℓ + 1 := by
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun n hn => ?_)
    have hn' : n ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    calc (C (a n * β ^ n) * (X - C 1) ^ (2 * n) * X ^ (ℓ - n)).natDegree
        ≤ (C (a n * β ^ n) * (X - C 1) ^ (2 * n)).natDegree + (X ^ (ℓ - n) : ℂ[X]).natDegree :=
          natDegree_mul_le
      _ ≤ ((X - C 1 : ℂ[X]) ^ (2 * n)).natDegree + (ℓ - n) :=
          add_le_add (natDegree_C_mul_le _ _) (natDegree_X_pow_le _)
      _ ≤ 2 * n * 1 + (ℓ - n) :=
          Nat.add_le_add_right
            (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_X_sub_C_le _))) _
      _ ≤ 2 * ℓ := by omega
  -- the two solutions
  obtain ⟨ζ, ζ', hmul, hsum, hζ, hζ'⟩ := exists_joukowski hσ0 hσ1 hu
  have hval : ∑ n ∈ range (ℓ + 1), a n * (β * u) ^ n
      = ∑ j ∈ range (2 * ℓ + 1), Q.coeff j * (ζ ^ j * ζ' ^ ℓ) := by
    have h1 := hQeval ζ ζ' hmul
    have e : ζ + ζ' - 2 = u := by rw [hsum]; ring
    rw [e] at h1
    rw [← h1, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hval0 : ∑ n ∈ range (ℓ + 1), a n * (0 : ℂ) ^ n
      = ∑ j ∈ range (2 * ℓ + 1), Q.coeff j := by
    have h1 := hQeval 1 1 (one_mul 1)
    have e : β * ((1 : ℂ) + 1 - 2) = 0 := by ring
    rw [e, one_pow, mul_one, Polynomial.eval_eq_sum_range' hdeg] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]
  rw [hval, hval0, ← Finset.sum_sub_distrib]
  have hρ : (0 : ℝ) ≤ 2 * σ := by linarith
  have hterm : ∀ j ∈ range (2 * ℓ + 1),
      ‖Q.coeff j * (ζ ^ j * ζ' ^ ℓ) - Q.coeff j‖ ≤ B * ((1 + 2 * σ) ^ ℓ - 1) := by
    intro j hj
    have hj' : j ≤ 2 * ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : Q.coeff j * (ζ ^ j * ζ' ^ ℓ) - Q.coeff j = Q.coeff j * (ζ ^ j * ζ' ^ ℓ - 1) := by
      ring
    rw [e, norm_mul]
    have hnn : 0 ≤ (1 + 2 * σ) ^ ℓ - 1 := by
      have := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + 2 * σ) (n := ℓ)
      linarith
    refine mul_le_mul (hcoef j) ?_ (norm_nonneg _) hB0
    rcases le_total j ℓ with hjl | hjl
    · have e2 : ζ ^ j * ζ' ^ ℓ = ζ' ^ (ℓ - j) := by
        have h1 : ζ' ^ ℓ = ζ' ^ (ℓ - j) * ζ' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjl]
        have h2 : ζ ^ j * ζ' ^ j = 1 := by rw [← mul_pow, hmul, one_pow]
        rw [h1]
        linear_combination ζ' ^ (ℓ - j) * h2
      rw [e2]
      exact (norm_pow_sub_one_le hζ' _).trans (one_add_pow_sub_one_mono hρ (Nat.sub_le _ _))
    · have e2 : ζ ^ j * ζ' ^ ℓ = ζ ^ (j - ℓ) := by
        have h1 : ζ ^ j = ζ ^ (j - ℓ) * ζ ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hjl]
        have h2 : ζ ^ ℓ * ζ' ^ ℓ = 1 := by rw [← mul_pow, hmul, one_pow]
        rw [h1]
        linear_combination ζ ^ (j - ℓ) * h2
      rw [e2]
      exact (norm_pow_sub_one_le hζ _).trans (one_add_pow_sub_one_mono hρ (by omega))
  calc ‖∑ j ∈ range (2 * ℓ + 1), (Q.coeff j * (ζ ^ j * ζ' ^ ℓ) - Q.coeff j)‖
      ≤ ∑ j ∈ range (2 * ℓ + 1), ‖Q.coeff j * (ζ ^ j * ζ' ^ ℓ) - Q.coeff j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (2 * ℓ + 1), B * ((1 + 2 * σ) ^ ℓ - 1) := Finset.sum_le_sum hterm
    _ = B * (2 * ℓ + 1) * ((1 + 2 * σ) ^ ℓ - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### The Taylor polynomial -/

/-- Cauchy estimates: the Taylor polynomial of degree `ℓ` at `0` of a function holomorphic on
`|s| < R` and bounded by `M` on `|s| = R` differs from it by at most `M 2^{-ℓ}` on
`|s| ≤ R/2`. -/
theorem taylor_trunc {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) (ℓ : ℕ) {s : ℂ} (hs : ‖s‖ ≤ R / 2) :
    ‖f s - ∑ n ∈ range (ℓ + 1), ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * s ^ n‖
      ≤ M / 2 ^ ℓ := by
  set a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 with ha
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hM (R : ℂ) ?_)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hcoef : ∀ n, ‖a n‖ ≤ M / R ^ n := by
    intro n
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf hM
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [ha]
    simp only
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hfac]
    calc ‖iteratedDeriv n f 0‖ ≤ n.factorial * M / R ^ n := h
      _ = n.factorial * (M / R ^ n) := by ring
  have hsR : s ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    linarith
  have hsum : HasSum (fun n => a n * s ^ n) (f s) := by
    have h := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hsR
    refine h.congr_fun fun n => ?_
    simp only [ha, sub_zero, smul_eq_mul]
    ring
  have htail := (hasSum_nat_add_iff' (ℓ + 1)).mpr hsum
  have hg : HasSum (fun n : ℕ => M * (1 / 2) ^ (ℓ + 1) * (1 / 2 : ℝ) ^ n)
      (M * (1 / 2) ^ (ℓ + 1) * 2) := hasSum_geometric_two.mul_left _
  have hbound := htail.norm_le_of_bounded hg (fun n => by
    rw [norm_mul, norm_pow]
    have h1 := hcoef (n + (ℓ + 1))
    have h2 : ‖s‖ ^ (n + (ℓ + 1)) ≤ (R / 2) ^ (n + (ℓ + 1)) :=
      pow_le_pow_left₀ (norm_nonneg _) hs _
    calc ‖a (n + (ℓ + 1))‖ * ‖s‖ ^ (n + (ℓ + 1))
        ≤ M / R ^ (n + (ℓ + 1)) * (R / 2) ^ (n + (ℓ + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M * (1 / 2) ^ (ℓ + 1) * (1 / 2 : ℝ) ^ n := by
          have hRk : R ^ (n + (ℓ + 1)) ≠ 0 := (pow_pos hR _).ne'
          rw [mul_assoc, ← pow_add, add_comm (ℓ + 1) n, div_pow, one_div_pow]
          field_simp)
  refine hbound.trans (le_of_eq ?_)
  rw [one_div_pow, pow_succ]
  field_simp

/-! ### The transfer -/

/-- The transfer estimate behind (C.4): see the header of this file. -/
theorem transfer {f : ℂ → ℂ} {M D σ : ℝ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 (1 / 4)))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖f z‖ ≤ M)
    (hD : ∀ r : ℝ, -(1 / 8) ≤ r → r ≤ 0 → ‖f (r : ℂ)‖ ≤ D)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ℓ : ℕ) {t : ℝ} (ht : 32 * |t| ≤ σ ^ 2) :
    ‖f ((t : ℂ) * Complex.I) - f 0‖
      ≤ (D + M / 2 ^ ℓ) * (2 * ℓ + 1) * ((1 + 2 * σ) ^ ℓ - 1) + 2 * (M / 2 ^ ℓ) := by
  set a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 with ha
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  have htr : ∀ s : ℂ, ‖s‖ ≤ 1 / 8 →
      ‖f s - ∑ n ∈ range (ℓ + 1), a n * s ^ n‖ ≤ M / 2 ^ ℓ := fun s hs =>
    taylor_trunc (by norm_num) hf hM ℓ (by linarith)
  have hP : ∀ r : ℝ, -(1 / 8 : ℝ) ≤ r → r ≤ 0 →
      ‖∑ n ∈ range (ℓ + 1), a n * (r : ℂ) ^ n‖ ≤ D + M / 2 ^ ℓ := by
    intro r h1 h2
    have h3 := htr (r : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h2]; linarith)
    have h4 := hD r h1 h2
    have e : ∑ n ∈ range (ℓ + 1), a n * (r : ℂ) ^ n
        = f r - (f r - ∑ n ∈ range (ℓ + 1), a n * (r : ℂ) ^ n) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hu : ‖(32 * (t : ℂ) * Complex.I)‖ ≤ σ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simpa using ht
  have hpt := poly_transfer a ℓ hP (by norm_num) hσ0 hσ1 hu
  have e1 : (((1 / 8 / 4 : ℝ) : ℂ)) * (32 * (t : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1] at hpt
  have hnt : ‖(t : ℂ) * Complex.I‖ ≤ 1 / 8 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_nonneg t]
  have h1 := htr _ hnt
  have h0 := htr 0 (by simp)
  have e : f ((t : ℂ) * Complex.I) - f 0
      = (f ((t : ℂ) * Complex.I) - ∑ n ∈ range (ℓ + 1), a n * ((t : ℂ) * Complex.I) ^ n)
        + (∑ n ∈ range (ℓ + 1), a n * ((t : ℂ) * Complex.I) ^ n
            - ∑ n ∈ range (ℓ + 1), a n * (0 : ℂ) ^ n)
        - (f 0 - ∑ n ∈ range (ℓ + 1), a n * (0 : ℂ) ^ n) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

end UpperMatching.LargeDef
