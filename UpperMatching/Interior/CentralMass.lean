import UpperMatching.Interior.Statements
import UpperMatching.Interior.Bernoulli
import UpperMatching.Interior.BlockScale
import UpperMatching.Interior.Saddle

/-!
# Lemma 4.2: the central mass (`proof.md`, lines 290 and 301–305)

At a saddle (the mean of the size law of the benchmark is the integer `k`) the probability of the
value `k` is at least `c / √m`, `m = min(k, N - k)`, with the absolute constants `c = 1/40` and
`K = 5`.

The route is Fourier inversion with explicit inequalities instead of a limit.  Write `p_j` for
the size law of a polynomial `P` at activity `x` and

`ker P x k t = ∑_j p_j cos((j - k) t) = Re (e^{-ikt} φ(x, t))`.

* `integral_ker`: `∫_{-π}^{π} ker = 2π p_k`.
* `ker_ge_parabola`: if the mean is `k`, then `ker t ≥ 1 - V t²/2` for every `t`
  (`cos u ≥ 1 - u²/2`; only the variance `V` is used).
* `abs_ker_le`: `|ker t| ≤ |φ(x, t)|`, which is at most `exp(-2 V t²/π²)` for `|t| ≤ π` by (C.3).
* `integral_lower`: a continuous `g` with `g ≥ 1 - s² t²/2` everywhere and
  `g ≥ -exp(-2 s² t²/π²)` on `[-π, π]`, `s ≥ 1`, has `∫_{-π}^{π} g ≥ (9/50)/s`.  The interval is
  cut at `±τ`, `τ = 19/(10 s)`; the Gaussian tails are bounded with the factor `t/τ ≥ 1`, which
  gives an explicit primitive.
* `centralMass_of : SaddleVariance → CentralMass` and `centralMass : CentralMass`.

All auxiliary statements are in the namespace `UpperMatching.Central`.
-/

open Polynomial Finset Filter MeasureTheory intervalIntegral

open scoped Classical Real Topology

namespace UpperMatching

namespace Central

open _root_.UpperMatching.Bernoulli

/-! ### The real kernel `∑_j p_j cos((j - k) t)` -/

/-- `∑_j p_j cos((j - k) t)`, the real part of `e^{-ikt} φ(x, t)`. -/
noncomputable def ker (P : ℝ[X]) (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (P.natDegree + 1), pprob P x j * Real.cos (((j : ℝ) - k) * t)

lemma continuous_ker (P : ℝ[X]) (x : ℝ) (k : ℕ) : Continuous (ker P x k) := by
  unfold ker
  fun_prop

/-- The characteristic function is `∑_j p_j e^{ijt}`. -/
lemma pchar_eq_sum (P : ℝ[X]) (x t : ℝ) :
    pchar P x t = ∑ j ∈ range (P.natDegree + 1),
      ((pprob P x j : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree < P.natDegree + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  rw [pchar, circleValue, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : (algebraMap ℝ ℂ) (P.coeff j) = ((P.coeff j : ℝ) : ℂ) := rfl
  have he : (j : ℂ) * (Complex.I * (t : ℂ)) = (((j : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Polynomial.coeff_map, hc, mul_pow, ← Complex.exp_nat_mul, he, pprob]
  push_cast
  ring

/-- `ker` is the real part of `e^{-ikt} φ(x, t)`. -/
lemma ker_eq_re (P : ℝ[X]) (x : ℝ) (k : ℕ) (t : ℝ) :
    ker P x k t
      = (Complex.exp (((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I) * pchar P x t).re := by
  rw [pchar_eq_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  congr 2
  ring

/-- `|ker t| ≤ |φ(x, t)|`. -/
lemma abs_ker_le (P : ℝ[X]) (x : ℝ) (k : ℕ) (t : ℝ) : |ker P x k t| ≤ ‖pchar P x t‖ := by
  rw [ker_eq_re]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma integral_cos_sub (j k : ℕ) :
    ∫ t in (-π)..π, Real.cos (((j : ℝ) - k) * t) = if j = k then 2 * π else 0 := by
  split_ifs with h
  · subst h
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hne : ((j : ℝ) - k) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hne, integral_cos]
    have h1 : Real.sin (((j : ℝ) - k) * π) = 0 := by
      have := Real.sin_int_mul_pi ((j : ℤ) - k)
      push_cast at this
      exact this
    have h2 : ((j : ℝ) - k) * -π = -(((j : ℝ) - k) * π) := by ring
    rw [h2, Real.sin_neg, h1]
    simp

/-- Fourier inversion: `∫_{-π}^{π} ker = 2π p_k`. -/
lemma integral_ker (P : ℝ[X]) (x : ℝ) (k : ℕ) :
    ∫ t in (-π)..π, ker P x k t = 2 * π * pprob P x k := by
  unfold ker
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_cos_sub, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · ring
    · have : P.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [pprob, this]
  · intro j _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- If the mean is `k`, then `ker t ≥ 1 - V t²/2`. -/
lemma ker_ge_parabola (P : ℝ[X]) {x : ℝ} {k : ℕ} (hP : P.eval x ≠ 0)
    (hp : ∀ j, 0 ≤ pprob P x j) (hk : pmean P x = k) (t : ℝ) :
    1 - pvar P x * t ^ 2 / 2 ≤ ker P x k t := by
  have h1 : 1 - pvar P x * t ^ 2 / 2
      = ∑ j ∈ range (P.natDegree + 1), pprob P x j * (1 - (((j : ℝ) - k) * t) ^ 2 / 2) := by
    have h : ∀ j ∈ range (P.natDegree + 1), pprob P x j * (1 - (((j : ℝ) - k) * t) ^ 2 / 2)
        = pprob P x j - t ^ 2 / 2 * (((j : ℝ) - pmean P x) ^ 2 * pprob P x j) := fun j _ => by
      rw [hk]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pprob P hP,
      ← pvar_eq_sum P hP]
    ring
  rw [h1]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos) (hp j)

/-! ### The integral inequality -/

/-- The middle range: `∫_{-τ}^{τ} g ≥ 2τ - V τ³/3` when `g ≥ 1 - V t²/2`. -/
lemma integral_mid {g : ℝ → ℝ} (hg : Continuous g) {V τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ t, 1 - V * t ^ 2 / 2 ≤ g t) :
    2 * τ - V * τ ^ 3 / 3 ≤ ∫ t in (-τ)..τ, g t := by
  have hd : ∀ t ∈ Set.uIcc (-τ) τ,
      HasDerivAt (fun t : ℝ => t - V * t ^ 3 / 6) (1 - V * t ^ 2 / 2) t := by
    intro t _
    have h3 := ((hasDerivAt_pow 3 t).const_mul V).div_const 6
    convert (hasDerivAt_id' t).fun_sub h3 using 1
    norm_num
    ring
  have hc : Continuous fun t : ℝ => 1 - V * t ^ 2 / 2 := by fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -τ ≤ τ)
    (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun t _ => h t)
  rw [hI] at hm
  linarith

/-- A Gaussian tail on the right: `∫_τ^b g ≥ -exp(-c τ²)/(2 c τ)` when `g ≥ -exp(-c t²)` on
`[τ, b]`. -/
lemma integral_tail {g : ℝ → ℝ} (hg : Continuous g) {c τ b : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hτb : τ ≤ b) (h : ∀ t ∈ Set.Icc τ b, -Real.exp (-c * t ^ 2) ≤ g t) :
    -(Real.exp (-c * τ ^ 2) / (2 * c * τ)) ≤ ∫ t in τ..b, g t := by
  have hd : ∀ t ∈ Set.uIcc τ b,
      HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ 2) / (2 * c * τ))
        (-(t / τ * Real.exp (-c * t ^ 2))) t := by
    intro t _
    have h2 := (((hasDerivAt_pow 2 t).const_mul (-c)).exp).div_const (2 * c * τ)
    convert h2 using 1
    field_simp
    ring
  have hcont : Continuous fun t : ℝ => -(t / τ * Real.exp (-c * t ^ 2)) := by fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hτb
    (hcont.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun t ht => by
      refine le_trans ?_ (h t ht)
      have he := Real.exp_pos (-c * t ^ 2)
      have h1 : 1 ≤ t / τ := by
        rw [le_div_iff₀ hτ]
        linarith [ht.1]
      nlinarith)
  rw [hI] at hm
  have hpos : 0 < Real.exp (-c * b ^ 2) / (2 * c * τ) := by positivity
  linarith

/-- The same on the left: `∫_{-b}^{-τ} g ≥ -exp(-c τ²)/(2 c τ)`. -/
lemma integral_tail_left {g : ℝ → ℝ} (hg : Continuous g) {c τ b : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hτb : τ ≤ b) (h : ∀ t ∈ Set.Icc (-b) (-τ), -Real.exp (-c * t ^ 2) ≤ g t) :
    -(Real.exp (-c * τ ^ 2) / (2 * c * τ)) ≤ ∫ t in (-b)..(-τ), g t := by
  have h1 := integral_tail (g := fun t => g (-t)) (by fun_prop) hc hτ hτb (fun t ht => by
    have := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [neg_sq] at this)
  rwa [intervalIntegral.integral_comp_neg] at h1

/-- The numerical inequality behind the constants: with the cut `τ = 19/(10 s)`,
`19/5 - 6859/3000 - 5 π² exp(-361/(50 π²))/19 ≥ 9/50`. -/
lemma numeric_bound :
    (9 / 50 : ℝ) ≤ 19 / 5 - 6859 / 3000 - 5 * (π ^ 2 * Real.exp (-(361 / (50 * π ^ 2)))) / 19 := by
  have hpi : π ^ 2 ≤ 9.9225 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have hpi0 : 0 < π ^ 2 := by positivity
  have hy : (18 / 25 : ℝ) ≤ 361 / (50 * π ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 18 / 25)
  have hE : Real.exp (-(361 / (50 * π ^ 2))) ≤ 625 / 1237 := by
    have h1 : Real.exp (-(361 / (50 * π ^ 2))) ≤ Real.exp (-(18 / 25 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    refine h1.trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num at hq ⊢
    linarith
  have hw : π ^ 2 * Real.exp (-(361 / (50 * π ^ 2))) ≤ 9.9225 * (625 / 1237) :=
    mul_le_mul hpi hE (Real.exp_pos _).le (by norm_num)
  norm_num at hw ⊢
  linarith

/-- The integral inequality: a continuous `g` with `g ≥ 1 - s² t²/2` everywhere and
`g ≥ -exp(-2 s² t²/π²)` on `[-π, π]`, with `s ≥ 1`, has `∫_{-π}^{π} g ≥ (9/50)/s`. -/
lemma integral_lower {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (hs : 1 ≤ s)
    (h1 : ∀ t, 1 - s ^ 2 * t ^ 2 / 2 ≤ g t)
    (h2 : ∀ t, |t| ≤ π → -Real.exp (-2 * s ^ 2 * t ^ 2 / π ^ 2) ≤ g t) :
    9 / 50 / s ≤ ∫ t in (-π)..π, g t := by
  have hs0 : 0 < s := by linarith
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set τ : ℝ := 19 / (10 * s) with hτdef
  set c : ℝ := 2 * s ^ 2 / π ^ 2 with hcdef
  have hτ : 0 < τ := by positivity
  have hc : 0 < c := by positivity
  have hτpi : τ ≤ π := by
    have : τ ≤ 19 / 10 := by
      rw [hτdef, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h2' : ∀ t, |t| ≤ π → -Real.exp (-c * t ^ 2) ≤ g t := by
    intro t ht
    have := h2 t ht
    have he : -c * t ^ 2 = -2 * s ^ 2 * t ^ 2 / π ^ 2 := by
      rw [hcdef]
      ring
    rwa [he]
  have hmid := integral_mid hg hτ.le h1
  have hright := integral_tail hg hc hτ hτpi (fun t ht =>
    h2' t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
  have hleft := integral_tail_left hg hc hτ hτpi (fun t ht =>
    h2' t (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩))
  have hsplit : ∫ t in (-π)..π, g t
      = (∫ t in (-π)..(-τ), g t) + (∫ t in (-τ)..τ, g t) + ∫ t in τ..π, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
  have hcτ2 : -c * τ ^ 2 = -(361 / (50 * π ^ 2)) := by
    rw [hcdef, hτdef]
    field_simp
    ring
  have hval : 2 * τ - s ^ 2 * τ ^ 3 / 3
      - 2 * (Real.exp (-(361 / (50 * π ^ 2))) / (2 * c * τ))
      = (19 / 5 - 6859 / 3000 - 5 * (π ^ 2 * Real.exp (-(361 / (50 * π ^ 2)))) / 19) / s := by
    rw [hcdef, hτdef]
    field_simp
    ring
  rw [hcτ2] at hright hleft
  have hnum := div_le_div_of_nonneg_right numeric_bound hs0.le
  rw [← hval] at hnum
  rw [hsplit]
  linarith

/-! ### The central mass for a factored polynomial -/

/-- The central mass for the size law of a product of factors `1 + λ X`, `λ ≥ 0`: if the mean at
the activity `x > 0` is the integer `k` and the variance `V` is at least `1`, then
`p_k · √V ≥ 9/(100 π)`. -/
lemma pprob_mul_sqrt_ge {P : ℝ[X]} {n : ℕ} (hF : Factored P n) (hcoef : ∀ j, 0 ≤ P.coeff j)
    {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : pmean P x = k) (hV : 1 ≤ pvar P x) :
    9 / 50 ≤ 2 * π * (pprob P x k * Real.sqrt (pvar P x)) := by
  have hPpos := hF.eval_pos hx.le
  have hp : ∀ j, 0 ≤ pprob P x j := fun j =>
    div_nonneg (mul_nonneg (hcoef j) (pow_nonneg hx.le j)) hPpos.le
  set s := Real.sqrt (pvar P x) with hsdef
  have hs1 : 1 ≤ s := by
    rw [hsdef]
    exact Real.one_le_sqrt.mpr hV
  have hsq : s ^ 2 = pvar P x := Real.sq_sqrt (by linarith)
  have hint := integral_lower (continuous_ker P x k) hs1
    (fun t => by
      rw [hsq]
      exact ker_ge_parabola P hPpos.ne' hp hk t)
    (fun t ht => by
      rw [hsq]
      have h1 := abs_ker_le P x k t
      have h2 := hF.norm_pchar_le_gauss hx.le ht
      have h3 := neg_abs_le (ker P x k t)
      linarith)
  rw [integral_ker] at hint
  have hs0 : 0 < s := by linarith
  rw [div_le_iff₀ hs0] at hint
  linarith

end Central

open _root_.UpperMatching.Bernoulli in
/-- Lemma 4.2, the central mass (`proof.md`, lines 290 and 305), from the variance at the saddle:
`p_H(x, k) √m ≥ 1/40` at every saddle with `5 ≤ k ≤ N - 5`. -/
theorem centralMass_of (hsv : SaddleVariance) : CentralMass := by
  refine ⟨1 / 40, by norm_num, 5, ?_⟩
  intro Γ k x hs hK hkN
  obtain ⟨hV1, hV2⟩ := hsv Γ k x hs
  have hm : (5 : ℝ) ≤ Γ.mIn k := by
    unfold Inst.mIn
    exact_mod_cast (by omega : 5 ≤ min k (Γ.N - k))
  have hV : 1 ≤ pvar Γ.FH x := by linarith
  have hmain := Central.pprob_mul_sqrt_ge (factored_FH Γ) Γ.FH_coeff_nonneg hs.1 hs.2 hV
  have hp : 0 ≤ pprob Γ.FH x k :=
    div_nonneg (mul_nonneg (Γ.FH_coeff_nonneg k) (pow_nonneg hs.1.le k)) (Γ.FH_eval_pos hs.1.le).le
  have hsm : Real.sqrt (pvar Γ.FH x) ≤ Real.sqrt (Γ.mIn k) := Real.sqrt_le_sqrt hV2
  have hle : pprob Γ.FH x k * Real.sqrt (pvar Γ.FH x) ≤ pprob Γ.FH x k * Real.sqrt (Γ.mIn k) :=
    mul_le_mul_of_nonneg_left hsm hp
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h0 : 0 ≤ pprob Γ.FH x k * Real.sqrt (pvar Γ.FH x) := mul_nonneg hp (Real.sqrt_nonneg _)
  nlinarith

/-- Lemma 4.2, the central mass (`proof.md`, lines 290 and 305). -/
theorem centralMass : CentralMass := centralMass_of (saddleVariance_of blockScale)

end UpperMatching
