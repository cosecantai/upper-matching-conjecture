import UpperMatching.Interior.Defs

/-!
# The size law of a polynomial with real factors (`proof.md`, lines 271, 299–304)

For a real polynomial `P = ∏ i, (1 + λ_i X)` with `λ_i ≥ 0` and an activity `x ≥ 0`, the law
with weights `[z^j]P · x^j` is the law of a sum of independent Bernoulli trials with success
probabilities `p_i = λ_i x / (1 + λ_i x)`.  This file gives the consequences for the quantities
`pmean`, `pvar`, `pchar` of `Interior/Defs.lean`.

## General polynomials

* `pmean_mul`, `pvar_mul`, `pthird_mul`, `pchar_mul` and the versions for finite products and
  powers: mean, variance and third central moment add, the characteristic function multiplies.
* `pthird`: the third central moment, as an expression in `P`.
* `hasDerivAt_pmean`, `hasDerivAt_pvar`: `x μ'(x) = V(x)` and `x V'(x) = κ₃(x)`.
* `pmean_eq_sum`, `pvar_eq_sum`, `pthird_eq_sum`: these three numbers are the mean, the variance
  and the third central moment of the law `pprob P x`.

## Products of factors `1 + λ X`

* `prob l x = l x / (1 + l x)`.
* `pmean_prod_linear`, `pvar_prod_linear`, `pthird_prod_linear`, `pchar_prod_linear`.
* `pvar_nonneg`, `pvar_le_pmean`, `pvar_le_card_sub_pmean`, `abs_pthird_le_pvar`.
* `norm_pchar_prod_linear_le`: `|φ(x, t)| ≤ exp(-2 V sin²(t/2))`, equation (C.3);
  `Factored.norm_pchar_le_gauss`: `|φ(x, t)| ≤ exp(-2 V t²/π²)` for `|t| ≤ π`.
* `strictMonoOn_pmean`, `tendsto_pmean_zero`, `tendsto_pmean_atTop`.

## Polynomials with a factorization

* `Factored P n`: `P` is a product of `n` factors `1 + λ X` with `λ ≥ 0`; `PosFactored P n`: the
  same with all `λ > 0`.  The lemmas `Factored.pvar_nonneg`, `Factored.pvar_le_pmean`,
  `Factored.pvar_le_sub`, `Factored.abs_pthird_le_pvar`, `Factored.norm_pchar_le`,
  `Factored.norm_pchar_le_gauss`, `Factored.hasDerivAt_pmean`, `Factored.continuousOn_pmean`,
  `Factored.tendsto_pmean_zero`, `PosFactored.strictMonoOn_pmean`,
  `PosFactored.tendsto_pmean_atTop`, `PosFactored.pvar_pos` do not mention the `λ_i`.

## The matching polynomials

* `Inst.exists_factor_FG`, `exists_factor_blockR`, `Inst.exists_factor_FH`: the factorizations,
  from `matchPoly_factor`; for the block and the benchmark all `λ_i` are positive.
* `factored_FG`, `posFactored_blockR`, `posFactored_FH`: the three polynomials are factored, so
  all the statements above apply to `Γ.FG`, `blockR d` and `Γ.FH`.
* `pmean_FH`, `pvar_FH`, `pthird_FH`, `pchar_FH`: the benchmark in terms of the block.

Everything except the three `exists_factor` theorems is in the namespace
`UpperMatching.Bernoulli`.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace Bernoulli

/-! ### General polynomials: products -/

section General

variable (P Q : ℝ[X]) {x : ℝ}

/-- The third central moment of the law with weights `[z^j]P · x^j`: with
`f₂ = x² P''(x)/P(x)`, `f₃ = x³ P'''(x)/P(x)` and `μ = pmean P x` it is
`f₃ + 3 f₂ + μ - 3 μ (f₂ + μ) + 2 μ³`. -/
noncomputable def pthird (P : ℝ[X]) (x : ℝ) : ℝ :=
  x ^ 3 * (derivative (derivative (derivative P))).eval x / P.eval x
    + 3 * (x ^ 2 * (derivative (derivative P)).eval x / P.eval x) + pmean P x
    - 3 * pmean P x * (x ^ 2 * (derivative (derivative P)).eval x / P.eval x + pmean P x)
    + 2 * pmean P x ^ 3

@[simp] lemma pmean_one (x : ℝ) : pmean 1 x = 0 := by simp [pmean]

@[simp] lemma pvar_one (x : ℝ) : pvar 1 x = 0 := by simp [pvar]

@[simp] lemma pthird_one (x : ℝ) : pthird 1 x = 0 := by simp [pthird]

@[simp] lemma pmean_zero_right : pmean P 0 = 0 := by simp [pmean]

@[simp] lemma pvar_zero_right : pvar P 0 = 0 := by simp [pvar]

lemma circleValue_one (x t : ℝ) : circleValue 1 x t = 1 := by simp [circleValue]

lemma circleValue_mul (x t : ℝ) :
    circleValue (P * Q) x t = circleValue P x t * circleValue Q x t := by
  simp [circleValue]

lemma circleValue_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x t : ℝ) :
    circleValue (∏ i ∈ s, f i) x t = ∏ i ∈ s, circleValue (f i) x t := by
  simp [circleValue, Polynomial.map_prod, Polynomial.eval_prod]

@[simp] lemma pchar_one (x t : ℝ) : pchar 1 x t = 1 := by simp [pchar, circleValue_one]

/-- The characteristic function of a product is the product of the characteristic functions. -/
lemma pchar_mul (x t : ℝ) : pchar (P * Q) x t = pchar P x t * pchar Q x t := by
  simp only [pchar, circleValue_mul, eval_mul, Complex.ofReal_mul]
  rw [mul_div_mul_comm]

lemma pchar_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x t : ℝ) :
    pchar (∏ i ∈ s, f i) x t = ∏ i ∈ s, pchar (f i) x t := by
  simp only [pchar, circleValue_prod, eval_prod, Complex.ofReal_prod]
  rw [Finset.prod_div_distrib]

lemma pchar_pow (r : ℕ) (x t : ℝ) : pchar (P ^ r) x t = pchar P x t ^ r := by
  simpa using pchar_prod (Finset.range r) (fun _ => P) x t

/-- The mean of a product is the sum of the means. -/
lemma pmean_mul (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    pmean (P * Q) x = pmean P x + pmean Q x := by
  simp only [pmean, derivative_mul, eval_mul, eval_add]
  field_simp

/-- The variance of a product is the sum of the variances. -/
lemma pvar_mul (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    pvar (P * Q) x = pvar P x + pvar Q x := by
  simp only [pvar, pmean, derivative_mul, derivative_add, eval_mul, eval_add]
  field_simp
  ring

/-- The third central moment of a product is the sum of the third central moments. -/
lemma pthird_mul (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    pthird (P * Q) x = pthird P x + pthird Q x := by
  simp only [pthird, pmean, derivative_mul, derivative_add, eval_mul, eval_add]
  field_simp
  ring

lemma pmean_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).eval x ≠ 0) :
    pmean (∏ i ∈ s, f i) x = ∑ i ∈ s, pmean (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pmean_mul _ _ (hf a (mem_insert_self a s)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)

lemma pvar_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).eval x ≠ 0) :
    pvar (∏ i ∈ s, f i) x = ∑ i ∈ s, pvar (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pvar_mul _ _ (hf a (mem_insert_self a s)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)

lemma pthird_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).eval x ≠ 0) :
    pthird (∏ i ∈ s, f i) x = ∑ i ∈ s, pthird (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pthird_mul _ _ (hf a (mem_insert_self a s)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi)

lemma pvar_pow (r : ℕ) (hP : P.eval x ≠ 0) : pvar (P ^ r) x = r * pvar P x := by
  simpa using pvar_prod (Finset.range r) (fun _ => P) fun _ _ => hP

lemma pthird_pow (r : ℕ) (hP : P.eval x ≠ 0) : pthird (P ^ r) x = r * pthird P x := by
  simpa using pthird_prod (Finset.range r) (fun _ => P) fun _ _ => hP

/-! ### General polynomials: derivatives in `log x` -/

/-- The variance is the derivative of the mean in `log x`: `x μ'(x) = V(x)`. -/
lemma hasDerivAt_pmean (hx : x ≠ 0) (hP : P.eval x ≠ 0) :
    HasDerivAt (fun y => pmean P y) (pvar P x / x) x := by
  have h1 : HasDerivAt (fun y => y * (derivative P).eval y)
      (1 * (derivative P).eval x + x * (derivative (derivative P)).eval x) x :=
    (hasDerivAt_id x).mul ((derivative P).hasDerivAt x)
  have h2 := h1.div (P.hasDerivAt x) hP
  have h3 : pvar P x / x
      = ((1 * (derivative P).eval x + x * (derivative (derivative P)).eval x) * P.eval x
          - x * (derivative P).eval x * (derivative P).eval x) / P.eval x ^ 2 := by
    simp only [pvar, pmean]
    field_simp
    ring
  rw [h3]
  exact h2

/-- The third central moment is the derivative of the variance in `log x`:
`x V'(x) = κ₃(x)`. -/
lemma hasDerivAt_pvar (hx : x ≠ 0) (hP : P.eval x ≠ 0) :
    HasDerivAt (fun y => pvar P y) (pthird P x / x) x := by
  have h1 : HasDerivAt (fun y => y ^ 2 * (derivative (derivative P)).eval y)
      (2 * x * (derivative (derivative P)).eval x
        + x ^ 2 * (derivative (derivative (derivative P))).eval x) x := by
    have := (hasDerivAt_pow 2 x).mul ((derivative (derivative P)).hasDerivAt x)
    convert this using 1
    simp
  have h2 := ((h1.div (P.hasDerivAt x) hP).add (hasDerivAt_pmean P hx hP)).sub
    ((hasDerivAt_pmean P hx hP).pow 2)
  have h3 : pthird P x / x
      = ((2 * x * (derivative (derivative P)).eval x
            + x ^ 2 * (derivative (derivative (derivative P))).eval x) * P.eval x
          - x ^ 2 * (derivative (derivative P)).eval x * (derivative P).eval x) / P.eval x ^ 2
        + pvar P x / x - 2 * pmean P x * (pvar P x / x) := by
    simp only [pthird, pvar, pmean]
    field_simp
    ring
  rw [h3]
  convert h2 using 1
  · rfl
  · norm_num

lemma continuousAt_pmean (hP : P.eval x ≠ 0) : ContinuousAt (fun y => pmean P y) x := by
  unfold pmean
  exact (continuousAt_id.mul (derivative P).continuous.continuousAt).div
    P.continuous.continuousAt hP

lemma continuousAt_pvar (hP : P.eval x ≠ 0) : ContinuousAt (fun y => pvar P y) x := by
  unfold pvar
  exact ((((continuousAt_id.pow 2).mul (derivative (derivative P)).continuous.continuousAt).div
    P.continuous.continuousAt hP).add (continuousAt_pmean P hP)).sub
      ((continuousAt_pmean P hP).pow 2)

end General

/-! ### General polynomials: the moments of the law `pprob P x` -/

section Moments

/-- The operator `θ = X d/dX`. -/
private noncomputable def theta (Q : ℝ[X]) : ℝ[X] := X * derivative Q

private lemma coeff_theta (Q : ℝ[X]) (j : ℕ) : (theta Q).coeff j = j * Q.coeff j := by
  unfold theta
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

private lemma coeff_theta_iter (P : ℝ[X]) (k j : ℕ) :
    ((theta^[k]) P).coeff j = (j : ℝ) ^ k * P.coeff j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_theta, ih]
    ring

/-- The raw moments: `∑_j j^k p_j = (θ^k P)(x) / P(x)`. -/
private lemma sum_pow_mul_pprob (P : ℝ[X]) (x : ℝ) (k : ℕ) :
    ∑ j ∈ range (P.natDegree + 1), (j : ℝ) ^ k * pprob P x j
      = ((theta^[k]) P).eval x / P.eval x := by
  have hdeg : ((theta^[k]) P).natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
    rw [coeff_theta_iter, coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  rw [eval_eq_sum_range' hdeg, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_theta_iter, pprob]
  ring

variable (P : ℝ[X]) {x : ℝ}

/-- The numbers `pprob P x j` sum to one. -/
lemma sum_pprob (hP : P.eval x ≠ 0) : ∑ j ∈ range (P.natDegree + 1), pprob P x j = 1 := by
  have h := sum_pow_mul_pprob P x 0
  simp only [pow_zero, one_mul, Function.iterate_zero, id_eq] at h
  rw [h, div_self hP]

/-- `pmean P x` is the mean of the law `pprob P x`. -/
lemma pmean_eq_sum (x : ℝ) :
    pmean P x = ∑ j ∈ range (P.natDegree + 1), (j : ℝ) * pprob P x j := by
  have h := sum_pow_mul_pprob P x 1
  simp only [pow_one, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq] at h
  rw [h, pmean, theta, eval_mul, eval_X]

/-- The second moment of the law `pprob P x`. -/
lemma sum_sq_mul_pprob (hP : P.eval x ≠ 0) :
    ∑ j ∈ range (P.natDegree + 1), (j : ℝ) ^ 2 * pprob P x j
      = x ^ 2 * (derivative (derivative P)).eval x / P.eval x + pmean P x := by
  have h := sum_pow_mul_pprob P x 2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h
  rw [h, pmean]
  simp only [theta, derivative_mul, derivative_X, one_mul, eval_mul, eval_X, eval_add]
  field_simp
  ring

/-- The third moment of the law `pprob P x`. -/
lemma sum_cube_mul_pprob (hP : P.eval x ≠ 0) :
    ∑ j ∈ range (P.natDegree + 1), (j : ℝ) ^ 3 * pprob P x j
      = x ^ 3 * (derivative (derivative (derivative P))).eval x / P.eval x
        + 3 * (x ^ 2 * (derivative (derivative P)).eval x / P.eval x) + pmean P x := by
  have h := sum_pow_mul_pprob P x 3
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h
  rw [h, pmean]
  simp only [theta, derivative_mul, derivative_add, derivative_X, one_mul, eval_mul, eval_X,
    eval_add]
  field_simp
  ring

/-- `pvar P x` is the variance of the law `pprob P x`. -/
lemma pvar_eq_sum (hP : P.eval x ≠ 0) :
    pvar P x = ∑ j ∈ range (P.natDegree + 1), ((j : ℝ) - pmean P x) ^ 2 * pprob P x j := by
  have h : ∀ j ∈ range (P.natDegree + 1), ((j : ℝ) - pmean P x) ^ 2 * pprob P x j
      = (j : ℝ) ^ 2 * pprob P x j - 2 * pmean P x * ((j : ℝ) * pprob P x j)
        + pmean P x ^ 2 * pprob P x j := fun j _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_sq_mul_pprob P hP, ← pmean_eq_sum, sum_pprob P hP, pvar]
  ring

/-- `pthird P x` is the third central moment of the law `pprob P x`. -/
lemma pthird_eq_sum (hP : P.eval x ≠ 0) :
    pthird P x = ∑ j ∈ range (P.natDegree + 1), ((j : ℝ) - pmean P x) ^ 3 * pprob P x j := by
  have h : ∀ j ∈ range (P.natDegree + 1), ((j : ℝ) - pmean P x) ^ 3 * pprob P x j
      = (j : ℝ) ^ 3 * pprob P x j - 3 * pmean P x * ((j : ℝ) ^ 2 * pprob P x j)
        + 3 * pmean P x ^ 2 * ((j : ℝ) * pprob P x j) - pmean P x ^ 3 * pprob P x j :=
    fun j _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_cube_mul_pprob P hP, sum_sq_mul_pprob P hP, ← pmean_eq_sum, sum_pprob P hP, pthird]
  ring

end Moments

/-! ### One factor `1 + λ X` -/

section Linear

/-- The success probability `λ x / (1 + λ x)` of the trial attached to the factor `1 + λ X` at
activity `x`. -/
noncomputable def prob (l x : ℝ) : ℝ := l * x / (1 + l * x)

variable {l x : ℝ}

@[simp] lemma prob_zero_left (x : ℝ) : prob 0 x = 0 := by simp [prob]

@[simp] lemma prob_zero_right (l : ℝ) : prob l 0 = 0 := by simp [prob]

lemma one_add_pos (hl : 0 ≤ l) (hx : 0 ≤ x) : 0 < 1 + l * x := by positivity

lemma prob_nonneg (hl : 0 ≤ l) (hx : 0 ≤ x) : 0 ≤ prob l x :=
  div_nonneg (mul_nonneg hl hx) (one_add_pos hl hx).le

lemma prob_pos (hl : 0 < l) (hx : 0 < x) : 0 < prob l x :=
  div_pos (mul_pos hl hx) (one_add_pos hl.le hx.le)

lemma one_sub_prob (hl : 0 ≤ l) (hx : 0 ≤ x) : 1 - prob l x = 1 / (1 + l * x) := by
  have := (one_add_pos hl hx).ne'
  unfold prob
  field_simp
  ring

lemma prob_lt_one (hl : 0 ≤ l) (hx : 0 ≤ x) : prob l x < 1 := by
  have h1 := one_sub_prob hl hx
  have h2 : 0 < 1 / (1 + l * x) := one_div_pos.mpr (one_add_pos hl hx)
  linarith

lemma prob_le_one (hl : 0 ≤ l) (hx : 0 ≤ x) : prob l x ≤ 1 := (prob_lt_one hl hx).le

/-- `p (1 - p) = λ x / (1 + λ x)²`. -/
lemma prob_mul_one_sub (hl : 0 ≤ l) (hx : 0 ≤ x) :
    prob l x * (1 - prob l x) = l * x / (1 + l * x) ^ 2 := by
  rw [one_sub_prob hl hx]
  have := (one_add_pos hl hx).ne'
  unfold prob
  field_simp

lemma prob_monotoneOn (hl : 0 ≤ l) : MonotoneOn (prob l) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have h1 := one_sub_prob hl hx0
  have h2 := one_sub_prob hl hy0
  have h3 : 1 / (1 + l * y) ≤ 1 / (1 + l * x) :=
    one_div_le_one_div_of_le (one_add_pos hl hx0) (by nlinarith)
  linarith

lemma prob_strictMonoOn (hl : 0 < l) : StrictMonoOn (prob l) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have h1 := one_sub_prob hl.le hx0
  have h2 := one_sub_prob hl.le hy0
  have h3 : 1 / (1 + l * y) < 1 / (1 + l * x) :=
    one_div_lt_one_div_of_lt (one_add_pos hl.le hx0) (by nlinarith)
  linarith

lemma tendsto_prob_atTop (hl : 0 < l) : Tendsto (prob l) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 + l * x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hl)
  have h2 : Tendsto (fun x : ℝ => 1 - 1 / (1 + l * x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.div_atTop h1))
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [← one_sub_prob hl.le hx]
  ring

lemma eval_linear (l x : ℝ) : (1 + C l * X : ℝ[X]).eval x = 1 + l * x := by simp

lemma pmean_linear (l x : ℝ) : pmean (1 + C l * X) x = prob l x := by
  simp only [pmean, prob, eval_linear, derivative_add, derivative_one, derivative_mul,
    derivative_C, derivative_X, zero_mul, zero_add, mul_one, eval_C]
  ring

lemma pvar_linear (l x : ℝ) : pvar (1 + C l * X) x = prob l x * (1 - prob l x) := by
  rw [pvar, pmean_linear]
  simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one, eval_zero, mul_zero, zero_div]
  ring

lemma pthird_linear (l x : ℝ) :
    pthird (1 + C l * X) x = prob l x * (1 - prob l x) * (1 - 2 * prob l x) := by
  rw [pthird, pmean_linear]
  simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one, eval_zero, mul_zero, zero_div, derivative_zero]
  ring

/-- The characteristic function of one trial: `1 - p + p e^{it}`. -/
lemma pchar_linear (h : 1 + l * x ≠ 0) (t : ℝ) :
    pchar (1 + C l * X) x t
      = 1 - (prob l x : ℂ) + (prob l x : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
  have hc : (1 + (l : ℂ) * (x : ℂ)) ≠ 0 := by exact_mod_cast h
  have hcv : circleValue (1 + C l * X) x t
      = 1 + (l : ℂ) * ((x : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
    simp [circleValue]
  rw [pchar, hcv, eval_linear, prob]
  push_cast
  field_simp
  ring

/-- `|1 - p + p e^{it}|² = 1 - 4 p (1 - p) sin²(t/2)`. -/
lemma norm_sq_trial (p t : ℝ) :
    ‖1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2
      = 1 - 4 * (p * (1 - p)) * Real.sin (t / 2) ^ 2 := by
  have h1 : 1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      = ((1 - p + p * Real.cos t : ℝ) : ℂ) + ((p * Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h2 := Real.sin_sq_eq_half_sub (t / 2)
  have h3 : 2 * (t / 2) = t := by ring
  rw [h3] at h2
  rw [h2]
  linear_combination p ^ 2 * Real.sin_sq_add_cos_sq t

/-- `|1 - p + p e^{it}| ≤ exp(-2 p (1 - p) sin²(t/2))`. -/
lemma norm_trial_le (p t : ℝ) :
    ‖1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖
      ≤ Real.exp (-2 * (p * (1 - p)) * Real.sin (t / 2) ^ 2) := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero, norm_sq_trial,
    ← Real.exp_nat_mul]
  have h := Real.add_one_le_exp (-(4 * (p * (1 - p)) * Real.sin (t / 2) ^ 2))
  have h2 : ((2 : ℕ) : ℝ) * (-2 * (p * (1 - p)) * Real.sin (t / 2) ^ 2)
      = -(4 * (p * (1 - p)) * Real.sin (t / 2) ^ 2) := by
    push_cast
    ring
  rw [h2]
  linarith

/-- Jordan's inequality in the form used in (C.3): `t²/π² ≤ sin²(t/2)` for `|t| ≤ π`. -/
lemma sq_div_pi_sq_le_sin_sq {t : ℝ} (ht : |t| ≤ π) :
    t ^ 2 / π ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
  have h1 : 2 / π * (|t| / 2) ≤ Real.sin (|t| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h2 : Real.sin (t / 2) ^ 2 = Real.sin (|t| / 2) ^ 2 := by
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, neg_sq]
  have h3 : t ^ 2 / π ^ 2 = (2 / π * (|t| / 2)) ^ 2 := by
    have := Real.pi_pos.ne'
    rw [← sq_abs t]
    field_simp
  rw [h2, h3]
  exact pow_le_pow_left₀ (by positivity) h1 2

end Linear

/-! ### Products of factors `1 + λ_i X` with `λ_i ≥ 0` -/

section Product

variable {ι : Type*} (s : Finset ι) (l : ι → ℝ) {x : ℝ}

lemma eval_prod_linear (x : ℝ) :
    (∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval x = ∏ i ∈ s, (1 + l i * x) := by
  rw [eval_prod]
  exact Finset.prod_congr rfl fun i _ => eval_linear _ _

variable {s l}

lemma eval_prod_linear_pos (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    0 < (∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval x := by
  rw [eval_prod_linear]
  exact Finset.prod_pos fun i hi => one_add_pos (hl i hi) hx

private lemma eval_factor_ne (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    ∀ i ∈ s, (1 + C (l i) * X : ℝ[X]).eval x ≠ 0 := fun i hi => by
  rw [eval_linear]
  exact (one_add_pos (hl i hi) hx).ne'

/-- The mean is the sum of the success probabilities. -/
lemma pmean_prod_linear (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    pmean (∏ i ∈ s, (1 + C (l i) * X)) x = ∑ i ∈ s, prob (l i) x := by
  rw [pmean_prod _ _ (eval_factor_ne hl hx)]
  exact Finset.sum_congr rfl fun i _ => pmean_linear _ _

/-- The variance is the sum of the variances `p_i (1 - p_i)` of the trials. -/
lemma pvar_prod_linear (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    pvar (∏ i ∈ s, (1 + C (l i) * X)) x = ∑ i ∈ s, prob (l i) x * (1 - prob (l i) x) := by
  rw [pvar_prod _ _ (eval_factor_ne hl hx)]
  exact Finset.sum_congr rfl fun i _ => pvar_linear _ _

/-- The third central moment is the sum of the third central moments
`p_i (1 - p_i) (1 - 2 p_i)` of the trials. -/
lemma pthird_prod_linear (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    pthird (∏ i ∈ s, (1 + C (l i) * X)) x
      = ∑ i ∈ s, prob (l i) x * (1 - prob (l i) x) * (1 - 2 * prob (l i) x) := by
  rw [pthird_prod _ _ (eval_factor_ne hl hx)]
  exact Finset.sum_congr rfl fun i _ => pthird_linear _ _

/-- The characteristic function is the product of the characteristic functions
`1 - p_i + p_i e^{it}` of the trials. -/
lemma pchar_prod_linear (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) (t : ℝ) :
    pchar (∏ i ∈ s, (1 + C (l i) * X)) x t
      = ∏ i ∈ s, (1 - (prob (l i) x : ℂ)
          + (prob (l i) x : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
  rw [pchar_prod]
  exact Finset.prod_congr rfl fun i hi => pchar_linear (one_add_pos (hl i hi) hx).ne' t

lemma pmean_nonneg (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    0 ≤ pmean (∏ i ∈ s, (1 + C (l i) * X)) x := by
  rw [pmean_prod_linear hl hx]
  exact Finset.sum_nonneg fun i hi => prob_nonneg (hl i hi) hx

lemma pmean_le_card (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    pmean (∏ i ∈ s, (1 + C (l i) * X)) x ≤ #s := by
  rw [pmean_prod_linear hl hx]
  calc ∑ i ∈ s, prob (l i) x ≤ ∑ _i ∈ s, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => prob_le_one (hl i hi) hx
    _ = #s := by simp

lemma pvar_nonneg (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    0 ≤ pvar (∏ i ∈ s, (1 + C (l i) * X)) x := by
  rw [pvar_prod_linear hl hx]
  exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (prob_nonneg (hl i hi) hx) (sub_nonneg.mpr (prob_le_one (hl i hi) hx))

/-- `V ≤ μ`. -/
lemma pvar_le_pmean (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    pvar (∏ i ∈ s, (1 + C (l i) * X)) x ≤ pmean (∏ i ∈ s, (1 + C (l i) * X)) x := by
  rw [pvar_prod_linear hl hx, pmean_prod_linear hl hx]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 := prob_nonneg (hl i hi) hx
  nlinarith

/-- `V ≤ n - μ`, with `n` the number of factors. -/
lemma pvar_le_card_sub_pmean (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    pvar (∏ i ∈ s, (1 + C (l i) * X)) x ≤ #s - pmean (∏ i ∈ s, (1 + C (l i) * X)) x := by
  rw [pvar_prod_linear hl hx, pmean_prod_linear hl hx]
  have h : (#s : ℝ) - ∑ i ∈ s, prob (l i) x = ∑ i ∈ s, (1 - prob (l i) x) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [h]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 := prob_le_one (hl i hi) hx
  nlinarith

lemma pvar_pos (hl : ∀ i ∈ s, 0 ≤ l i) (h : ∃ i ∈ s, 0 < l i) (hx : 0 < x) :
    0 < pvar (∏ i ∈ s, (1 + C (l i) * X)) x := by
  rw [pvar_prod_linear hl hx.le]
  obtain ⟨i, hi, hli⟩ := h
  exact Finset.sum_pos' (fun j hj =>
    mul_nonneg (prob_nonneg (hl j hj) hx.le) (sub_nonneg.mpr (prob_le_one (hl j hj) hx.le)))
    ⟨i, hi, mul_pos (prob_pos hli hx) (sub_pos.mpr (prob_lt_one hli.le hx.le))⟩

/-- The third central moment is at most the variance in absolute value
(`proof.md`, line 299). -/
lemma abs_pthird_le_pvar (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) :
    |pthird (∏ i ∈ s, (1 + C (l i) * X)) x| ≤ pvar (∏ i ∈ s, (1 + C (l i) * X)) x := by
  rw [pthird_prod_linear hl hx, pvar_prod_linear hl hx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have h0 := prob_nonneg (hl i hi) hx
  have h1 := prob_le_one (hl i hi) hx
  have hv : 0 ≤ prob (l i) x * (1 - prob (l i) x) := mul_nonneg h0 (by linarith)
  rw [abs_mul, abs_of_nonneg hv]
  have h2 : |1 - 2 * prob (l i) x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_of_le_one_right hv h2

/-- Equation (C.3) (`proof.md`, lines 301–304): `|φ(x, t)| ≤ exp(-2 V sin²(t/2))`. -/
lemma norm_pchar_prod_linear_le (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 ≤ x) (t : ℝ) :
    ‖pchar (∏ i ∈ s, (1 + C (l i) * X)) x t‖
      ≤ Real.exp (-2 * pvar (∏ i ∈ s, (1 + C (l i) * X)) x * Real.sin (t / 2) ^ 2) := by
  rw [pchar_prod_linear hl hx, pvar_prod_linear hl hx, norm_prod]
  have h : -2 * (∑ i ∈ s, prob (l i) x * (1 - prob (l i) x)) * Real.sin (t / 2) ^ 2
      = ∑ i ∈ s, -2 * (prob (l i) x * (1 - prob (l i) x)) * Real.sin (t / 2) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [h, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => norm_trial_le _ _

/-- The mean is nondecreasing in the activity. -/
lemma monotoneOn_pmean (hl : ∀ i ∈ s, 0 ≤ l i) :
    MonotoneOn (fun x => pmean (∏ i ∈ s, (1 + C (l i) * X)) x) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only
  rw [pmean_prod_linear hl hx, pmean_prod_linear hl hy]
  exact Finset.sum_le_sum fun i hi => prob_monotoneOn (hl i hi) hx hy hxy

/-- The mean is strictly increasing in the activity if some `λ_i` is positive. -/
lemma strictMonoOn_pmean (hl : ∀ i ∈ s, 0 ≤ l i) (h : ∃ i ∈ s, 0 < l i) :
    StrictMonoOn (fun x => pmean (∏ i ∈ s, (1 + C (l i) * X)) x) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only
  rw [pmean_prod_linear hl hx, pmean_prod_linear hl hy]
  obtain ⟨i, hi, hli⟩ := h
  exact Finset.sum_lt_sum (fun j hj => prob_monotoneOn (hl j hj) hx hy hxy.le)
    ⟨i, hi, prob_strictMonoOn hli hx hy hxy⟩

lemma continuousOn_pmean (hl : ∀ i ∈ s, 0 ≤ l i) :
    ContinuousOn (fun x => pmean (∏ i ∈ s, (1 + C (l i) * X)) x) (Set.Ici 0) := fun _ hx =>
  (continuousAt_pmean _ (eval_prod_linear_pos hl hx).ne').continuousWithinAt

lemma continuousOn_pvar (hl : ∀ i ∈ s, 0 ≤ l i) :
    ContinuousOn (fun x => pvar (∏ i ∈ s, (1 + C (l i) * X)) x) (Set.Ici 0) := fun _ hx =>
  (continuousAt_pvar _ (eval_prod_linear_pos hl hx).ne').continuousWithinAt

/-- The mean tends to `0` as the activity tends to `0`. -/
lemma tendsto_pmean_zero (hl : ∀ i ∈ s, 0 ≤ l i) :
    Tendsto (fun x => pmean (∏ i ∈ s, (1 + C (l i) * X)) x) (𝓝[>] 0) (𝓝 0) := by
  have h := continuousAt_pmean (∏ i ∈ s, (1 + C (l i) * X))
    (eval_prod_linear_pos hl (le_refl (0 : ℝ))).ne'
  have h' : Tendsto (fun x => pmean (∏ i ∈ s, (1 + C (l i) * X)) x) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using h
  exact tendsto_nhdsWithin_of_tendsto_nhds h'

/-- The mean tends to the number of positive `λ_i` as the activity tends to infinity. -/
lemma tendsto_pmean_atTop (hl : ∀ i ∈ s, 0 ≤ l i) :
    Tendsto (fun x => pmean (∏ i ∈ s, (1 + C (l i) * X)) x) atTop
      (𝓝 (#(s.filter fun i => 0 < l i) : ℝ)) := by
  have h1 : Tendsto (fun x => ∑ i ∈ s, prob (l i) x) atTop
      (𝓝 (∑ i ∈ s, if 0 < l i then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    split_ifs with h
    · exact tendsto_prob_atTop h
    · have h0 : l i = 0 := le_antisymm (not_lt.mp h) (hl i hi)
      have h1 : prob (l i) = fun _ => (0 : ℝ) := by
        funext x
        rw [h0, prob_zero_left]
      rw [h1]
      exact tendsto_const_nhds
  have h2 : (∑ i ∈ s, if 0 < l i then (1 : ℝ) else 0)
      = (#(s.filter fun i => 0 < l i) : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [pmean_prod_linear hl hx]

/-- `x μ'(x) = V(x)` for a product of factors `1 + λ_i X`. -/
lemma hasDerivAt_pmean_prod_linear (hl : ∀ i ∈ s, 0 ≤ l i) (hx : 0 < x) :
    HasDerivAt (fun y => pmean (∏ i ∈ s, (1 + C (l i) * X)) y)
      (pvar (∏ i ∈ s, (1 + C (l i) * X)) x / x) x :=
  hasDerivAt_pmean _ hx.ne' (eval_prod_linear_pos hl hx.le).ne'

/-- The coefficient of `X^n` in a product of `n` factors `1 + λ_i X` is `∏ λ_i`. -/
lemma coeff_card_prod_linear (s : Finset ι) (l : ι → ℝ) :
    (∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).coeff #s = ∏ i ∈ s, l i := by
  have h := coeff_prod_of_natDegree_le (s := s) (fun i => (1 + C (l i) * X : ℝ[X])) 1
    fun i _ => (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  rw [mul_one] at h
  rw [h]
  exact Finset.prod_congr rfl fun i _ => by simp [coeff_one]

end Product

/-! ### Polynomials with a factorization -/

/-- `P` is a product of `n` factors `1 + λ_i X` with `λ_i ≥ 0`: the law with weights
`[z^j]P · x^j` is that of a sum of `n` independent Bernoulli trials. -/
def Factored (P : ℝ[X]) (n : ℕ) : Prop :=
  ∃ l : Fin n → ℝ, (∀ i, 0 ≤ l i) ∧ P = ∏ i : Fin n, (1 + C (l i) * X)

/-- `P` is a product of `n` factors `1 + λ_i X` with `λ_i > 0`. -/
def PosFactored (P : ℝ[X]) (n : ℕ) : Prop :=
  ∃ l : Fin n → ℝ, (∀ i, 0 < l i) ∧ P = ∏ i : Fin n, (1 + C (l i) * X)

lemma PosFactored.factored {P : ℝ[X]} {n : ℕ} (h : PosFactored P n) : Factored P n := by
  obtain ⟨l, hl, hP⟩ := h
  exact ⟨l, fun i => (hl i).le, hP⟩

/-- A product of `n` factors `1 + λ_i X`, `λ_i ≥ 0`, whose coefficient of `X^n` is not zero has
all `λ_i` positive. -/
lemma pos_of_coeff_ne_zero {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 ≤ l i)
    (h : (∏ i : Fin n, (1 + C (l i) * X : ℝ[X])).coeff n ≠ 0) (i : Fin n) : 0 < l i := by
  have hp := coeff_card_prod_linear (Finset.univ : Finset (Fin n)) l
  rw [Finset.card_univ, Fintype.card_fin] at hp
  refine lt_of_le_of_ne (hl i) fun h0 => h ?_
  rw [hp]
  exact Finset.prod_eq_zero (mem_univ i) h0.symm

namespace Factored

variable {P : ℝ[X]} {n : ℕ} {x : ℝ}

lemma eval_pos (h : Factored P n) (hx : 0 ≤ x) : 0 < P.eval x := by
  obtain ⟨l, hl, rfl⟩ := h
  exact eval_prod_linear_pos (fun i _ => hl i) hx

lemma pmean_nonneg (h : Factored P n) (hx : 0 ≤ x) : 0 ≤ pmean P x := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.pmean_nonneg (fun i _ => hl i) hx

lemma pmean_le (h : Factored P n) (hx : 0 ≤ x) : pmean P x ≤ n := by
  obtain ⟨l, hl, rfl⟩ := h
  simpa using Bernoulli.pmean_le_card (s := Finset.univ) (fun i _ => hl i) hx

lemma pvar_nonneg (h : Factored P n) (hx : 0 ≤ x) : 0 ≤ pvar P x := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.pvar_nonneg (fun i _ => hl i) hx

/-- `V ≤ μ`. -/
lemma pvar_le_pmean (h : Factored P n) (hx : 0 ≤ x) : pvar P x ≤ pmean P x := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.pvar_le_pmean (fun i _ => hl i) hx

/-- `V ≤ n - μ`. -/
lemma pvar_le_sub (h : Factored P n) (hx : 0 ≤ x) : pvar P x ≤ n - pmean P x := by
  obtain ⟨l, hl, rfl⟩ := h
  simpa using Bernoulli.pvar_le_card_sub_pmean (s := Finset.univ) (fun i _ => hl i) hx

/-- `|κ₃| ≤ V`. -/
lemma abs_pthird_le_pvar (h : Factored P n) (hx : 0 ≤ x) : |pthird P x| ≤ pvar P x := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.abs_pthird_le_pvar (fun i _ => hl i) hx

/-- Equation (C.3): `|φ(x, t)| ≤ exp(-2 V sin²(t/2))`. -/
lemma norm_pchar_le (h : Factored P n) (hx : 0 ≤ x) (t : ℝ) :
    ‖pchar P x t‖ ≤ Real.exp (-2 * pvar P x * Real.sin (t / 2) ^ 2) := by
  obtain ⟨l, hl, rfl⟩ := h
  exact norm_pchar_prod_linear_le (fun i _ => hl i) hx t

/-- Equation (C.3), second form: `|φ(x, t)| ≤ exp(-2 V t²/π²)` for `|t| ≤ π`. -/
lemma norm_pchar_le_gauss (h : Factored P n) (hx : 0 ≤ x) {t : ℝ} (ht : |t| ≤ π) :
    ‖pchar P x t‖ ≤ Real.exp (-2 * pvar P x * t ^ 2 / π ^ 2) := by
  refine (h.norm_pchar_le hx t).trans (Real.exp_le_exp.mpr ?_)
  have h1 := sq_div_pi_sq_le_sin_sq ht
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (h.pvar_nonneg hx))
  have h3 : -2 * pvar P x * t ^ 2 / π ^ 2 = -(2 * pvar P x * (t ^ 2 / π ^ 2)) := by ring
  rw [h3]
  linarith

/-- `x μ'(x) = V(x)`. -/
lemma hasDerivAt_pmean (h : Factored P n) (hx : 0 < x) :
    HasDerivAt (fun y => pmean P y) (pvar P x / x) x :=
  Bernoulli.hasDerivAt_pmean P hx.ne' (h.eval_pos hx.le).ne'

/-- `x V'(x) = κ₃(x)`. -/
lemma hasDerivAt_pvar (h : Factored P n) (hx : 0 < x) :
    HasDerivAt (fun y => pvar P y) (pthird P x / x) x :=
  Bernoulli.hasDerivAt_pvar P hx.ne' (h.eval_pos hx.le).ne'

lemma monotoneOn_pmean (h : Factored P n) : MonotoneOn (fun x => pmean P x) (Set.Ici 0) := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.monotoneOn_pmean fun i _ => hl i

lemma continuousOn_pmean (h : Factored P n) :
    ContinuousOn (fun x => pmean P x) (Set.Ici 0) := fun _ hx =>
  (continuousAt_pmean _ (h.eval_pos hx).ne').continuousWithinAt

lemma continuousOn_pvar (h : Factored P n) :
    ContinuousOn (fun x => pvar P x) (Set.Ici 0) := fun _ hx =>
  (continuousAt_pvar _ (h.eval_pos hx).ne').continuousWithinAt

/-- The mean tends to `0` as the activity tends to `0`. -/
lemma tendsto_pmean_zero (h : Factored P n) :
    Tendsto (fun x => pmean P x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.tendsto_pmean_zero fun i _ => hl i

end Factored

namespace PosFactored

variable {P : ℝ[X]} {n : ℕ} {x : ℝ}

/-- The mean is strictly increasing in the activity. -/
lemma strictMonoOn_pmean (h : PosFactored P n) (hn : 0 < n) :
    StrictMonoOn (fun x => pmean P x) (Set.Ici 0) := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.strictMonoOn_pmean (fun i _ => (hl i).le) ⟨⟨0, hn⟩, mem_univ _, hl _⟩

/-- The mean tends to the number `n` of factors as the activity tends to infinity. -/
lemma tendsto_pmean_atTop (h : PosFactored P n) :
    Tendsto (fun x => pmean P x) atTop (𝓝 (n : ℝ)) := by
  obtain ⟨l, hl, rfl⟩ := h
  have h1 := Bernoulli.tendsto_pmean_atTop (s := Finset.univ) (l := l) fun i _ => (hl i).le
  have h2 : (Finset.univ.filter fun i => 0 < l i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hl i
  rwa [h2, Finset.card_univ, Fintype.card_fin] at h1

lemma pvar_pos (h : PosFactored P n) (hn : 0 < n) (hx : 0 < x) : 0 < pvar P x := by
  obtain ⟨l, hl, rfl⟩ := h
  exact Bernoulli.pvar_pos (fun i _ => (hl i).le) ⟨⟨0, hn⟩, mem_univ _, hl _⟩ hx

lemma pmean_pos (h : PosFactored P n) (hn : 0 < n) (hx : 0 < x) : 0 < pmean P x :=
  lt_of_lt_of_le (h.pvar_pos hn hx) (h.factored.pvar_le_pmean hx.le)

lemma pmean_lt (h : PosFactored P n) (hn : 0 < n) (hx : 0 < x) : pmean P x < n := by
  have h1 := h.pvar_pos hn hx
  have h2 := h.factored.pvar_le_sub hx.le
  linarith

end PosFactored

end Bernoulli

/-! ### The matching polynomials -/

open _root_.UpperMatching.Bernoulli

/-- The factorization of `F_G` (Lemma 3.2): `F_G = ∏_{i < N} (1 + λ_i X)` with
`0 ≤ λ_i ≤ d²`. -/
theorem Inst.exists_factor_FG (Γ : Inst) :
    ∃ l : Fin Γ.N → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ (Γ.d : ℝ) ^ 2) ∧
      Γ.FG = ∏ i : Fin Γ.N, (1 + C (l i) * X) :=
  matchPoly_factor Γ.G Γ.d Γ.r Γ.hreg Γ.hV

/-- The factorization of the block polynomial: `b = ∏_{i < d} (1 + λ_i X)` with
`0 < λ_i ≤ d²`.  All `λ_i` are positive because `b` has degree exactly `d`. -/
theorem exists_factor_blockR (d : ℕ) :
    ∃ l : Fin d → ℝ, (∀ i, 0 < l i ∧ l i ≤ (d : ℝ) ^ 2) ∧
      blockR d = ∏ i : Fin d, (1 + C (l i) * X) := by
  have key : ∀ n : ℕ, n = d →
      (∃ l : Fin n → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ (d : ℝ) ^ 2) ∧
        blockR d = ∏ i : Fin n, (1 + C (l i) * X)) →
      ∃ l : Fin d → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ (d : ℝ) ^ 2) ∧
        blockR d = ∏ i : Fin d, (1 + C (l i) * X) := by
    rintro n rfl h
    exact h
  obtain ⟨l, hl, h⟩ := key (d * 1) (Nat.mul_one d) (by
    have h := matchPoly_factor (blockGraph d 1) d 1 (blockGraph_isRegular d 1)
      (card_blockGraph_vertices d 1)
    rwa [matchPoly_blockGraph, pow_one] at h)
  refine ⟨l, fun i => ⟨pos_of_coeff_ne_zero (fun j => (hl j).1) ?_ i, (hl i).2⟩, h⟩
  rw [← h, blockR, coeff_map, blockPoly_coeff, Nat.choose_self]
  simp [Nat.factorial_ne_zero]

/-- The factorization of `F_H = b^r`: `F_H = ∏_{i < N} (1 + λ_i X)` with `0 < λ_i ≤ d²`.
All `λ_i` are positive because `F_H` has degree exactly `N`. -/
theorem Inst.exists_factor_FH (Γ : Inst) :
    ∃ l : Fin Γ.N → ℝ, (∀ i, 0 < l i ∧ l i ≤ (Γ.d : ℝ) ^ 2) ∧
      Γ.FH = ∏ i : Fin Γ.N, (1 + C (l i) * X) := by
  obtain ⟨l, hl, h⟩ := matchPoly_factor (blockGraph Γ.d Γ.r) Γ.d Γ.r
    (blockGraph_isRegular Γ.d Γ.r) (card_blockGraph_vertices Γ.d Γ.r)
  rw [← Γ.FH_eq_matchPoly] at h
  refine ⟨l, fun i => ⟨pos_of_coeff_ne_zero (fun j => (hl j).1) ?_ i, (hl i).2⟩, h⟩
  rw [← h, Γ.FH_coeff, matchCount_blockGraph_perfect]
  simp [Nat.factorial_ne_zero]

namespace Bernoulli

/-- `F_G` is a product of `N` factors `1 + λ X` with `λ ≥ 0`. -/
lemma factored_FG (Γ : Inst) : Factored Γ.FG Γ.N := by
  obtain ⟨l, hl, h⟩ := Γ.exists_factor_FG
  exact ⟨l, fun i => (hl i).1, h⟩

/-- The block polynomial is a product of `d` factors `1 + λ X` with `λ > 0`. -/
lemma posFactored_blockR (d : ℕ) : PosFactored (blockR d) d := by
  obtain ⟨l, hl, h⟩ := exists_factor_blockR d
  exact ⟨l, fun i => (hl i).1, h⟩

/-- `F_H` is a product of `N` factors `1 + λ X` with `λ > 0`. -/
lemma posFactored_FH (Γ : Inst) : PosFactored Γ.FH Γ.N := by
  obtain ⟨l, hl, h⟩ := Γ.exists_factor_FH
  exact ⟨l, fun i => (hl i).1, h⟩

lemma factored_blockR (d : ℕ) : Factored (blockR d) d := (posFactored_blockR d).factored

lemma factored_FH (Γ : Inst) : Factored Γ.FH Γ.N := (posFactored_FH Γ).factored

/-- The variance of the benchmark is `r` times the variance of the block. -/
lemma pvar_FH (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    pvar Γ.FH x = Γ.r * pvar (blockR Γ.d) x := by
  rw [Γ.FH_eq_pow, pvar_pow _ _ (Inst.blockR_eval_pos Γ.d hx).ne']

/-- The mean of the benchmark is `r` times the mean of the block. -/
lemma pmean_FH (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    pmean Γ.FH x = Γ.r * pmean (blockR Γ.d) x := by
  rw [Γ.FH_eq_pow, pmean_pow _ _ (Inst.blockR_eval_pos Γ.d hx).ne']

/-- The third central moment of the benchmark is `r` times that of the block. -/
lemma pthird_FH (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    pthird Γ.FH x = Γ.r * pthird (blockR Γ.d) x := by
  rw [Γ.FH_eq_pow, pthird_pow _ _ (Inst.blockR_eval_pos Γ.d hx).ne']

/-- The characteristic function of the benchmark is the `r`-th power of that of the block. -/
lemma pchar_FH (Γ : Inst) (x t : ℝ) : pchar Γ.FH x t = pchar (blockR Γ.d) x t ^ Γ.r := by
  rw [Γ.FH_eq_pow, pchar_pow]

end Bernoulli

end UpperMatching
