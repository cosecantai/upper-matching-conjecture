import UpperMatching.Interior.Bernoulli

/-!
# Poisson approximation for sums of independent trials (`proof.md`, E.2, lines 573–583)

Shared lemmas for `Interior/PoissonMass.lean` and `Interior/BoundedDeficit.lean`.

For a product `P = ∏_{i ∈ s} (1 + λ_i X)` with `λ_i ≥ 0` and an activity `x ≥ 0`, the *vacancy
probability* of the factor `i` is `q_i = 1 / (1 + λ_i x)` (`vacp`).  With `z = e^{-it}`,

`P(x e^{it}) / P(x) = e^{i |s| t} ∏_i (1 + (z - 1) q_i)`  (`pchar_prod_linear_vac`),

and for `|z| ≤ 1`

`|∏_i (1 + (z - 1) q_i) - exp((z - 1) ∑ q_i)| ≤ 8 ∑ q_i²`  (`norm_prod_trial_sub_exp`).

Coefficient extraction on the circle (`integral_circleValue`) and termwise integration of the
exponential series (`integral_poisson`) then give the quantitative Poisson approximation of one
point probability (`abs_pprob_sub_poisson_le`): if `|s| = k + v`, then

`|p(x, k) - e^{-m} m^v / v!| ≤ 8 ∑ q_i²`,  `m = ∑ q_i`.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace Poisson

open _root_.UpperMatching.Bernoulli

/-! ### Vacancy probabilities -/

/-- The vacancy probability `1 - λ x / (1 + λ x) = 1 / (1 + λ x)` of the trial attached to the
factor `1 + λ X` at activity `x`. -/
noncomputable def vacp (l x : ℝ) : ℝ := 1 - prob l x

variable {l x : ℝ}

lemma vacp_eq (hl : 0 ≤ l) (hx : 0 ≤ x) : vacp l x = 1 / (1 + l * x) := one_sub_prob hl hx

lemma vacp_pos (hl : 0 ≤ l) (hx : 0 ≤ x) : 0 < vacp l x := by
  rw [vacp_eq hl hx]
  exact one_div_pos.mpr (one_add_pos hl hx)

lemma vacp_nonneg (hl : 0 ≤ l) (hx : 0 ≤ x) : 0 ≤ vacp l x := (vacp_pos hl hx).le

lemma vacp_le_one (hl : 0 ≤ l) (hx : 0 ≤ x) : vacp l x ≤ 1 := by
  have := prob_nonneg hl hx
  unfold vacp
  linarith

/-! ### Complex estimates -/

lemma norm_exp_le_one_of_re_nonpos {c : ℂ} (hc : c.re ≤ 0) : ‖Complex.exp c‖ ≤ 1 := by
  rw [Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr hc

lemma norm_exp_sub_one_le_of_re_nonpos {c : ℂ} (hc : c.re ≤ 0) :
    ‖Complex.exp c - 1‖ ≤ 2 * ‖c‖ := by
  by_cases h : ‖c‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le h
  · push Not at h
    calc ‖Complex.exp c - 1‖ ≤ ‖Complex.exp c‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one]
          exact add_le_add (norm_exp_le_one_of_re_nonpos hc) le_rfl
      _ ≤ 2 * ‖c‖ := by linarith

/-- The exponential is `2`-Lipschitz on the closed left half-plane. -/
lemma norm_exp_sub_exp_le {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ 2 * ‖a - b‖ := by
  have key : ∀ a b : ℂ, b.re ≤ 0 → a.re ≤ b.re →
      ‖Complex.exp a - Complex.exp b‖ ≤ 2 * ‖a - b‖ := by
    intro a b hb h
    have e : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      ring
    have h1 : (a - b).re ≤ 0 := by rw [Complex.sub_re]; linarith
    rw [e, norm_mul]
    calc ‖Complex.exp b‖ * ‖Complex.exp (a - b) - 1‖ ≤ 1 * (2 * ‖a - b‖) :=
          mul_le_mul (norm_exp_le_one_of_re_nonpos hb) (norm_exp_sub_one_le_of_re_nonpos h1)
            (norm_nonneg _) zero_le_one
      _ = 2 * ‖a - b‖ := one_mul _
  rcases le_total a.re b.re with h | h
  · exact key a b hb h
  · rw [norm_sub_rev, norm_sub_rev a b]
    exact key b a ha h

lemma re_sub_one_mul_nonpos {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    ((z - 1) * (q : ℂ)).re ≤ 0 := by
  have h1 : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have h2 : ((z - 1) * (q : ℂ)).re = (z.re - 1) * q := by simp
  rw [h2]
  nlinarith

lemma norm_sub_one_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z - 1‖ ≤ 2 := by
  calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by rw [norm_one]; linarith
    _ = 2 := by norm_num

/-- `|1 - q + q z| ≤ 1` for `|z| ≤ 1` and `0 ≤ q ≤ 1`. -/
lemma norm_trial_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ‖1 + (z - 1) * (q : ℂ)‖ ≤ 1 := by
  have e : 1 + (z - 1) * (q : ℂ) = ((1 - q : ℝ) : ℂ) + (q : ℂ) * z := by push_cast; ring
  rw [e]
  calc ‖((1 - q : ℝ) : ℂ) + (q : ℂ) * z‖ ≤ ‖((1 - q : ℝ) : ℂ)‖ + ‖(q : ℂ) * z‖ := norm_add_le _ _
    _ = (1 - q) + q * ‖z‖ := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg h0]
    _ ≤ (1 - q) + q * 1 := by
        have := mul_le_mul_of_nonneg_left hz h0
        linarith
    _ = 1 := by ring

/-- One trial against its Poisson factor: `|1 + (z - 1) q - exp((z - 1) q)| ≤ 8 q²` for `|z| ≤ 1`
and `0 ≤ q ≤ 1`. -/
lemma norm_trial_sub_exp {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ‖1 + (z - 1) * (q : ℂ) - Complex.exp ((z - 1) * (q : ℂ))‖ ≤ 8 * q ^ 2 := by
  by_cases h : q ≤ 1 / 2
  · have hw : ‖(z - 1) * (q : ℂ)‖ ≤ 2 * q := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (norm_sub_one_le_two hz) h0
    have h3 := Complex.norm_exp_sub_one_sub_id_le (x := (z - 1) * (q : ℂ)) (by linarith)
    have e : 1 + (z - 1) * (q : ℂ) - Complex.exp ((z - 1) * (q : ℂ))
        = -(Complex.exp ((z - 1) * (q : ℂ)) - 1 - (z - 1) * (q : ℂ)) := by ring
    rw [e, norm_neg]
    refine h3.trans ?_
    nlinarith [norm_nonneg ((z - 1) * (q : ℂ))]
  · push Not at h
    calc ‖1 + (z - 1) * (q : ℂ) - Complex.exp ((z - 1) * (q : ℂ))‖
        ≤ ‖1 + (z - 1) * (q : ℂ)‖ + ‖Complex.exp ((z - 1) * (q : ℂ))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_trial_le_one hz h0 h1)
          (norm_exp_le_one_of_re_nonpos (re_sub_one_mul_nonpos hz h0))
      _ ≤ 8 * q ^ 2 := by nlinarith

/-- Two products of numbers of modulus at most one differ by at most the sum of the differences
of the factors. -/
lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hbj := hb j (Finset.mem_insert_self j s)
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i
        = (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    calc ‖(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖a j - b j‖ * ‖∏ i ∈ s, a i‖ + ‖b j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ‖a j - b j‖ * 1 + 1 * ∑ i ∈ s, ‖a i - b i‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hpa (norm_nonneg _))
            (mul_le_mul hbj ih' (norm_nonneg _) zero_le_one)
      _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

/-- The generating polynomial of a sum of independent trials against the Poisson generating
function of the same mean, on the closed unit disc:
`|∏ (1 + (z - 1) q_i) - exp((z - 1) ∑ q_i)| ≤ 8 ∑ q_i²`. -/
lemma norm_prod_trial_sub_exp {ι : Type*} (s : Finset ι) (q : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ q i)
    (h1 : ∀ i ∈ s, q i ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∏ i ∈ s, (1 + (z - 1) * (q i : ℂ)) - Complex.exp ((z - 1) * ((∑ i ∈ s, q i : ℝ) : ℂ))‖
      ≤ 8 * ∑ i ∈ s, q i ^ 2 := by
  have e : Complex.exp ((z - 1) * ((∑ i ∈ s, q i : ℝ) : ℂ))
      = ∏ i ∈ s, Complex.exp ((z - 1) * (q i : ℂ)) := by
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  rw [e, Finset.mul_sum]
  refine (norm_prod_sub_prod_le s _ _ (fun i hi => norm_trial_le_one hz (h0 i hi) (h1 i hi))
    (fun i hi => norm_exp_le_one_of_re_nonpos (re_sub_one_mul_nonpos hz (h0 i hi)))).trans ?_
  exact Finset.sum_le_sum fun i hi => norm_trial_sub_exp hz (h0 i hi) (h1 i hi)

lemma norm_exp_I_mul (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

lemma norm_exp_neg_I_mul (t : ℝ) : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have e : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e]
  exact Complex.norm_exp_ofReal_mul_I (-t)

/-! ### The characteristic function through the vacancy probabilities -/

/-- `P(x e^{it}) / P(x) = e^{i |s| t} ∏ (1 + (e^{-it} - 1) q_i)`, with `q_i` the vacancy
probabilities. -/
lemma pchar_prod_linear_vac {ι : Type*} (s : Finset ι) (l : ι → ℝ) (hl : ∀ i ∈ s, 0 ≤ l i)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    pchar (∏ i ∈ s, (1 + C (l i) * X)) x t
      = Complex.exp (Complex.I * (t : ℂ)) ^ #s *
        ∏ i ∈ s, (1 + (Complex.exp (-(Complex.I * (t : ℂ))) - 1) * ((vacp (l i) x : ℝ) : ℂ)) := by
  rw [pchar_prod_linear hl hx, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hE : Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.exp_neg, vacp]
  push_cast
  field_simp
  ring

/-- The characteristic function against the Poisson one of the same mean number of vacancies. -/
lemma norm_pchar_sub_le {ι : Type*} (s : Finset ι) (l : ι → ℝ) (hl : ∀ i ∈ s, 0 ≤ l i)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    ‖pchar (∏ i ∈ s, (1 + C (l i) * X)) x t
        - Complex.exp (Complex.I * (t : ℂ)) ^ #s *
          Complex.exp ((Complex.exp (-(Complex.I * (t : ℂ))) - 1) *
            ((∑ i ∈ s, vacp (l i) x : ℝ) : ℂ))‖
      ≤ 8 * ∑ i ∈ s, vacp (l i) x ^ 2 := by
  rw [pchar_prod_linear_vac s l hl hx, ← mul_sub, norm_mul, norm_pow, norm_exp_I_mul, one_pow,
    one_mul]
  exact norm_prod_trial_sub_exp s (fun i => vacp (l i) x) (fun i hi => vacp_nonneg (hl i hi) hx)
    (fun i hi => vacp_le_one (hl i hi) hx) (norm_exp_neg_I_mul t).le

/-! ### Coefficient extraction -/

/-- Coefficient extraction for the normalized law:
`∫_{-π}^{π} e^{-ikt} P(x e^{it}) / P(x) dt = 2π p(x, k)`. -/
lemma integral_pchar (P : ℝ[X]) (x : ℝ) (k : ℕ) :
    ∫ t in (-π)..π, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * pchar P x t
      = 2 * π * ((pprob P x k : ℝ) : ℂ) := by
  have h := integral_circleValue P x k
  have e : ∀ t : ℝ, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * pchar P x t
      = Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * circleValue P x t
        / ((P.eval x : ℝ) : ℂ) := fun t => by rw [pchar, mul_div_assoc]
  simp_rw [e]
  rw [intervalIntegral.integral_div, h, pprob]
  push_cast
  ring

/-- The Poisson point probability by coefficient extraction on the circle:
`∫_{-π}^{π} e^{-ikt} e^{i(k+s)t} exp((e^{-it} - 1) a) dt = 2π e^{-a} a^s / s!`. -/
lemma integral_poisson (a : ℝ) (k s : ℕ) :
    ∫ t in (-π)..π, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) ^ (k + s) *
          Complex.exp ((Complex.exp (-(Complex.I * (t : ℂ))) - 1) * (a : ℂ)))
      = 2 * π * ((Real.exp (-a) * a ^ s / (s.factorial : ℝ) : ℝ) : ℂ) := by
  set c : ℕ → ℝ := fun j => Real.exp (-a) * a ^ j / (j.factorial : ℝ) with hc
  set F : ℕ → ℝ → ℂ := fun j t =>
    (c j : ℂ) * Complex.exp ((((s : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) with hF
  -- the integrand is the sum of the series
  have hsum : ∀ t : ℝ, HasSum (fun j => F j t)
      (Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) ^ (k + s) *
          Complex.exp ((Complex.exp (-(Complex.I * (t : ℂ))) - 1) * (a : ℂ)))) := by
    intro t
    have h := (NormedSpace.expSeries_div_hasSum_exp
      ((a : ℂ) * Complex.exp (-(Complex.I * (t : ℂ))))).mul_left
        ((Real.exp (-a) : ℂ) * Complex.exp ((s : ℂ) * Complex.I * (t : ℂ)))
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    · funext j
      simp only [hF, hc]
      have e1 : Complex.exp ((((s : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))
          = Complex.exp ((s : ℂ) * Complex.I * (t : ℂ))
            * Complex.exp ((j : ℂ) * (-(Complex.I * (t : ℂ)))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [e1, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring
    · rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hnorm : ∀ (j : ℕ) (t : ℝ), ‖F j t‖ = |c j| := by
    intro j t
    simp only [hF]
    have e2 : (((s : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)
        = (((((s : ℤ) - (j : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, e2, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hsummable : Summable fun j => |c j| := by
    have h := (Real.summable_pow_div_factorial |a|).mul_left (Real.exp (-a))
    refine h.congr fun j => ?_
    simp only [hc]
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ)), mul_div_assoc]
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := -π) (b := π) (F := F)
    (fun j _ => |c j|)
    (fun j => Continuous.aestronglyMeasurable (by simp only [hF]; fun_prop))
    (fun j => Eventually.of_forall fun t _ => (hnorm j t).le)
    (Eventually.of_forall fun t _ => hsummable) intervalIntegrable_const
    (Eventually.of_forall fun t _ => hsum t)
  have hval : ∀ j : ℕ, ∫ t in (-π)..π, F j t
      = if j = s then 2 * π * ((Real.exp (-a) * a ^ s / (s.factorial : ℝ) : ℝ) : ℂ) else 0 := by
    intro j
    simp only [hF]
    rw [intervalIntegral.integral_const_mul]
    split_ifs with h
    · subst h
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero]
      rw [intervalIntegral.integral_const]
      simp only [sub_neg_eq_add, Complex.real_smul, mul_one, hc]
      push_cast
      ring
    · have hne : ((s : ℤ) - (j : ℤ)) ≠ 0 := by
        intro h0
        exact h (by omega)
      rw [integral_exp_int_mul_I hne, mul_zero]
  have hint' : HasSum (fun j : ℕ => if j = s then
      2 * π * ((Real.exp (-a) * a ^ s / (s.factorial : ℝ) : ℝ) : ℂ) else 0)
      (∫ t in (-π)..π, Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) ^ (k + s) *
          Complex.exp ((Complex.exp (-(Complex.I * (t : ℂ))) - 1) * (a : ℂ)))) := by
    have := hint
    simp_rw [hval] at this
    exact this
  exact hint'.unique (hasSum_ite_eq s _)

/-! ### The quantitative Poisson approximation of a point probability -/

/-- If `P = ∏_{i ∈ s} (1 + λ_i X)` with `λ_i ≥ 0` and `|s| = k + v`, then the probability of the
size `k` (that is, of `v` vacancies) differs from the Poisson probability `e^{-m} m^v / v!`,
`m = ∑ q_i` the mean number of vacancies, by at most `8 ∑ q_i²`. -/
theorem abs_pprob_sub_poisson_le {ι : Type*} (s : Finset ι) (l : ι → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i) {x : ℝ} (hx : 0 ≤ x) (k v : ℕ) (hc : #s = k + v) :
    |pprob (∏ i ∈ s, (1 + C (l i) * X)) x k
        - Real.exp (-(∑ i ∈ s, vacp (l i) x)) * (∑ i ∈ s, vacp (l i) x) ^ v
          / (v.factorial : ℝ)|
      ≤ 8 * ∑ i ∈ s, vacp (l i) x ^ 2 := by
  set P : ℝ[X] := ∏ i ∈ s, (1 + C (l i) * X) with hP
  set m : ℝ := ∑ i ∈ s, vacp (l i) x with hm
  set Q : ℝ := ∑ i ∈ s, vacp (l i) x ^ 2 with hQ
  have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
  have h1 := integral_pchar P x k
  have h2 := integral_poisson m k v
  have hcont1 : Continuous fun t : ℝ =>
      Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * pchar P x t :=
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ)))).mul
      (continuous_pchar P x)
  have hcont2 : Continuous fun t : ℝ => Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) ^ (k + v) *
          Complex.exp ((Complex.exp (-(Complex.I * (t : ℂ))) - 1) * (m : ℂ))) := by
    fun_prop
  have h3 : ∫ t in (-π)..π, (Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * pchar P x t
        - Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) *
          (Complex.exp (Complex.I * (t : ℂ)) ^ (k + v) *
            Complex.exp ((Complex.exp (-(Complex.I * (t : ℂ))) - 1) * (m : ℂ))))
      = 2 * π * (((pprob P x k - Real.exp (-m) * m ^ v / (v.factorial : ℝ) : ℝ)) : ℂ) := by
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _), h1, h2]
    push_cast
    ring
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := 8 * Q)
    (f := fun t : ℝ => Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) * pchar P x t
        - Complex.exp (-((k : ℂ) * Complex.I * (t : ℂ))) *
          (Complex.exp (Complex.I * (t : ℂ)) ^ (k + v) *
            Complex.exp ((Complex.exp (-(Complex.I * (t : ℂ))) - 1) * (m : ℂ))))
    (fun t _ => by
      have e : -((k : ℂ) * Complex.I * (t : ℂ)) = ((-(k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [← mul_sub, norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul, ← hc]
      exact norm_pchar_sub_le s l hl hx t)
  rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h4
  have h5 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp
  have h6 : |π - -π| = 2 * π := by
    rw [abs_of_pos (by linarith [Real.pi_pos])]
    ring
  rw [h5, h6] at h4
  have h7 : 2 * π * |pprob P x k - Real.exp (-m) * m ^ v / (v.factorial : ℝ)|
      ≤ 2 * π * (8 * Q) := by linarith
  exact le_of_mul_le_mul_left h7 hpi

end Poisson

end UpperMatching
