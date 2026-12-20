import UpperMatching.Interior.Statements

/-!
# Lemma 4.2, the block part: equation (C.2)

For one block `K_{d,d}` at an activity `x > 0`, with `q` the mean size, `g = d - q` and `V` the
variance of the size law,
`x (g² + V) = q` and `min(g, q)/5 ≤ V ≤ min(g, q)` (`proof.md`, lines 290–299).

The proof has three parts.

* The coefficients `a_s = C(d,s)² s!` of the block polynomial `P` satisfy
  `(s + 1) a_{s+1} = (d - s)² a_s`, which is the differential equation
  `P' + (2d - 1) X P' = d² P + X² P''` (`blockPoly_ode`).  Its value at `x`, divided by `P(x)`, is
  the identity `x (g² + V) = q`; the value of its derivative is the identity
  `q - V = x (2 g V - κ₃)`, with `κ₃` the third central moment of the size.
* The mean, the variance and the third central moment of the size law of a polynomial, written
  with `x^j P^{(j)}(x) / P(x)`, are additive over products (`pmean_mul`, `pvar_mul`, `k3_mul`).
  With the factorization `P = ∏ (1 + λ_i X)`, `λ_i ≥ 0`, of `matchPoly_factor` they are the sums
  of `p_i`, `p_i (1 - p_i)`, `p_i (1 - p_i)(1 - 2 p_i)` with `p_i = λ_i x / (1 + λ_i x)`.
* The inequalities follow from these two identities and the bounds read off the sums
  (`scale_of_identities`).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace BlockLaw

/-! ### The differential equation of the block polynomial -/

/-- The ratio of adjacent coefficients of the block polynomial. -/
lemma coeff_ratio (d n : ℕ) :
    ((n : ℚ) + 1) * (blockPoly d).coeff (n + 1) = ((d : ℚ) - n) ^ 2 * (blockPoly d).coeff n := by
  rw [blockPoly_coeff, blockPoly_coeff, Nat.factorial_succ]
  rcases le_or_gt n d with hn | hn
  · have h := Nat.choose_succ_right_eq d n
    have h' : (d.choose (n + 1) : ℚ) * (n + 1) = d.choose n * ((d : ℚ) - n) := by
      rw [← Nat.cast_sub hn]
      exact_mod_cast h
    push_cast
    linear_combination
      ((d.choose (n + 1) : ℚ) * (n + 1) + d.choose n * ((d : ℚ) - n)) * (n.factorial : ℚ) * h'
  · rw [Nat.choose_eq_zero_of_lt hn, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma coeff_X_mul_derivative (p : ℚ[X]) (n : ℕ) :
    (X * derivative p).coeff n = n * p.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma coeff_X_sq_mul_derivative2 (p : ℚ[X]) (n : ℕ) :
    (X ^ 2 * derivative (derivative p)).coeff n = n * ((n : ℚ) - 1) * p.coeff n := by
  rw [coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [ite_eq_left_of_eq_true _ _ (by simp), coeff_derivative, coeff_derivative]
    have : n + 1 + 1 - 2 = n := by omega
    rw [this]
    push_cast
    ring

/-- The differential equation of the block polynomial:
`P' + (2d - 1) X P' = d² P + X² P''`. -/
lemma blockPoly_ode (d : ℕ) :
    derivative (blockPoly d) + C (2 * (d : ℚ) - 1) * (X * derivative (blockPoly d))
      = C ((d : ℚ) ^ 2) * blockPoly d + X ^ 2 * derivative (derivative (blockPoly d)) := by
  ext n
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_derivative,
    coeff_X_sq_mul_derivative2, coeff_derivative]
  have h := coeff_ratio d n
  linear_combination h

/-- The differential equation over `ℝ`. -/
lemma blockR_ode (d : ℕ) :
    derivative (blockR d) + C (2 * (d : ℝ) - 1) * (X * derivative (blockR d))
      = C ((d : ℝ) ^ 2) * blockR d + X ^ 2 * derivative (derivative (blockR d)) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (blockPoly_ode d)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, ← derivative_map] at h
  simpa [blockR] using h

/-- The differential equation at a point. -/
lemma blockR_ode_eval (d : ℕ) (x : ℝ) :
    (derivative (blockR d)).eval x + (2 * (d : ℝ) - 1) * (x * (derivative (blockR d)).eval x)
      = (d : ℝ) ^ 2 * (blockR d).eval x
        + x ^ 2 * (derivative (derivative (blockR d))).eval x := by
  have h := congrArg (Polynomial.eval x) (blockR_ode d)
  simpa using h

/-- The derivative of the differential equation at a point. -/
lemma blockR_ode_eval' (d : ℕ) (x : ℝ) :
    (derivative (derivative (blockR d))).eval x
        + (2 * (d : ℝ) - 1) * ((derivative (blockR d)).eval x
          + x * (derivative (derivative (blockR d))).eval x)
      = (d : ℝ) ^ 2 * (derivative (blockR d)).eval x
        + 2 * x * (derivative (derivative (blockR d))).eval x
        + x ^ 2 * (derivative (derivative (derivative (blockR d)))).eval x := by
  have h := congrArg (fun p => Polynomial.eval x (derivative p)) (blockR_ode d)
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_sq,
    eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, zero_add, one_mul] at h
  linear_combination h

/-! ### Factorial moments of the size law and their behaviour under products -/

/-- The second factorial moment `x² P''(x) / P(x)` of the size law. -/
noncomputable def fm2 (P : ℝ[X]) (x : ℝ) : ℝ :=
  x ^ 2 * (derivative (derivative P)).eval x / P.eval x

/-- The third factorial moment `x³ P'''(x) / P(x)` of the size law. -/
noncomputable def fm3 (P : ℝ[X]) (x : ℝ) : ℝ :=
  x ^ 3 * (derivative (derivative (derivative P))).eval x / P.eval x

/-- The third central moment of the size law, written with the factorial moments. -/
noncomputable def k3 (P : ℝ[X]) (x : ℝ) : ℝ :=
  fm3 P x + 3 * fm2 P x + pmean P x - 3 * pmean P x * (fm2 P x + pmean P x) + 2 * pmean P x ^ 3

lemma pvar_eq (P : ℝ[X]) (x : ℝ) : pvar P x = fm2 P x + pmean P x - pmean P x ^ 2 := rfl

lemma pmean_mul {P Q : ℝ[X]} {x : ℝ} (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    pmean (P * Q) x = pmean P x + pmean Q x := by
  unfold pmean
  simp only [derivative_mul, eval_add, eval_mul]
  field_simp

lemma fm2_mul {P Q : ℝ[X]} {x : ℝ} (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    fm2 (P * Q) x = fm2 P x + 2 * pmean P x * pmean Q x + fm2 Q x := by
  unfold fm2 pmean
  simp only [derivative_mul, derivative_add, eval_add, eval_mul]
  field_simp
  ring

lemma fm3_mul {P Q : ℝ[X]} {x : ℝ} (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    fm3 (P * Q) x
      = fm3 P x + 3 * fm2 P x * pmean Q x + 3 * pmean P x * fm2 Q x + fm3 Q x := by
  unfold fm3 fm2 pmean
  simp only [derivative_mul, derivative_add, eval_add, eval_mul]
  field_simp
  ring

lemma pvar_mul {P Q : ℝ[X]} {x : ℝ} (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    pvar (P * Q) x = pvar P x + pvar Q x := by
  rw [pvar_eq, pvar_eq, pvar_eq, fm2_mul hP hQ, pmean_mul hP hQ]
  ring

lemma k3_mul {P Q : ℝ[X]} {x : ℝ} (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) :
    k3 (P * Q) x = k3 P x + k3 Q x := by
  unfold k3
  rw [fm3_mul hP hQ, fm2_mul hP hQ, pmean_mul hP hQ]
  ring

/-- Mean, variance and third central moment of the size law are additive over products. -/
lemma moments_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ)
    (h : ∀ i ∈ s, (f i).eval x ≠ 0) :
    pmean (∏ i ∈ s, f i) x = ∑ i ∈ s, pmean (f i) x ∧
    pvar (∏ i ∈ s, f i) x = ∑ i ∈ s, pvar (f i) x ∧
    k3 (∏ i ∈ s, f i) x = ∑ i ∈ s, k3 (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp [pmean, pvar, k3, fm2, fm3]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (f i).eval x ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfa : (f a).eval x ≠ 0 := h a (Finset.mem_insert_self a s)
    have hprod : (∏ i ∈ s, f i).eval x ≠ 0 := by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr hs
    obtain ⟨h1, h2, h3⟩ := ih hs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      pmean_mul hfa hprod, pvar_mul hfa hprod, k3_mul hfa hprod, h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩

/-! ### One linear factor -/

/-- The success probability `λ x / (1 + λ x)` of the factor `1 + λ X`. -/
noncomputable def prob (l x : ℝ) : ℝ := l * x / (1 + l * x)

lemma prob_nonneg {l x : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) : 0 ≤ prob l x :=
  div_nonneg (mul_nonneg hl hx) (by positivity)

lemma prob_le_one {l x : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) : prob l x ≤ 1 := by
  have h : 0 ≤ l * x := mul_nonneg hl hx
  rw [prob, div_le_one (by linarith)]
  linarith

lemma eval_factor (l x : ℝ) : (1 + C l * X : ℝ[X]).eval x = 1 + l * x := by simp

lemma moments_factor {l x : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) :
    pmean (1 + C l * X) x = prob l x ∧
    pvar (1 + C l * X) x = prob l x - prob l x ^ 2 ∧
    k3 (1 + C l * X) x = prob l x - 3 * prob l x ^ 2 + 2 * prob l x ^ 3 := by
  have h : 0 ≤ l * x := mul_nonneg hl hx
  have hne : (1 : ℝ) + l * x ≠ 0 := by linarith
  have hm : pmean (1 + C l * X) x = prob l x := by
    unfold pmean prob
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, eval_C, eval_add, eval_one, eval_mul, eval_X]
    ring
  have h2 : fm2 (1 + C l * X) x = 0 := by
    unfold fm2
    simp
  have h3 : fm3 (1 + C l * X) x = 0 := by
    unfold fm3
    simp
  refine ⟨hm, ?_, ?_⟩
  · rw [pvar_eq, h2, hm]; ring
  · unfold k3
    rw [h3, h2, hm]; ring

/-- The third central moment of one trial is at most its variance in absolute value. -/
lemma abs_k3_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |p - 3 * p ^ 2 + 2 * p ^ 3| ≤ p - p ^ 2 := by
  have hw : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  have ha : 0 ≤ p * (1 - p) * p := mul_nonneg hw h0
  have hb : 0 ≤ p * (1 - p) * (1 - p) := mul_nonneg hw (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The elementary inequality -/

/-- The last step of the proof of (C.2): from the two identities and the bounds given by the
Bernoulli representation, `min(g, q)/5 ≤ V`. -/
lemma scale_of_identities {x g q V κ : ℝ} (hx : 0 < x) (h1 : x * (g ^ 2 + V) = q)
    (h2 : q - V = x * (2 * g * V - κ)) (hκ : |κ| ≤ V) (hg0 : 0 ≤ g)
    (hgV : g - g ^ 2 ≤ V) : min g q / 5 ≤ V := by
  have hV0 : 0 ≤ V := (abs_nonneg κ).trans hκ
  have hκ' : -V ≤ κ := by
    have := neg_abs_le κ
    linarith
  rcases lt_or_ge g (1 / 2) with hg | hg
  · have hm : min g q ≤ g := min_le_left _ _
    nlinarith
  · -- `x g² ≤ q` and `q - V ≤ x V (2 g + 1) ≤ 4 g x V`
    have hxV : 0 ≤ x * V := mul_nonneg hx.le hV0
    have ha : x * g ^ 2 ≤ q := by nlinarith
    have hb : q - V ≤ 4 * g * (x * V) := by
      have : x * (2 * g * V - κ) ≤ x * (2 * g * V + V) :=
        mul_le_mul_of_nonneg_left (by linarith) hx.le
      nlinarith
    -- `g (q - V) ≤ 4 g² x V ≤ 4 q V`
    have hc : g * q ≤ (g + 4 * q) * V := by
      have h4 : g * (q - V) ≤ g * (4 * g * (x * V)) := mul_le_mul_of_nonneg_left hb hg0
      have h5 : x * g ^ 2 * V ≤ q * V := mul_le_mul_of_nonneg_right ha hV0
      nlinarith
    rcases le_total g q with hgq | hqg
    · rw [min_eq_left hgq]
      have hq : 0 < q := by linarith
      have : g * q ≤ 5 * V * q := by nlinarith
      have := le_of_mul_le_mul_right this hq
      linarith
    · rw [min_eq_right hqg]
      have hgpos : 0 < g := by linarith
      have : q * g ≤ 5 * V * g := by nlinarith
      have := le_of_mul_le_mul_right this hgpos
      linarith

end BlockLaw

open BlockLaw in
/-- Lemma 4.2, the block part, equation (C.2). -/
theorem blockScale : BlockScale := by
  intro d x hx
  obtain ⟨l, hl, hfac⟩ := matchPoly_factor (blockGraph d 1) d 1 (blockGraph_isRegular d 1)
    (card_blockGraph_vertices d 1)
  rw [matchPoly_blockGraph, pow_one] at hfac
  have hfac' : blockR d = ∏ i : Fin (d * 1), (1 + C (l i) * X) := hfac
  have hE : 0 < (blockR d).eval x := Inst.blockR_eval_pos d hx.le
  -- the sums over the factors
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin (d * 1))), (1 + C (l i) * X : ℝ[X]).eval x ≠ 0 := by
    intro i _
    rw [eval_factor]
    have := mul_nonneg (hl i).1 hx.le
    linarith
  obtain ⟨hm, hv, hk⟩ := moments_prod Finset.univ (fun i => (1 + C (l i) * X : ℝ[X])) x hne
  rw [← hfac'] at hm hv hk
  have hm' : pmean (blockR d) x = ∑ i : Fin (d * 1), prob (l i) x := by
    rw [hm]
    exact Finset.sum_congr rfl fun i _ => (moments_factor (hl i).1 hx.le).1
  have hv' : pvar (blockR d) x = ∑ i : Fin (d * 1), (prob (l i) x - prob (l i) x ^ 2) := by
    rw [hv]
    exact Finset.sum_congr rfl fun i _ => (moments_factor (hl i).1 hx.le).2.1
  have hk' : k3 (blockR d) x
      = ∑ i : Fin (d * 1), (prob (l i) x - 3 * prob (l i) x ^ 2 + 2 * prob (l i) x ^ 3) := by
    rw [hk]
    exact Finset.sum_congr rfl fun i _ => (moments_factor (hl i).1 hx.le).2.2
  have hp0 : ∀ i, 0 ≤ prob (l i) x := fun i => prob_nonneg (hl i).1 hx.le
  have hp1 : ∀ i, prob (l i) x ≤ 1 := fun i => prob_le_one (hl i).1 hx.le
  have hg' : (d : ℝ) - pmean (blockR d) x = ∑ i : Fin (d * 1), (1 - prob (l i) x) := by
    rw [hm', Finset.sum_sub_distrib]
    simp
  -- abbreviations
  set q := pmean (blockR d) x with hq
  set V := pvar (blockR d) x with hV
  set κ := k3 (blockR d) x with hκ
  set A2 := fm2 (blockR d) x with hA2
  set A3 := fm3 (blockR d) x with hA3
  have hVeq : V = A2 + q - q ^ 2 := pvar_eq _ _
  have hκeq : κ = A3 + 3 * A2 + q - 3 * q * (A2 + q) + 2 * q ^ 3 := rfl
  have hqE : q * (blockR d).eval x = x * (derivative (blockR d)).eval x := by
    rw [hq, pmean]
    field_simp
  have hA2E : A2 * (blockR d).eval x = x ^ 2 * (derivative (derivative (blockR d))).eval x := by
    rw [hA2, fm2]
    field_simp
  have hA3E : A3 * (blockR d).eval x
      = x ^ 3 * (derivative (derivative (derivative (blockR d)))).eval x := by
    rw [hA3, fm3]
    field_simp
  -- the two identities
  have h1 : x * (((d : ℝ) - q) ^ 2 + V) = q := by
    apply mul_right_cancel₀ hE.ne'
    rw [hVeq]
    linear_combination (-2 * (d : ℝ) * x + x - 1) * hqE + x * hA2E - x * blockR_ode_eval d x
  have h2' : x * ((d : ℝ) ^ 2 * q - (2 * (d : ℝ) - 1) * (q + A2) + 2 * A2 + A3) = A2 := by
    apply mul_right_cancel₀ hE.ne'
    linear_combination (x * (d : ℝ) ^ 2 - (2 * (d : ℝ) - 1) * x) * hqE
      + (-(2 * (d : ℝ) - 1) * x + 2 * x - 1) * hA2E + x * hA3E - x ^ 2 * blockR_ode_eval' d x
  have h2 : q - V = x * (2 * ((d : ℝ) - q) * V - κ) := by
    rw [hκeq, hVeq]
    rw [hVeq] at h1
    linear_combination h2' - q * h1
  -- the bounds from the sums
  have hq0 : 0 ≤ q := by
    rw [hm']
    exact Finset.sum_nonneg fun i _ => hp0 i
  have hg0 : 0 ≤ (d : ℝ) - q := by
    rw [hg']
    exact Finset.sum_nonneg fun i _ => by linarith [hp1 i]
  have hVq : V ≤ q := by
    rw [hv', hm']
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (prob (l i) x)]
  have hVg : V ≤ (d : ℝ) - q := by
    rw [hv', hg']
    exact Finset.sum_le_sum fun i _ => by nlinarith [hp0 i, hp1 i]
  have hκV : |κ| ≤ V := by
    rw [hk', hv']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact abs_k3_le (hp0 i) (hp1 i)
  have hgV : ((d : ℝ) - q) - ((d : ℝ) - q) ^ 2 ≤ V := by
    -- `∑ r_i² ≤ (∑ r_i)²` for `r_i = 1 - p_i ≥ 0`
    have hsq : ∑ i : Fin (d * 1), (1 - prob (l i) x) ^ 2 ≤ ((d : ℝ) - q) ^ 2 := by
      rw [sq ((d : ℝ) - q)]
      nth_rewrite 1 [hg']
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hp1 i])
      rw [hg']
      exact Finset.single_le_sum (f := fun i => 1 - prob (l i) x)
        (fun j _ => by linarith [hp1 j]) (Finset.mem_univ i)
    have hVr : V = ((d : ℝ) - q) - ∑ i : Fin (d * 1), (1 - prob (l i) x) ^ 2 := by
      rw [hv', hg', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  refine ⟨h1, scale_of_identities hx h1 h2 hκV hg0 hgV, le_min hVg hVq⟩

end UpperMatching
