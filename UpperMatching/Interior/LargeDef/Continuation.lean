import UpperMatching.Interior.Results

/-!
# Lemma 4.3, steps 2 and 3: the analytic continuation of the deficit (`proof.md`, lines 313–315)

For a saddle `x` of an instance, a function `L : ℂ → ℂ` is a *continuation of the deficit with
mass `S`* (`IsContinuation`) if it is holomorphic on `|s| < 1/2`, satisfies
`|L(s) - D(x)| ≤ (3/4) S` on `|s| ≤ 1/4`, equals `D(x e^s)` at real `s`, and satisfies
`φ_G(x, t) = φ_H(x, t) e^{D(x) - L(it)}` for real `|t| < 1/2`.

Both size laws are sums of `N` independent trials (`Inst.exists_factor_FG`,
`Inst.exists_factor_FH`).  With `p_i` the success probabilities at `x`,
`F(x e^s)/F(x) = ∏ (1 + p_i (e^s - 1)) = e^{Ns} ∏ (1 + (1 - p_i)(e^{-s} - 1))`, and the sums of
the principal logarithms of the factors give two continuations: the forward one, of mass
`μ_G + μ_H`, and the backward one, of mass `(N - μ_G) + (N - μ_H)`
(`exists_continuation_fwd`, `exists_continuation_bwd`).  At a saddle one of the two masses is
at most `2 D + 3 m` (`exists_continuation_saddle`): `μ_G ≤ μ_H` by the one-block inequality,
and `N - μ_G(x) ≤ 2 D(x) + 2 (N - μ_H(x))` by the mean value theorem for `D` on `[x/2, x]`.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching.LargeDef

open _root_.UpperMatching.Bernoulli

/-! ### Sums of logarithms of trial factors -/

/-- `∑_i log (1 + q_i (e^z - 1))`, with the principal logarithm. -/
noncomputable def trialSum {n : ℕ} (q : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ i, Complex.log (1 + (q i : ℂ) * (Complex.exp z - 1))

lemma norm_trial_arg_lt {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖(q : ℂ) * (Complex.exp z - 1)‖ < 1 := by
  have h := Complex.norm_exp_sub_one_le (x := z) (by linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  calc q * ‖Complex.exp z - 1‖ ≤ 1 * (2 * ‖z‖) := mul_le_mul h1 h (norm_nonneg _) zero_le_one
    _ < 1 := by linarith

lemma norm_trial_arg_le {q : ℝ} (h0 : 0 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖(q : ℂ) * (Complex.exp z - 1)‖ ≤ q / 2 := by
  have h := Complex.norm_exp_sub_one_le (x := z) (by linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  calc q * ‖Complex.exp z - 1‖ ≤ q * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) h0
    _ = q / 2 := by ring

variable {n : ℕ} {q : Fin n → ℝ}

lemma differentiableOn_trialSum (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    DifferentiableOn ℂ (trialSum q) (Metric.ball 0 (1 / 2)) := by
  intro z hz
  have hz' : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold trialSum
  refine DifferentiableAt.fun_sum fun i _ => ?_
  refine DifferentiableAt.clog (by fun_prop) ?_
  exact Complex.mem_slitPlane_of_norm_lt_one (norm_trial_arg_lt (hq i).1 (hq i).2 hz')

lemma norm_trialSum_le (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖trialSum q z‖ ≤ 3 / 4 * ∑ i, q i := by
  unfold trialSum
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := norm_trial_arg_le (hq i).1 hz
  have h2 := Complex.norm_log_one_add_half_le_self
    (z := (q i : ℂ) * (Complex.exp z - 1)) (by linarith [(hq i).2])
  linarith

lemma exp_trialSum (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Complex.exp (trialSum q z) = ∏ i, (1 + (q i : ℂ) * (Complex.exp z - 1)) := by
  unfold trialSum
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => Complex.exp_log ?_
  exact Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_of_norm_lt_one (norm_trial_arg_lt (hq i).1 (hq i).2 hz))

lemma trialSum_ofReal (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (r : ℝ) :
    trialSum q (r : ℂ) = ((∑ i, Real.log (1 + q i * (Real.exp r - 1)) : ℝ) : ℂ) := by
  unfold trialSum
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : 0 ≤ 1 + q i * (Real.exp r - 1) := by
    nlinarith [Real.exp_pos r, (hq i).1, (hq i).2]
  rw [Complex.ofReal_log hpos]
  push_cast
  rfl

/-! ### The two expressions of a product of linear factors -/

section Trials

variable {l : Fin n → ℝ} {x : ℝ}

lemma prob_mem (hl : ∀ i, 0 ≤ l i) (hx : 0 ≤ x) (i : Fin n) :
    0 ≤ prob (l i) x ∧ prob (l i) x ≤ 1 :=
  ⟨prob_nonneg (hl i) hx, prob_le_one (hl i) hx⟩

lemma one_sub_prob_mem (hl : ∀ i, 0 ≤ l i) (hx : 0 ≤ x) (i : Fin n) :
    0 ≤ 1 - prob (l i) x ∧ 1 - prob (l i) x ≤ 1 := by
  have h := prob_mem hl hx i
  exact ⟨by linarith, by linarith⟩

lemma norm_ofReal_mul_I (t : ℝ) : ‖(t : ℂ) * Complex.I‖ = |t| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Forward form of the characteristic function. -/
lemma pchar_fwd (hl : ∀ i, 0 ≤ l i) (hx : 0 ≤ x) {t : ℝ} (ht : |t| < 1 / 2) :
    pchar (∏ i, (1 + C (l i) * X)) x t
      = Complex.exp (trialSum (fun i => prob (l i) x) ((t : ℂ) * Complex.I)) := by
  rw [pchar_prod_linear (fun i _ => hl i) hx,
    exp_trialSum (prob_mem hl hx) (by rw [norm_ofReal_mul_I]; exact ht)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm Complex.I]
  ring

/-- Backward form of the characteristic function. -/
lemma pchar_bwd (hl : ∀ i, 0 ≤ l i) (hx : 0 ≤ x) {t : ℝ} (ht : |t| < 1 / 2) :
    pchar (∏ i, (1 + C (l i) * X)) x t
      = Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I))
        * Complex.exp (trialSum (fun i => 1 - prob (l i) x) (-((t : ℂ) * Complex.I))) := by
  rw [pchar_prod_linear (fun i _ => hl i) hx,
    exp_trialSum (one_sub_prob_mem hl hx) (by rw [norm_neg, norm_ofReal_mul_I]; exact ht),
    Complex.exp_nat_mul]
  have hcard : Complex.exp ((t : ℂ) * Complex.I) ^ n
      = ∏ _i : Fin n, Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-((t : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [mul_comm Complex.I]
  push_cast
  linear_combination (-1 + (prob (l i) x : ℂ)) * h1

/-- Forward form on the real axis. -/
lemma real_fwd (hl : ∀ i, 0 ≤ l i) (hx : 0 ≤ x) (r : ℝ) :
    ∑ i, Real.log (1 + prob (l i) x * (Real.exp r - 1))
      = Real.log ((∏ i, (1 + C (l i) * X : ℝ[X])).eval (x * Real.exp r)
          / (∏ i, (1 + C (l i) * X : ℝ[X])).eval x) := by
  have hy : 0 ≤ x * Real.exp r := mul_nonneg hx (Real.exp_pos r).le
  rw [eval_prod_linear, eval_prod_linear, ← Finset.prod_div_distrib, Real.log_prod]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (one_add_pos (hl i) hx).ne'
    congr 1
    unfold prob
    field_simp
    ring
  · intro i _
    exact (div_pos (one_add_pos (hl i) hy) (one_add_pos (hl i) hx)).ne'

/-- Backward form on the real axis. -/
lemma real_bwd (hl : ∀ i, 0 ≤ l i) (hx : 0 ≤ x) (r : ℝ) :
    ∑ i, Real.log (1 + (1 - prob (l i) x) * (Real.exp (-r) - 1))
      = Real.log ((∏ i, (1 + C (l i) * X : ℝ[X])).eval (x * Real.exp r)
          / (∏ i, (1 + C (l i) * X : ℝ[X])).eval x) - n * r := by
  have hy : 0 ≤ x * Real.exp r := mul_nonneg hx (Real.exp_pos r).le
  rw [eval_prod_linear, eval_prod_linear, ← Finset.prod_div_distrib, Real.log_prod]
  · have hterm : ∀ i : Fin n, Real.log (1 + (1 - prob (l i) x) * (Real.exp (-r) - 1))
        = Real.log ((1 + l i * (x * Real.exp r)) / (1 + l i * x)) - r := by
      intro i
      have h1 := (one_add_pos (hl i) hx).ne'
      have h2 := (div_pos (one_add_pos (hl i) hy) (one_add_pos (hl i) hx)).ne'
      have e : 1 + (1 - prob (l i) x) * (Real.exp (-r) - 1)
          = (1 + l i * (x * Real.exp r)) / (1 + l i * x) * Real.exp (-r) := by
        rw [one_sub_prob (hl i) hx]
        have h3 : Real.exp r * Real.exp (-r) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp
        linear_combination (-(l i * x)) * h3
      rw [e, Real.log_mul h2 (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
    simp
  · intro i _
    exact (div_pos (one_add_pos (hl i) hy) (one_add_pos (hl i) hx)).ne'

/-- The expected number of failures. -/
lemma card_sub_pmean (hl : ∀ i, 0 ≤ l i) (hx : 0 ≤ x) :
    (n : ℝ) - pmean (∏ i, (1 + C (l i) * X)) x = ∑ i, (1 - prob (l i) x) := by
  rw [pmean_prod_linear (fun i _ => hl i) hx, Finset.sum_sub_distrib]
  simp

end Trials

/-! ### Continuations of the deficit -/

/-- `L` continues `s ↦ D(x e^s)` from the real axis to the disc `|s| < 1/2`, with
`|L - D(x)| ≤ (3/4) S` on `|s| ≤ 1/4`, and it is a logarithm of the ratio of the two
characteristic functions. -/
structure IsContinuation (Γ : Inst) (x : ℝ) (L : ℂ → ℂ) (S : ℝ) : Prop where
  diff : DifferentiableOn ℂ L (Metric.ball 0 (1 / 2))
  bound : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → ‖L s - (Γ.deficit x : ℂ)‖ ≤ 3 / 4 * S
  real : ∀ r : ℝ, |r| < 1 / 2 → L (r : ℂ) = ((Γ.deficit (x * Real.exp r) : ℝ) : ℂ)
  char : ∀ t : ℝ, |t| < 1 / 2 →
    pchar Γ.FG x t
      = pchar Γ.FH x t * Complex.exp ((Γ.deficit x : ℂ) - L ((t : ℂ) * Complex.I))

lemma IsContinuation.mono {Γ : Inst} {x : ℝ} {L : ℂ → ℂ} {S S' : ℝ}
    (h : IsContinuation Γ x L S) (hS : S ≤ S') : IsContinuation Γ x L S' :=
  ⟨h.diff, fun s hs => (h.bound s hs).trans (by linarith), h.real, h.char⟩

/-- The common part of the two constructions. -/
lemma isContinuation_of (Γ : Inst) {x : ℝ} (hx : 0 < x) (TG TH : ℂ → ℂ) (SG SH : ℝ)
    (hdG : DifferentiableOn ℂ TG (Metric.ball 0 (1 / 2)))
    (hdH : DifferentiableOn ℂ TH (Metric.ball 0 (1 / 2)))
    (hbG : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → ‖TG s‖ ≤ 3 / 4 * SG)
    (hbH : ∀ s : ℂ, ‖s‖ ≤ 1 / 4 → ‖TH s‖ ≤ 3 / 4 * SH)
    (hreal : ∀ r : ℝ, TH (r : ℂ) - TG (r : ℂ)
      = ((Real.log (Γ.FH.eval (x * Real.exp r) / Γ.FH.eval x)
          - Real.log (Γ.FG.eval (x * Real.exp r) / Γ.FG.eval x) : ℝ) : ℂ))
    (hchar : ∀ t : ℝ, |t| < 1 / 2 →
      pchar Γ.FG x t * Complex.exp (TH ((t : ℂ) * Complex.I))
        = pchar Γ.FH x t * Complex.exp (TG ((t : ℂ) * Complex.I))) :
    IsContinuation Γ x (fun s => (Γ.deficit x : ℂ) + TH s - TG s) (SG + SH) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((differentiableOn_const _).add hdH).sub hdG
  · intro s hs
    have e : (Γ.deficit x : ℂ) + TH s - TG s - (Γ.deficit x : ℂ) = TH s - TG s := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hbG s hs, hbH s hs])
  · intro r _
    have hy : 0 ≤ x * Real.exp r := mul_nonneg hx.le (Real.exp_pos r).le
    have hGx := (Γ.FG_eval_pos hx.le).ne'
    have hHx := (Γ.FH_eval_pos hx.le).ne'
    have hGy := (Γ.FG_eval_pos hy).ne'
    have hHy := (Γ.FH_eval_pos hy).ne'
    rw [add_sub_assoc, hreal r, ← Complex.ofReal_add]
    congr 1
    unfold Inst.deficit
    rw [Real.log_div hHx hGx, Real.log_div hHy hHx, Real.log_div hGy hGx, Real.log_div hHy hGy]
    ring
  · intro t ht
    have h := hchar t ht
    have e : (Γ.deficit x : ℂ)
        - ((Γ.deficit x : ℂ) + TH ((t : ℂ) * Complex.I) - TG ((t : ℂ) * Complex.I))
        = TG ((t : ℂ) * Complex.I) - TH ((t : ℂ) * Complex.I) := by ring
    rw [e, Complex.exp_sub, mul_div_assoc', ← h, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]

/-- The forward continuation, of mass `μ_G + μ_H`. -/
theorem exists_continuation_fwd (Γ : Inst) {x : ℝ} (hx : 0 < x) :
    ∃ L : ℂ → ℂ, IsContinuation Γ x L (pmean Γ.FG x + pmean Γ.FH x) := by
  obtain ⟨lG, hlG, hFG⟩ := Γ.exists_factor_FG
  obtain ⟨lH, hlH, hFH⟩ := Γ.exists_factor_FH
  have hG0 : ∀ i, 0 ≤ lG i := fun i => (hlG i).1
  have hH0 : ∀ i, 0 ≤ lH i := fun i => (hlH i).1.le
  refine ⟨_, isContinuation_of Γ hx (trialSum fun i => prob (lG i) x)
    (trialSum fun i => prob (lH i) x) _ _
    (differentiableOn_trialSum (prob_mem hG0 hx.le))
    (differentiableOn_trialSum (prob_mem hH0 hx.le)) ?_ ?_ ?_ ?_⟩
  · intro s hs
    rw [hFG, pmean_prod_linear (fun i _ => hG0 i) hx.le]
    exact norm_trialSum_le (prob_mem hG0 hx.le) hs
  · intro s hs
    rw [hFH, pmean_prod_linear (fun i _ => hH0 i) hx.le]
    exact norm_trialSum_le (prob_mem hH0 hx.le) hs
  · intro r
    rw [trialSum_ofReal (prob_mem hH0 hx.le), trialSum_ofReal (prob_mem hG0 hx.le),
      real_fwd hH0 hx.le, real_fwd hG0 hx.le, ← hFG, ← hFH, ← Complex.ofReal_sub]
  · intro t ht
    have h1 := pchar_fwd hG0 hx.le ht
    have h2 := pchar_fwd hH0 hx.le ht
    rw [← hFG] at h1
    rw [← hFH] at h2
    rw [h1, h2, mul_comm]

/-- The backward continuation, of mass `(N - μ_G) + (N - μ_H)`. -/
theorem exists_continuation_bwd (Γ : Inst) {x : ℝ} (hx : 0 < x) :
    ∃ L : ℂ → ℂ,
      IsContinuation Γ x L (((Γ.N : ℝ) - pmean Γ.FG x) + ((Γ.N : ℝ) - pmean Γ.FH x)) := by
  obtain ⟨lG, hlG, hFG⟩ := Γ.exists_factor_FG
  obtain ⟨lH, hlH, hFH⟩ := Γ.exists_factor_FH
  have hG0 : ∀ i, 0 ≤ lG i := fun i => (hlG i).1
  have hH0 : ∀ i, 0 ≤ lH i := fun i => (hlH i).1.le
  have hneg : Set.MapsTo (fun s : ℂ => -s) (Metric.ball (0 : ℂ) (1 / 2))
      (Metric.ball (0 : ℂ) (1 / 2)) := by
    intro s hs
    rw [mem_ball_zero_iff] at hs ⊢
    rwa [norm_neg]
  refine ⟨_, isContinuation_of Γ hx (fun s => trialSum (fun i => 1 - prob (lG i) x) (-s))
    (fun s => trialSum (fun i => 1 - prob (lH i) x) (-s)) _ _
    ((differentiableOn_trialSum (one_sub_prob_mem hG0 hx.le)).comp
      (differentiableOn_neg _) hneg)
    ((differentiableOn_trialSum (one_sub_prob_mem hH0 hx.le)).comp
      (differentiableOn_neg _) hneg) ?_ ?_ ?_ ?_⟩
  · intro s hs
    rw [hFG, card_sub_pmean hG0 hx.le]
    exact norm_trialSum_le (one_sub_prob_mem hG0 hx.le) (by rwa [norm_neg])
  · intro s hs
    rw [hFH, card_sub_pmean hH0 hx.le]
    exact norm_trialSum_le (one_sub_prob_mem hH0 hx.le) (by rwa [norm_neg])
  · intro r
    have e : -(r : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; rfl
    rw [e, trialSum_ofReal (one_sub_prob_mem hH0 hx.le),
      trialSum_ofReal (one_sub_prob_mem hG0 hx.le), real_bwd hH0 hx.le, real_bwd hG0 hx.le,
      ← hFG, ← hFH, ← Complex.ofReal_sub]
    congr 1
    ring
  · intro t ht
    have h1 := pchar_bwd hG0 hx.le ht
    have h2 := pchar_bwd hH0 hx.le ht
    rw [← hFG] at h1
    rw [← hFH] at h2
    rw [h1, h2]
    ring

/-! ### The orientation (`proof.md`, line 313) -/

/-- `μ_G ≤ μ_H` at every positive activity. -/
lemma pmean_FG_le (Γ : Inst) {x : ℝ} (hx : 0 < x) : pmean Γ.FG x ≤ pmean Γ.FH x := by
  have h := oneBlock_eval_nonneg oneBlockCoeffNonneg Γ hx.le
  have hG := Γ.FG_eval_pos hx.le
  have hH := Γ.FH_eval_pos hx.le
  have e : pmean Γ.FH x - pmean Γ.FG x
      = x * ((derivative Γ.FH).eval x * Γ.FG.eval x - Γ.FH.eval x * (derivative Γ.FG).eval x)
          / (Γ.FH.eval x * Γ.FG.eval x) := by
    unfold pmean
    field_simp
  have h2 : 0 ≤ pmean Γ.FH x - pmean Γ.FG x := by
    rw [e]
    exact div_nonneg (mul_nonneg hx.le h) (mul_pos hH hG).le
  linarith

/-- The expected number of vacancies of `G` is at most `2 D + 2 (N - μ_H)`.  (The source has
`D + (e - 1)(N - μ_H)`, from the interval `[x/e, x]`; here the interval is `[x/2, x]` and the
mean value theorem replaces the integral.) -/
lemma vac_FG_le (Γ : Inst) {x : ℝ} (hx : 0 < x) :
    (Γ.N : ℝ) - pmean Γ.FG x ≤ 2 * Γ.deficit x + 2 * ((Γ.N : ℝ) - pmean Γ.FH x) := by
  have h30 := oneBlockCoeffNonneg
  have hx2 : x / 2 < x := by linarith
  obtain ⟨y, hy, hslope⟩ := exists_hasDerivAt_eq_slope Γ.deficit (fun y => Γ.meanGap y / y) hx2
    (fun y hy => (hasDerivAt_deficit Γ (by linarith [hy.1] : 0 < y)).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_deficit Γ (by linarith [hy.1] : 0 < y))
  have hy0 : 0 < y := by linarith [hy.1]
  have hD2 := deficit_nonneg h30 Γ (by linarith : (0 : ℝ) ≤ x / 2)
  have hD := deficit_nonneg h30 Γ hx.le
  -- the mean gap at `y` is at most `2 D(x)`
  have hgap : Γ.meanGap y ≤ 2 * Γ.deficit x := by
    have h1 : Γ.meanGap y = y * ((Γ.deficit x - Γ.deficit (x / 2)) / (x - x / 2)) := by
      rw [← hslope]
      field_simp
    have h2 : y * ((Γ.deficit x - Γ.deficit (x / 2)) / (x - x / 2))
        = (y / x) * (2 * (Γ.deficit x - Γ.deficit (x / 2))) := by
      field_simp
      ring
    rw [h1, h2]
    have h3 : y / x ≤ 1 := (div_le_one hx).mpr hy.2.le
    have h4 : 0 ≤ y / x := (div_pos hy0 hx).le
    nlinarith
  -- monotonicity of the mean of `G`
  have hmono : pmean Γ.FG y ≤ pmean Γ.FG x :=
    (factored_FG Γ).monotoneOn_pmean (Set.mem_Ici.mpr hy0.le) (Set.mem_Ici.mpr hx.le) hy.2.le
  -- the vacancies of the benchmark at `y`
  have hvacH : (Γ.N : ℝ) - pmean Γ.FH y ≤ 2 * ((Γ.N : ℝ) - pmean Γ.FH x) := by
    obtain ⟨lH, hlH, hFH⟩ := Γ.exists_factor_FH
    have hH0 : ∀ i, 0 ≤ lH i := fun i => (hlH i).1.le
    rw [hFH, card_sub_pmean hH0 hy0.le, card_sub_pmean hH0 hx.le, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_sub_prob (hH0 i) hy0.le, one_sub_prob (hH0 i) hx.le]
    have h1 := one_add_pos (hH0 i) hy0.le
    have h2 := one_add_pos (hH0 i) hx.le
    rw [div_le_iff₀ h1]
    have e : 2 * (1 / (1 + lH i * x)) * (1 + lH i * y)
        = 2 * (1 + lH i * y) / (1 + lH i * x) := by ring
    rw [e, le_div_iff₀ h2]
    have h3 := mul_le_mul_of_nonneg_left hy.1.le (hH0 i)
    linarith
  have hdef : Γ.meanGap y = pmean Γ.FH y - pmean Γ.FG y := rfl
  linarith

/-- At a saddle there is a continuation of mass `2 D + 3 m`, `m = min(k, N - k)`. -/
theorem exists_continuation_saddle (Γ : Inst) {k : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x) :
    ∃ L : ℂ → ℂ, IsContinuation Γ x L (2 * Γ.deficit x + 3 * Γ.mIn k) := by
  obtain ⟨hx, hk⟩ := hs
  have hD := deficit_nonneg oneBlockCoeffNonneg Γ hx.le
  have hm0 : 0 ≤ Γ.mIn k := Nat.cast_nonneg _
  have hkN : (k : ℝ) ≤ Γ.N := by
    rw [← hk]
    exact (factored_FH Γ).pmean_le hx.le
  have hkN' : k ≤ Γ.N := by exact_mod_cast hkN
  rcases le_or_gt k (Γ.N - k) with hcase | hcase
  · obtain ⟨L, hL⟩ := exists_continuation_fwd Γ hx
    refine ⟨L, hL.mono ?_⟩
    have hm : Γ.mIn k = k := by rw [Inst.mIn, Nat.min_eq_left hcase]
    have h1 := pmean_FG_le Γ hx
    rw [hm]
    linarith
  · obtain ⟨L, hL⟩ := exists_continuation_bwd Γ hx
    refine ⟨L, hL.mono ?_⟩
    have hm : Γ.mIn k = (Γ.N : ℝ) - k := by
      rw [Inst.mIn, Nat.min_eq_right hcase.le, Nat.cast_sub hkN']
    have h1 := vac_FG_le Γ hx
    rw [hm]
    linarith

end UpperMatching.LargeDef
