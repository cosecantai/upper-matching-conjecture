import UpperMatching.Interior.Assembly
import UpperMatching.Interior.Section3
import UpperMatching.Interior.PoissonMass

/-!
# Theorem 5.2, deficits bounded above (`proof.md`, E.2, lines 577–583)

`boundedDeficit : BoundedDeficit`: on a sequence of saddles with a constant number `s₀ ≥ 1` of
vacancies, `r → ∞` and `D(x) ≤ D₁`, the integral of `|φ_H - φ_G|` over `[-π, π]` tends to `0`.

Notation: `q_{Aj} = 1 / (1 + λ_j x)` are the vacancy probabilities of `A ∈ {G, H}`,
`L_A(v) = ∑_j log(1 + v q_{Aj})` (`Lsum`) is the logarithm of the generating polynomial of the
vacancy count at `u = 1 + v`, `m_A = ∑ q_{Aj}` and `Q_A = ∑ q_{Aj}²`.

* `log_ratio_div`: `D(x / (1 + v)) = D(x) + L_H(v) - L_G(v)` for `v ≥ 0`.  By the one-block
  inequality (`deficit_nonneg`, `deficit_mono`), `L_G - L_H ≤ D(x)` on `[0, ∞)` and `L_G - L_H`
  is nondecreasing there (`Lsum_sub_le`, `Lsum_sub_mono`).
* From these two facts alone (section `Core`): `m_H - Q_H ≤ m_G ≤ 2 (D + m_H)`,
  `q_{Gj} ≤ 2 exp(D + v² Q_H) / v` and `m_G - m_H ≤ D / v + v Q_G` for every `v > 0`.
* With `m_H = s₀`, `Q_H ≤ s₀² / r` and `v = √r`, `v = √√r` (`core_bounds`):
  `Q_G ≤ K / √r` and `|m_G - s₀| ≤ (D + K) / √√r + s₀² / r`, `K = 4 exp(D + s₀²) (D + s₀)`.
* Each characteristic function is within `8 Q_A` of `e^{iNt} exp((e^{-it} - 1) m_A)`
  (`norm_pchar_sub_le`), which gives the explicit bound `norm_pchar_FH_sub_FG_le`.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace Poisson

open _root_.UpperMatching.Bernoulli

/-! ### Real estimates for the logarithm of the generating polynomial -/

/-- `L(v) = ∑ log(1 + v q_i)`: the logarithm of the generating polynomial `∏ (1 + (u - 1) q_i)`
of the vacancy count at `u = 1 + v`. -/
noncomputable def Lsum {ι : Type*} (s : Finset ι) (q : ι → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ s, Real.log (1 + v * q i)

section Lsum

variable {ι : Type*} {s : Finset ι} {q : ι → ℝ}

lemma Lsum_zero : Lsum s q 0 = 0 := by simp [Lsum]

/-- `L(v) ≤ v m`. -/
lemma Lsum_le (hq : ∀ i ∈ s, 0 ≤ q i) {v : ℝ} (hv : 0 ≤ v) :
    Lsum s q v ≤ v * ∑ i ∈ s, q i := by
  rw [Lsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hy : 0 ≤ v * q i := mul_nonneg hv (hq i hi)
  have := Real.log_le_sub_one_of_pos (x := 1 + v * q i) (by linarith)
  linarith

/-- `v m - v² Q ≤ L(v)`. -/
lemma le_Lsum (hq : ∀ i ∈ s, 0 ≤ q i) {v : ℝ} (hv : 0 ≤ v) :
    v * ∑ i ∈ s, q i - v ^ 2 * ∑ i ∈ s, q i ^ 2 ≤ Lsum s q v := by
  rw [Lsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hy : 0 ≤ v * q i := mul_nonneg hv (hq i hi)
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + v * q i) (by linarith)
  have h2 : 1 - (1 + v * q i)⁻¹ - (v * q i - v ^ 2 * q i ^ 2)
      = (v * q i) ^ 3 / (1 + v * q i) := by
    have : (1 + v * q i) ≠ 0 := by linarith
    field_simp
    ring
  have h3 : 0 ≤ (v * q i) ^ 3 / (1 + v * q i) := by positivity
  linarith

/-- `m / 2 ≤ L(1)` when all `q_i ≤ 1`. -/
lemma half_le_Lsum_one (h0 : ∀ i ∈ s, 0 ≤ q i) (h1 : ∀ i ∈ s, q i ≤ 1) :
    (∑ i ∈ s, q i) / 2 ≤ Lsum s q 1 := by
  rw [Lsum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hq0 := h0 i hi
  have hq1 := h1 i hi
  rw [one_mul]
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + q i) (by linarith)
  have h2 : 1 - (1 + q i)⁻¹ - q i / 2 = q i * (1 - q i) / (2 * (1 + q i)) := by
    have : (1 + q i) ≠ 0 := by linarith
    field_simp
    ring
  have h3 : 0 ≤ q i * (1 - q i) / (2 * (1 + q i)) :=
    div_nonneg (mul_nonneg hq0 (by linarith)) (by linarith)
  linarith

end Lsum

/-- `0 ≤ 2 log(1 + w) - log(1 + 2w)` for `w ≥ 0`. -/
lemma gfun_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ 2 * Real.log (1 + w) - Real.log (1 + 2 * w) := by
  have h : Real.log (1 + 2 * w) ≤ Real.log ((1 + w) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith [sq_nonneg w])
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- `2 log(1 + w) - log(1 + 2w) ≤ w²` for `w ≥ 0`. -/
lemma gfun_le_sq {w : ℝ} (hw : 0 ≤ w) : 2 * Real.log (1 + w) - Real.log (1 + 2 * w) ≤ w ^ 2 := by
  have h1 : (0 : ℝ) < 1 + w := by linarith
  have h2 : (0 : ℝ) < 1 + 2 * w := by linarith
  have h := Real.log_le_sub_one_of_pos (x := (1 + w) ^ 2 / (1 + 2 * w)) (by positivity)
  rw [Real.log_div (by positivity) h2.ne', Real.log_pow] at h
  have h3 : (1 + w) ^ 2 / (1 + 2 * w) - 1 ≤ w ^ 2 := by
    rw [div_sub_one h2.ne', div_le_iff₀ h2]
    nlinarith [sq_nonneg w, mul_nonneg hw (sq_nonneg w)]
  push_cast at h
  linarith

/-- `log(w / 2) ≤ 2 log(1 + w) - log(1 + 2w)` for `w > 0`. -/
lemma log_half_le_gfun {w : ℝ} (hw : 0 < w) :
    Real.log (w / 2) ≤ 2 * Real.log (1 + w) - Real.log (1 + 2 * w) := by
  have h1 : (0 : ℝ) < 1 + w := by linarith
  have h2 : (0 : ℝ) < 1 + 2 * w := by linarith
  have h : Real.log (w / 2) ≤ Real.log ((1 + w) ^ 2 / (1 + 2 * w)) :=
    Real.log_le_log (by positivity) (by
      rw [le_div_iff₀ h2]
      nlinarith [sq_nonneg w])
  rw [Real.log_div (by positivity) h2.ne', Real.log_pow] at h
  push_cast at h
  exact h

/-- If `2 log(1 + w) - log(1 + 2w) ≤ B` then `w ≤ 2 e^B`. -/
lemma le_of_gfun_le {w B : ℝ} (hw : 0 ≤ w)
    (h : 2 * Real.log (1 + w) - Real.log (1 + 2 * w) ≤ B) : w ≤ 2 * Real.exp B := by
  rcases hw.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h1 := (log_half_le_gfun h0).trans h
    rw [Real.log_le_iff_le_exp (by positivity)] at h1
    linarith

/-! ### Consequences of the two inequalities `L_G - L_H ≤ D` and `L_G - L_H` nondecreasing -/

section Core

variable {ι κ : Type*} {sG : Finset ι} {sH : Finset κ} {qG : ι → ℝ} {qH : κ → ℝ} {D : ℝ}

/-- `m_H - Q_H ≤ m_G`. -/
lemma core_mean_ge (hG0 : ∀ i ∈ sG, 0 ≤ qG i) (hH0 : ∀ i ∈ sH, 0 ≤ qH i)
    (h2 : ∀ v w : ℝ, 0 ≤ v → v ≤ w →
      Lsum sG qG v - Lsum sH qH v ≤ Lsum sG qG w - Lsum sH qH w) :
    ∑ i ∈ sH, qH i - ∑ i ∈ sH, qH i ^ 2 ≤ ∑ i ∈ sG, qG i := by
  have h := h2 0 1 le_rfl zero_le_one
  rw [Lsum_zero, Lsum_zero] at h
  have hG := Lsum_le hG0 (v := 1) zero_le_one
  have hH := le_Lsum hH0 (v := 1) zero_le_one
  rw [one_mul] at hG
  rw [one_mul, one_pow, one_mul] at hH
  linarith

/-- `m_G ≤ 2 (D + m_H)`. -/
lemma core_mean_le (hG0 : ∀ i ∈ sG, 0 ≤ qG i) (hG1 : ∀ i ∈ sG, qG i ≤ 1)
    (hH0 : ∀ i ∈ sH, 0 ≤ qH i)
    (h1 : ∀ v : ℝ, 0 ≤ v → Lsum sG qG v - Lsum sH qH v ≤ D) :
    ∑ i ∈ sG, qG i ≤ 2 * (D + ∑ i ∈ sH, qH i) := by
  have h := h1 1 zero_le_one
  have hG := half_le_Lsum_one hG0 hG1
  have hH := Lsum_le hH0 (v := 1) zero_le_one
  rw [one_mul] at hH
  linarith

/-- `q_{Gj} ≤ 2 exp(D + v² Q_H) / v` for every `v > 0`. -/
lemma core_vac_le (hG0 : ∀ i ∈ sG, 0 ≤ qG i) (hH0 : ∀ i ∈ sH, 0 ≤ qH i)
    (h1 : ∀ v : ℝ, 0 ≤ v → Lsum sG qG v - Lsum sH qH v ≤ D)
    (h2 : ∀ v w : ℝ, 0 ≤ v → v ≤ w →
      Lsum sG qG v - Lsum sH qH v ≤ Lsum sG qG w - Lsum sH qH w)
    {v : ℝ} (hv : 0 < v) {j : ι} (hj : j ∈ sG) :
    qG j ≤ 2 * Real.exp (D + v ^ 2 * ∑ i ∈ sH, qH i ^ 2) / v := by
  have ha := h1 v hv.le
  have hb := h2 v (2 * v) hv.le (by linarith)
  -- the two sums of `g(v q) = 2 log(1 + v q) - log(1 + 2 v q)`
  have eG : 2 * Lsum sG qG v - Lsum sG qG (2 * v)
      = ∑ i ∈ sG, (2 * Real.log (1 + v * qG i) - Real.log (1 + 2 * (v * qG i))) := by
    rw [Lsum, Lsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  have eH : 2 * Lsum sH qH v - Lsum sH qH (2 * v)
      = ∑ i ∈ sH, (2 * Real.log (1 + v * qH i) - Real.log (1 + 2 * (v * qH i))) := by
    rw [Lsum, Lsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  have hHle : 2 * Lsum sH qH v - Lsum sH qH (2 * v) ≤ v ^ 2 * ∑ i ∈ sH, qH i ^ 2 := by
    rw [eH, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := gfun_le_sq (mul_nonneg hv.le (hH0 i hi))
    rw [mul_pow] at this
    exact this
  have hGge : 2 * Real.log (1 + v * qG j) - Real.log (1 + 2 * (v * qG j))
      ≤ 2 * Lsum sG qG v - Lsum sG qG (2 * v) := by
    rw [eG]
    exact Finset.single_le_sum
      (f := fun i => 2 * Real.log (1 + v * qG i) - Real.log (1 + 2 * (v * qG i)))
      (fun i hi => gfun_nonneg (mul_nonneg hv.le (hG0 i hi))) hj
  have hfin : 2 * Real.log (1 + v * qG j) - Real.log (1 + 2 * (v * qG j))
      ≤ D + v ^ 2 * ∑ i ∈ sH, qH i ^ 2 := by linarith
  have h3 := le_of_gfun_le (mul_nonneg hv.le (hG0 j hj)) hfin
  rw [le_div_iff₀ hv]
  linarith

/-- `m_G - m_H ≤ D / v + v Q_G` for every `v > 0`. -/
lemma core_mean_sub_le (hG0 : ∀ i ∈ sG, 0 ≤ qG i) (hH0 : ∀ i ∈ sH, 0 ≤ qH i)
    (h1 : ∀ v : ℝ, 0 ≤ v → Lsum sG qG v - Lsum sH qH v ≤ D) {v : ℝ} (hv : 0 < v) :
    ∑ i ∈ sG, qG i - ∑ i ∈ sH, qH i ≤ D / v + v * ∑ i ∈ sG, qG i ^ 2 := by
  have ha := h1 v hv.le
  have hG := le_Lsum hG0 hv.le
  have hH := Lsum_le hH0 hv.le
  have h : v * (∑ i ∈ sG, qG i - ∑ i ∈ sH, qH i) ≤ v * (D / v + v * ∑ i ∈ sG, qG i ^ 2) := by
    have e : v * (D / v + v * ∑ i ∈ sG, qG i ^ 2) = D + v ^ 2 * ∑ i ∈ sG, qG i ^ 2 := by
      field_simp
    rw [e]
    linarith
  exact le_of_mul_le_mul_left h hv

/-- The quantitative conclusion: if moreover `m_H = σ`, `Q_H ≤ σ² / R` with `R ≥ 1` and `D ≥ 0`,
then, with `K = 4 exp(D + σ²) (D + σ)`,
`Q_G ≤ K / √R` and `|m_G - σ| ≤ (D + K) / √√R + σ² / R`. -/
lemma core_bounds (hG0 : ∀ i ∈ sG, 0 ≤ qG i) (hG1 : ∀ i ∈ sG, qG i ≤ 1)
    (hH0 : ∀ i ∈ sH, 0 ≤ qH i)
    (h1 : ∀ v : ℝ, 0 ≤ v → Lsum sG qG v - Lsum sH qH v ≤ D)
    (h2 : ∀ v w : ℝ, 0 ≤ v → v ≤ w →
      Lsum sG qG v - Lsum sH qH v ≤ Lsum sG qG w - Lsum sH qH w)
    {σ R : ℝ} (hD : 0 ≤ D) (hσ : 0 ≤ σ) (hR : 1 ≤ R) (hm : ∑ i ∈ sH, qH i = σ)
    (hQ : ∑ i ∈ sH, qH i ^ 2 ≤ σ ^ 2 / R) :
    ∑ i ∈ sG, qG i ^ 2 ≤ 4 * Real.exp (D + σ ^ 2) * (D + σ) / √R ∧
      |∑ i ∈ sG, qG i - σ|
        ≤ (D + 4 * Real.exp (D + σ ^ 2) * (D + σ)) / √(√R) + σ ^ 2 / R := by
  have hR0 : 0 < R := by linarith
  have hsR : 0 < √R := Real.sqrt_pos.mpr hR0
  have hssR : 0 < √(√R) := Real.sqrt_pos.mpr hsR
  have hsq : √R ^ 2 = R := Real.sq_sqrt hR0.le
  have hssq : √(√R) * √(√R) = √R := Real.mul_self_sqrt hsR.le
  set mG : ℝ := ∑ i ∈ sG, qG i with hmG
  set QG : ℝ := ∑ i ∈ sG, qG i ^ 2 with hQG
  set E : ℝ := Real.exp (D + σ ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hmG0 : 0 ≤ mG := Finset.sum_nonneg hG0
  have hM : mG ≤ 2 * (D + σ) := by
    have := core_mean_le hG0 hG1 hH0 h1
    rwa [hm] at this
  -- every vacancy probability of `G` is at most `2 E / √R`
  have hmax : ∀ j ∈ sG, qG j ≤ 2 * E / √R := by
    intro j hj
    refine (core_vac_le hG0 hH0 h1 h2 hsR hj).trans ?_
    rw [hsq]
    have h3 : R * ∑ i ∈ sH, qH i ^ 2 ≤ σ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hQ hR0.le
      rwa [mul_div_cancel₀ _ hR0.ne'] at this
    have h4 : Real.exp (D + R * ∑ i ∈ sH, qH i ^ 2) ≤ E :=
      Real.exp_le_exp.mpr (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) hsR.le
  have hQGle : QG ≤ 4 * E * (D + σ) / √R := by
    calc QG ≤ ∑ i ∈ sG, qG i * (2 * E / √R) :=
          Finset.sum_le_sum fun i hi => by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hmax i hi) (hG0 i hi)
      _ = mG * (2 * E / √R) := by rw [← Finset.sum_mul]
      _ ≤ 2 * (D + σ) * (2 * E / √R) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 4 * E * (D + σ) / √R := by ring
  refine ⟨hQGle, ?_⟩
  have hup : mG - σ ≤ (D + 4 * E * (D + σ)) / √(√R) := by
    have h := core_mean_sub_le hG0 hH0 h1 hssR
    rw [hm] at h
    have h5 : √(√R) * QG ≤ 4 * E * (D + σ) / √(√R) := by
      have h6 := mul_le_mul_of_nonneg_left hQGle hssR.le
      refine h6.trans (le_of_eq ?_)
      rw [mul_div_assoc', div_eq_div_iff hsR.ne' hssR.ne']
      linear_combination (4 * E * (D + σ)) * hssq
    have e : (D + 4 * E * (D + σ)) / √(√R) = D / √(√R) + 4 * E * (D + σ) / √(√R) := by ring
    rw [e]
    linarith
  have hlow : -(σ ^ 2 / R) ≤ mG - σ := by
    have := core_mean_ge hG0 hH0 h2
    rw [hm] at this
    linarith
  have hpos1 : 0 ≤ (D + 4 * E * (D + σ)) / √(√R) := by positivity
  have hpos2 : 0 ≤ σ ^ 2 / R := by positivity
  rw [abs_le]
  constructor <;> linarith

end Core

/-! ### The deficit at the activity `x / (1 + v)` -/

/-- `P(x / (1 + v)) = P(x) ∏ (1 + v q_i) / (1 + v)^{|s|}` for `P = ∏ (1 + λ_i X)`. -/
lemma eval_prod_linear_div {ι : Type*} (s : Finset ι) (l : ι → ℝ) (hl : ∀ i ∈ s, 0 ≤ l i)
    {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    (∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval (x / (1 + v))
      = (∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval x * (∏ i ∈ s, (1 + v * vacp (l i) x))
        / (1 + v) ^ #s := by
  rw [eval_prod_linear, eval_prod_linear, ← Finset.prod_mul_distrib, ← Finset.prod_const,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h1 : (1 + l i * x) ≠ 0 := (one_add_pos (hl i hi) hx).ne'
  have h2 : (1 + v) ≠ 0 := by linarith
  rw [vacp_eq (hl i hi) hx]
  field_simp
  ring

/-- For two products with the same number of factors,
`log (P(y) / P'(y))` at `y = x / (1 + v)` is `log (P(x) / P'(x)) + L_P(v) - L_{P'}(v)`. -/
lemma log_ratio_div {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (l : ι → ℝ) (l' : κ → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hl' : ∀ i ∈ s', 0 ≤ l' i) (hcard : #s = #s') {x v : ℝ}
    (hx : 0 ≤ x) (hv : 0 ≤ v) :
    Real.log ((∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval (x / (1 + v))
        / (∏ i ∈ s', (1 + C (l' i) * X : ℝ[X])).eval (x / (1 + v)))
      = Real.log ((∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval x
          / (∏ i ∈ s', (1 + C (l' i) * X : ℝ[X])).eval x)
        + Lsum s (fun i => vacp (l i) x) v - Lsum s' (fun i => vacp (l' i) x) v := by
  have hA := eval_prod_linear_pos hl hx
  have hB := eval_prod_linear_pos hl' hx
  have hfac : ∀ i ∈ s, 0 < 1 + v * vacp (l i) x := fun i hi => by
    have := mul_nonneg hv (vacp_nonneg (hl i hi) hx)
    linarith
  have hfac' : ∀ i ∈ s', 0 < 1 + v * vacp (l' i) x := fun i hi => by
    have := mul_nonneg hv (vacp_nonneg (hl' i hi) hx)
    linarith
  have hP : 0 < ∏ i ∈ s, (1 + v * vacp (l i) x) := Finset.prod_pos hfac
  have hP' : 0 < ∏ i ∈ s', (1 + v * vacp (l' i) x) := Finset.prod_pos hfac'
  have hu : (0 : ℝ) < (1 + v) ^ #s' := by positivity
  rw [eval_prod_linear_div s l hl hx hv, eval_prod_linear_div s' l' hl' hx hv, hcard]
  have e : (∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval x * (∏ i ∈ s, (1 + v * vacp (l i) x))
        / (1 + v) ^ #s'
      / ((∏ i ∈ s', (1 + C (l' i) * X : ℝ[X])).eval x * (∏ i ∈ s', (1 + v * vacp (l' i) x))
        / (1 + v) ^ #s')
      = (∏ i ∈ s, (1 + C (l i) * X : ℝ[X])).eval x / (∏ i ∈ s', (1 + C (l' i) * X : ℝ[X])).eval x
        * ((∏ i ∈ s, (1 + v * vacp (l i) x)) / ∏ i ∈ s', (1 + v * vacp (l' i) x)) := by
    field_simp
  rw [e, Real.log_mul (div_pos hA hB).ne' (div_pos hP hP').ne', Real.log_div hP.ne' hP'.ne',
    Real.log_prod (fun i hi => (hfac i hi).ne'), Real.log_prod (fun i hi => (hfac' i hi).ne')]
  simp only [Lsum]
  ring

section Instance

variable (Γ : Inst) {ι κ : Type*} [Fintype ι] [Fintype κ] {lG : ι → ℝ} {lH : κ → ℝ} {x : ℝ}

/-- `D(x / (1 + v)) = D(x) + L_H(v) - L_G(v)`. -/
lemma deficit_div (hlG : ∀ i, 0 ≤ lG i) (hlH : ∀ i, 0 ≤ lH i)
    (hFG : Γ.FG = ∏ i, (1 + C (lG i) * X)) (hFH : Γ.FH = ∏ i, (1 + C (lH i) * X))
    (hcard : Fintype.card κ = Fintype.card ι) (hx : 0 ≤ x) {v : ℝ} (hv : 0 ≤ v) :
    Γ.deficit (x / (1 + v)) = Γ.deficit x + Lsum Finset.univ (fun i => vacp (lH i) x) v
      - Lsum Finset.univ (fun i => vacp (lG i) x) v := by
  unfold Inst.deficit
  rw [hFG, hFH]
  exact log_ratio_div Finset.univ Finset.univ lH lG (fun i _ => hlH i) (fun i _ => hlG i)
    (by rw [Finset.card_univ, Finset.card_univ, hcard]) hx hv

/-- `L_G(v) - L_H(v) ≤ D(x)` for `v ≥ 0` (the deficit is nonnegative). -/
lemma Lsum_sub_le (hlG : ∀ i, 0 ≤ lG i) (hlH : ∀ i, 0 ≤ lH i)
    (hFG : Γ.FG = ∏ i, (1 + C (lG i) * X)) (hFH : Γ.FH = ∏ i, (1 + C (lH i) * X))
    (hcard : Fintype.card κ = Fintype.card ι) (hx : 0 ≤ x) {v : ℝ} (hv : 0 ≤ v) :
    Lsum Finset.univ (fun i => vacp (lG i) x) v - Lsum Finset.univ (fun i => vacp (lH i) x) v
      ≤ Γ.deficit x := by
  have h := deficit_div Γ hlG hlH hFG hFH hcard hx hv
  have h0 := deficit_nonneg oneBlockCoeffNonneg Γ
    (div_nonneg hx (by linarith) : 0 ≤ x / (1 + v))
  linarith

/-- `L_G - L_H` is nondecreasing on `[0, ∞)` (the deficit is nondecreasing). -/
lemma Lsum_sub_mono (hlG : ∀ i, 0 ≤ lG i) (hlH : ∀ i, 0 ≤ lH i)
    (hFG : Γ.FG = ∏ i, (1 + C (lG i) * X)) (hFH : Γ.FH = ∏ i, (1 + C (lH i) * X))
    (hcard : Fintype.card κ = Fintype.card ι) (hx : 0 ≤ x) {v w : ℝ} (hv : 0 ≤ v)
    (hvw : v ≤ w) :
    Lsum Finset.univ (fun i => vacp (lG i) x) v - Lsum Finset.univ (fun i => vacp (lH i) x) v
      ≤ Lsum Finset.univ (fun i => vacp (lG i) x) w
        - Lsum Finset.univ (fun i => vacp (lH i) x) w := by
  have hw : 0 ≤ w := hv.trans hvw
  have h1 := deficit_div Γ hlG hlH hFG hFH hcard hx hv
  have h2 := deficit_div Γ hlG hlH hFG hFH hcard hx hw
  have h0 := deficit_mono oneBlockCoeffNonneg Γ
    (div_nonneg hx (by linarith) : 0 ≤ x / (1 + w))
    (div_le_div_of_nonneg_left hx (by linarith) (by linarith) : x / (1 + w) ≤ x / (1 + v))
  linarith

end Instance

/-- The explicit bound behind `BoundedDeficit`: at a saddle with `s₀ = N - k ≥ 1` vacancies and
`D(x) ≤ D₁`, with `K = 4 exp(D₁ + s₀²) (D₁ + s₀)`,
`|φ_H(x, t) - φ_G(x, t)| ≤ 12 s₀² / r + 8 K / √r + 4 (D₁ + K) / √√r` for every `t`. -/
theorem norm_pchar_FH_sub_FG_le (Γ : Inst) {k s₀ : ℕ} {x D₁ : ℝ} (hs : Γ.IsSaddle k x)
    (hk : k + s₀ = Γ.N) (hs₀ : 0 < s₀) (hD : Γ.deficit x ≤ D₁) (t : ℝ) :
    ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ 12 * (s₀ : ℝ) ^ 2 / Γ.r
        + 8 * (4 * Real.exp (D₁ + (s₀ : ℝ) ^ 2) * (D₁ + s₀)) / √(Γ.r : ℝ)
        + 4 * (D₁ + 4 * Real.exp (D₁ + (s₀ : ℝ) ^ 2) * (D₁ + s₀)) / √(√(Γ.r : ℝ)) := by
  have hx : 0 ≤ x := hs.1.le
  obtain ⟨lH, hlH, hFH, hsum, -, hsq⟩ := exists_factor_FH_blocks Γ hs hk hs₀
  obtain ⟨lG, hlG, hFG⟩ := Γ.exists_factor_FG
  have hlG0 : ∀ i, 0 ≤ lG i := fun i => (hlG i).1
  have hcard : Fintype.card (Fin Γ.r × Fin Γ.d) = Fintype.card (Fin Γ.N) := by
    rw [← Finset.card_univ, card_blocks, Fintype.card_fin]
  have hD0 : 0 ≤ D₁ := (deficit_nonneg oneBlockCoeffNonneg Γ hx).trans hD
  have hr : (1 : ℝ) ≤ Γ.r := by exact_mod_cast r_pos_of_vac Γ hk hs₀
  set qG : Fin Γ.N → ℝ := fun i => vacp (lG i) x with hqG
  set qH : Fin Γ.r × Fin Γ.d → ℝ := fun p => vacp (lH p) x with hqH
  have hG0 : ∀ i ∈ (Finset.univ : Finset (Fin Γ.N)), 0 ≤ qG i :=
    fun i _ => vacp_nonneg (hlG0 i) hx
  have hG1 : ∀ i ∈ (Finset.univ : Finset (Fin Γ.N)), qG i ≤ 1 :=
    fun i _ => vacp_le_one (hlG0 i) hx
  have hH0 : ∀ p ∈ (Finset.univ : Finset (Fin Γ.r × Fin Γ.d)), 0 ≤ qH p :=
    fun p _ => vacp_nonneg (hlH p) hx
  have h1 : ∀ v : ℝ, 0 ≤ v → Lsum Finset.univ qG v - Lsum Finset.univ qH v ≤ D₁ :=
    fun v hv => (Lsum_sub_le Γ hlG0 hlH hFG hFH hcard hx hv).trans hD
  have h2 : ∀ v w : ℝ, 0 ≤ v → v ≤ w → Lsum Finset.univ qG v - Lsum Finset.univ qH v
      ≤ Lsum Finset.univ qG w - Lsum Finset.univ qH w :=
    fun v w hv hvw => Lsum_sub_mono Γ hlG0 hlH hFG hFH hcard hx hv hvw
  obtain ⟨hQG, hmG⟩ := core_bounds hG0 hG1 hH0 h1 h2 hD0 (Nat.cast_nonneg s₀) hr hsum hsq
  set K : ℝ := 4 * Real.exp (D₁ + (s₀ : ℝ) ^ 2) * (D₁ + s₀) with hK
  set mG : ℝ := ∑ i, qG i with hmGdef
  set QG : ℝ := ∑ i, qG i ^ 2 with hQGdef
  -- the two characteristic functions against their Poisson counterparts
  have hcH := norm_pchar_sub_le (Finset.univ : Finset (Fin Γ.r × Fin Γ.d)) lH
    (fun p _ => hlH p) hx t
  have hcG := norm_pchar_sub_le (Finset.univ : Finset (Fin Γ.N)) lG (fun i _ => hlG0 i) hx t
  rw [← hFH, card_blocks, hsum] at hcH
  rw [← hFG, Finset.card_univ, Fintype.card_fin] at hcG
  set z : ℂ := Complex.exp (-(Complex.I * (t : ℂ))) with hz
  set E : ℂ := Complex.exp (Complex.I * (t : ℂ)) ^ Γ.N with hEdef
  have hznorm : ‖z‖ ≤ 1 := (norm_exp_neg_I_mul t).le
  have hEnorm : ‖E‖ = 1 := by rw [hEdef, norm_pow, norm_exp_I_mul, one_pow]
  -- the two Poisson characteristic functions
  have hexp : ‖E * Complex.exp ((z - 1) * ((s₀ : ℝ) : ℂ)) - E * Complex.exp ((z - 1) * (mG : ℂ))‖
      ≤ 4 * |mG - s₀| := by
    rw [← mul_sub, norm_mul, hEnorm, one_mul]
    refine (norm_exp_sub_exp_le (re_sub_one_mul_nonpos hznorm (Nat.cast_nonneg s₀))
      (re_sub_one_mul_nonpos hznorm (Finset.sum_nonneg hG0))).trans ?_
    have e : (z - 1) * ((s₀ : ℝ) : ℂ) - (z - 1) * (mG : ℂ)
        = (z - 1) * (((s₀ : ℝ) - mG : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have := mul_le_mul_of_nonneg_right (norm_sub_one_le_two hznorm) (abs_nonneg (mG - s₀))
    linarith
  have htri : ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ 8 * ∑ p, vacp (lH p) x ^ 2 + 8 * QG + 4 * |mG - s₀| := by
    have e : pchar Γ.FH x t - pchar Γ.FG x t
        = (pchar Γ.FH x t - E * Complex.exp ((z - 1) * ((s₀ : ℝ) : ℂ)))
          + (E * Complex.exp ((z - 1) * ((s₀ : ℝ) : ℂ)) - E * Complex.exp ((z - 1) * (mG : ℂ)))
          - (pchar Γ.FG x t - E * Complex.exp ((z - 1) * (mG : ℂ))) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (pchar Γ.FH x t - E * Complex.exp ((z - 1) * ((s₀ : ℝ) : ℂ)))
      (E * Complex.exp ((z - 1) * ((s₀ : ℝ) : ℂ)) - E * Complex.exp ((z - 1) * (mG : ℂ)))
    linarith
  -- collect the bounds
  have hR0 : (0 : ℝ) < Γ.r := by linarith
  have hsR : 0 < √(Γ.r : ℝ) := Real.sqrt_pos.mpr hR0
  have hssR : 0 < √(√(Γ.r : ℝ)) := Real.sqrt_pos.mpr hsR
  have e1 : 12 * (s₀ : ℝ) ^ 2 / Γ.r = 8 * ((s₀ : ℝ) ^ 2 / Γ.r) + 4 * ((s₀ : ℝ) ^ 2 / Γ.r) := by
    ring
  have e2 : 8 * K / √(Γ.r : ℝ) = 8 * (K / √(Γ.r : ℝ)) := by ring
  have e3 : 4 * (D₁ + K) / √(√(Γ.r : ℝ)) = 4 * ((D₁ + K) / √(√(Γ.r : ℝ))) := by ring
  rw [e1, e2, e3]
  linarith

end Poisson

open Poisson in
/-- Theorem 5.2, deficits bounded above (`proof.md`, lines 577–583).  The lower bound `η` on the
deficit is not used. -/
theorem boundedDeficit : BoundedDeficit := by
  intro s₀ hs₀ S k x hsad hk hr hbd
  obtain ⟨η, D₁, -, hev⟩ := hbd
  set K : ℝ := 4 * Real.exp (D₁ + (s₀ : ℝ) ^ 2) * (D₁ + s₀) with hK
  set B : ℝ → ℝ := fun R => 12 * (s₀ : ℝ) ^ 2 / R + 8 * K / √R + 4 * (D₁ + K) / √(√R) with hB
  have hR : Tendsto (fun n => ((S n).r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => 12 * (s₀ : ℝ) ^ 2 / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ => 8 * K / √R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h3 : Tendsto (fun R : ℝ => 4 * (D₁ + K) / √(√R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
    have h := (h1.add h2).add h3
    simpa using h
  have hlim : Tendsto (fun n => 2 * π * B ((S n).r : ℝ)) atTop (𝓝 0) := by
    have h := (hBlim.comp hR).const_mul (2 * π)
    rwa [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => fourierJ_nonneg (S n) (x n)) ?_ hlim
  filter_upwards [hev] with n hn
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := B ((S n).r : ℝ))
    (f := fun t : ℝ => ‖pchar (S n).FH (x n) t - pchar (S n).FG (x n) t‖)
    (fun t _ => by
      rw [norm_norm]
      exact norm_pchar_FH_sub_FG_le (S n) (hsad n) (hk n) hs₀ hn.2 t)
  have h6 : |π - -π| = 2 * π := by
    rw [abs_of_pos (by linarith [Real.pi_pos])]
    ring
  rw [h6] at h
  calc (∫ t in (-π)..π, ‖pchar (S n).FH (x n) t - pchar (S n).FG (x n) t‖)
      ≤ ‖∫ t in (-π)..π, ‖pchar (S n).FH (x n) t - pchar (S n).FG (x n) t‖‖ :=
        Real.le_norm_self _
    _ ≤ B ((S n).r : ℝ) * (2 * π) := h
    _ = 2 * π * B ((S n).r : ℝ) := mul_comm _ _

end UpperMatching
