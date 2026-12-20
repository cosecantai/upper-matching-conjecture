import UpperMatching.Interior.Assembly
import UpperMatching.Interior.BlockScale
import UpperMatching.Interior.Saddle

/-!
# The small-activity application of Lemma 4.4 (`proof.md`, line 353)

`smallActivity_of : CentralMass → SmallActivity`: for any constants `ρ, c, C` for which (C.5)
holds, on any sequence of saddles with `m = min(k, N - k) → ∞`, `d x ≤ ρ` and `D(x) → 0`, the
inequality (C.1) holds.

The proof follows the source.  At a saddle `x` with `d x ≤ ρ`, write `D = D(x)` and
`V = V_H(x)`.

* (C.5) gives, for `|t| ≤ π`, a number `w` with `F_H(x e^{it}) = F_G(x e^{it}) e^{w}` and
  `|w - D| ≤ C |t| D`.  Since `F_H(x) = F_G(x) e^{D}`, `φ_G = φ_H e^{D - w}`, and when
  `C π D ≤ 1`, `|φ_H - φ_G| = |φ_H| |e^{D - w} - 1| ≤ 2 C D |t| |φ_H|`
  (`norm_pchar_sub_le`).
* By (C.3), `|φ_H(t)| ≤ exp(-2 V t²/π²)` for `|t| ≤ π`, and
  `∫_{-π}^{π} |t| exp(-a t²) dt ≤ 1/a` (`integral_abs_mul_gauss_le`), so
  `∫_{-π}^{π} |φ_H - φ_G| dt ≤ 2 C D · π²/(2V)` (`fourierJ_le`).
* With `V ≥ m/5` (`SaddleVariance`), `p_H(x, k) ≥ c₀/√m` (`CentralMass`) and
  `1 - e^{-D} ≥ D/2` for `0 ≤ D ≤ 1`, the inequality (C.1) with factor `ε` holds as soon as
  `√m ≥ 5 C π/(ε c₀)`.  The case `D = 0` needs no separate treatment: both sides carry the
  factor `D`.

The nonnegativity of `D(x)` is read off the first part of (C.5), so the one-block inequality is
not used here.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace SmallAct

open _root_.UpperMatching.Bernoulli

/-- `-exp(-a s²)/(2a)` is an antiderivative of `s exp(-a s²)`. -/
lemma hasDerivAt_gauss {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.exp (-(a * s ^ 2)) / (2 * a))
      (t * Real.exp (-(a * t ^ 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(a * s ^ 2)) (-(a * (2 * t))) t := by
    have h := ((hasDerivAt_pow 2 t).const_mul a).neg
    convert h using 2
    simp
  have h2 := (h1.exp.neg).div_const (2 * a)
  convert h2 using 1
  field_simp

/-- `∫_{-π}^{π} |t| exp(-a t²) dt ≤ 1/a` for `a > 0`. -/
lemma integral_abs_mul_gauss_le {a : ℝ} (ha : 0 < a) :
    ∫ t in (-π)..π, |t| * Real.exp (-(a * t ^ 2)) ≤ 1 / a := by
  have hcont : Continuous fun t : ℝ => |t| * Real.exp (-(a * t ^ 2)) := by fun_prop
  have hcont' : Continuous fun t : ℝ => t * Real.exp (-(a * t ^ 2)) := by fun_prop
  have hpos : (0 : ℝ) ≤ π := Real.pi_pos.le
  have hneg : (-π : ℝ) ≤ 0 := by linarith
  have h1 : ∫ t in (0 : ℝ)..π, |t| * Real.exp (-(a * t ^ 2))
      = (1 - Real.exp (-(a * π ^ 2))) / (2 * a) := by
    rw [intervalIntegral.integral_congr (g := fun t => t * Real.exp (-(a * t ^ 2)))
      (fun t ht => by
        rw [Set.uIcc_of_le hpos] at ht
        simp only [abs_of_nonneg ht.1])]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_gauss ha.ne' t)
      (hcont'.intervalIntegrable _ _)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
      Real.exp_zero]
    ring
  have h2 : ∫ t in (-π)..(0 : ℝ), |t| * Real.exp (-(a * t ^ 2))
      = (1 - Real.exp (-(a * π ^ 2))) / (2 * a) := by
    rw [intervalIntegral.integral_congr (g := fun t => -(t * Real.exp (-(a * t ^ 2))))
      (fun t ht => by
        rw [Set.uIcc_of_le hneg] at ht
        simp only [abs_of_nonpos ht.2]
        ring)]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_gauss ha.ne' t)
        (hcont'.intervalIntegrable _ _)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
      Real.exp_zero, neg_sq]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-π) 0)
    (hcont.intervalIntegrable 0 π), h1, h2]
  have he : 0 < Real.exp (-(a * π ^ 2)) := Real.exp_pos _
  have h3 : (1 - Real.exp (-(a * π ^ 2))) / (2 * a) + (1 - Real.exp (-(a * π ^ 2))) / (2 * a)
      = (1 - Real.exp (-(a * π ^ 2))) / a := by
    field_simp
    ring
  rw [h3]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

/-- The pointwise bound of `proof.md`, line 353: under (C.5), at an activity with `d x ≤ ρ` and
`C π D(x) ≤ 1`, for `|t| ≤ π`,
`|φ_H(x, t) - φ_G(x, t)| ≤ 2 C D(x) |t| exp(-2 V_H(x) t²/π²)`. -/
lemma norm_pchar_sub_le {ρ c C : ℝ} (hC : 0 < C) (h5 : C5 ρ c C) (Γ : Inst) {x : ℝ}
    (hx : 0 < x) (hρ : Γ.d * x ≤ ρ) (hD0 : 0 ≤ Γ.deficit x) (hD : C * π * Γ.deficit x ≤ 1)
    {t : ℝ} (ht : |t| ≤ π) :
    ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ 2 * C * Γ.deficit x * (|t| * Real.exp (-(2 * pvar Γ.FH x / π ^ 2 * t ^ 2))) := by
  obtain ⟨w, hw, hwD⟩ := (h5 Γ x hx hρ).2 t ht
  have hG := Γ.FG_eval_pos hx.le
  have hH := Γ.FH_eval_pos hx.le
  have hratio : Γ.FH.eval x = Γ.FG.eval x * Real.exp (Γ.deficit x) := by
    rw [Inst.deficit, Real.exp_log (div_pos hH hG)]
    field_simp
  have hG' : pchar Γ.FG x t
      = pchar Γ.FH x t * Complex.exp (((Γ.deficit x : ℝ) : ℂ) - w) := by
    unfold pchar
    rw [hw, hratio, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_exp]
    have h1 : ((Γ.FG.eval x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    have h2 : Complex.exp w ≠ 0 := Complex.exp_ne_zero _
    have h3 : Complex.exp ((Γ.deficit x : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hz : ‖((Γ.deficit x : ℝ) : ℂ) - w‖ ≤ C * |t| * Γ.deficit x := by
    rw [← norm_neg, neg_sub]
    exact hwD
  have hz1 : ‖((Γ.deficit x : ℝ) : ℂ) - w‖ ≤ 1 :=
    hz.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC.le) hD0).trans hD)
  have he := Complex.norm_exp_sub_one_le hz1
  have hgauss := (factored_FH Γ).norm_pchar_le_gauss hx.le ht
  calc ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      = ‖pchar Γ.FH x t‖ * ‖Complex.exp (((Γ.deficit x : ℝ) : ℂ) - w) - 1‖ := by
        rw [hG', ← norm_mul, ← norm_neg]
        congr 1
        ring
    _ ≤ Real.exp (-2 * pvar Γ.FH x * t ^ 2 / π ^ 2) * (2 * (C * |t| * Γ.deficit x)) :=
        mul_le_mul hgauss (he.trans (by linarith)) (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * C * Γ.deficit x * (|t| * Real.exp (-(2 * pvar Γ.FH x / π ^ 2 * t ^ 2))) := by
        rw [show -2 * pvar Γ.FH x * t ^ 2 / π ^ 2 = -(2 * pvar Γ.FH x / π ^ 2 * t ^ 2) by ring]
        ring

/-- The integrated bound: `∫_{-π}^{π} |φ_H - φ_G| dt ≤ 2 C D(x) · π²/(2 V_H(x))`. -/
lemma fourierJ_le {ρ c C : ℝ} (hC : 0 < C) (h5 : C5 ρ c C) (Γ : Inst) {x : ℝ}
    (hx : 0 < x) (hρ : Γ.d * x ≤ ρ) (hD0 : 0 ≤ Γ.deficit x) (hD : C * π * Γ.deficit x ≤ 1)
    (hV : 0 < pvar Γ.FH x) :
    (∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖)
      ≤ 2 * C * Γ.deficit x * (π ^ 2 / (2 * pvar Γ.FH x)) := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have ha : 0 < 2 * pvar Γ.FH x / π ^ 2 := by positivity
  have hf : Continuous fun t : ℝ => ‖pchar Γ.FH x t - pchar Γ.FG x t‖ :=
    ((continuous_pchar Γ.FH x).sub (continuous_pchar Γ.FG x)).norm
  have hg : Continuous fun t : ℝ =>
      2 * C * Γ.deficit x * (|t| * Real.exp (-(2 * pvar Γ.FH x / π ^ 2 * t ^ 2))) := by
    fun_prop
  have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun t ht =>
      norm_pchar_sub_le hC h5 Γ hx hρ hD0 hD (abs_le.mpr ⟨ht.1, ht.2⟩))
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := integral_abs_mul_gauss_le ha
  have h3 : 1 / (2 * pvar Γ.FH x / π ^ 2) = π ^ 2 / (2 * pvar Γ.FH x) := by
    rw [one_div, inv_div]
  rw [h3] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- `1 - e^{-D} ≥ D/2` for `0 ≤ D ≤ 1`. -/
lemma half_le_one_sub_exp_neg {D : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    D / 2 ≤ 1 - Real.exp (-D) := by
  have h2 : Real.exp (-D) ≤ 1 / (1 + D) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp D])
  have h3 : 1 / (1 + D) ≤ 1 - D / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end SmallAct

open SmallAct in
/-- The small-activity application of Lemma 4.4 (`proof.md`, line 353). -/
theorem smallActivity_of (hcm : CentralMass) : SmallActivity := by
  intro ρ c C hρ hc hC h5 S k x hs hm hdx hD ε hε
  obtain ⟨c0, hc0, K, hK⟩ := hcm
  have hDsmall : ∀ᶠ n in atTop, (S n).deficit (x n) < min 1 (1 / (C * π)) :=
    hD.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))
  filter_upwards [hdx, hDsmall,
    hm.eventually_ge_atTop (max (max (K : ℝ) 1) ((5 * C * π / (ε * c0)) ^ 2))]
    with n hn1 hn2 hn3
  have hx := (hs n).1
  -- the size of `m`
  have hm1 : (1 : ℝ) ≤ (S n).mIn (k n) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hn3
  have hmK : (K : ℝ) ≤ (S n).mIn (k n) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn3
  have hmsq : (5 * C * π / (ε * c0)) ^ 2 ≤ (S n).mIn (k n) := (le_max_right _ _).trans hn3
  have hmpos : (0 : ℝ) < (S n).mIn (k n) := by linarith
  have hspos : 0 < Real.sqrt ((S n).mIn (k n)) := Real.sqrt_pos.mpr hmpos
  have hsq : 5 * C * π / (ε * c0) ≤ Real.sqrt ((S n).mIn (k n)) := Real.le_sqrt_of_sq_le hmsq
  have hkey : 5 * C * π ≤ ε * c0 * Real.sqrt ((S n).mIn (k n)) := by
    rw [div_le_iff₀ (by positivity)] at hsq
    linarith
  -- the central mass
  have hK1 : K ≤ min (k n) ((S n).N - k n) := by
    have h : ((K : ℕ) : ℝ) ≤ ((min (k n) ((S n).N - k n) : ℕ) : ℝ) := hmK
    exact_mod_cast h
  have hK2 : 1 ≤ min (k n) ((S n).N - k n) := by
    have h : ((1 : ℕ) : ℝ) ≤ ((min (k n) ((S n).N - k n) : ℕ) : ℝ) := by
      rw [Nat.cast_one]; exact hm1
    exact_mod_cast h
  have hp : c0 ≤ pprob (S n).FH (x n) (k n) * Real.sqrt ((S n).mIn (k n)) :=
    hK (S n) (k n) (x n) (hs n) (by omega) (by omega)
  have hp' : c0 / Real.sqrt ((S n).mIn (k n)) ≤ pprob (S n).FH (x n) (k n) := by
    rw [div_le_iff₀ hspos]
    exact hp
  -- the variance
  have hV := (saddleVariance_of blockScale (S n) (k n) (x n) (hs n)).1
  have hVpos : 0 < pvar (S n).FH (x n) := by linarith
  -- the deficit
  have hD0 : 0 ≤ (S n).deficit (x n) := by
    refine le_trans ?_ (h5 (S n) (x n) hx hn1).1
    have := hx.le
    positivity
  have hD1 : (S n).deficit (x n) ≤ 1 := (hn2.trans_le (min_le_left _ _)).le
  have hDC : C * π * (S n).deficit (x n) ≤ 1 := by
    have h := (hn2.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hδ := half_le_one_sub_exp_neg hD0 hD1
  -- the Fourier integral
  have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
  have hJ := SmallAct.fourierJ_le hC h5 (S n) hx hn1 hD0 hDC hVpos
  have hJ0 := fourierJ_nonneg (S n) (x n)
  have hI : (S n).fourierInt (x n)
      ≤ (∫ t in (-π)..π, ‖pchar (S n).FH (x n) t - pchar (S n).FG (x n) t‖) / (2 * π) := by
    have hr : (S n).FG.eval (x n) / (S n).FH.eval (x n) ≤ 1 := by
      rw [← (S n).exp_neg_deficit hx.le]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hJ' : 0 ≤ (∫ t in (-π)..π, ‖pchar (S n).FH (x n) t - pchar (S n).FG (x n) t‖)
        / (2 * π) := div_nonneg hJ0 hpi.le
    unfold Inst.fourierInt
    nlinarith
  refine C1_of_bound (S n) hx.le hε hD0 le_rfl (by positivity) hp' ?_
  set D := (S n).deficit (x n) with hDdef
  set s := Real.sqrt ((S n).mIn (k n)) with hsdef
  set V := pvar (S n).FH (x n) with hVdef
  have hms : (S n).mIn (k n) = s ^ 2 := (Real.sq_sqrt hmpos.le).symm
  rw [hms] at hV
  have hpipos := Real.pi_pos
  calc (S n).fourierInt (x n)
      ≤ (2 * C * D * (π ^ 2 / (2 * V))) / (2 * π) := hI.trans (div_le_div_of_nonneg_right hJ hpi.le)
    _ = C * D * π / (2 * V) := by
        field_simp
    _ ≤ C * D * π / (2 * (s ^ 2 / 5)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
    _ = 5 * C * π * D / (2 * s ^ 2) := by
        field_simp
    _ ≤ ε * c0 * s * D / (2 * s ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hD0) (by positivity)
    _ = ε * (D / 2 * (c0 / s)) := by
        field_simp
    _ ≤ ε * ((1 - Real.exp (-D)) * (c0 / s)) := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        exact mul_le_mul_of_nonneg_right hδ (by positivity)

end UpperMatching
