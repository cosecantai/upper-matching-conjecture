import UpperMatching.Interior.Edits.Core
import UpperMatching.Interior.Assembly

/-!
# Lemma 4.9, step 5: from the pointwise estimate to (C.1) for one instance

`proof.md`, lines 519–521 and 585–595.  `Edits.core` gives, for a labelled copy `H'` of the
benchmark with `a₀` added edges, a number `η` with `|δ - η| ≤ ρ` and
`(1 - δ) |φ_H(t) - φ_G(t)| ≤ η β(t) + 2ρ`, `ρ = (4 a₀/d)²`.  Here:

* `exists_labelling`: the hypothesis `Inst.EditWithin` in terms of the finite set `added`;
* `eta_lower`: with `g = d - q`, `2g ≤ d` and `d ≥ 6`, both normalised paired contributions are
  at least `1 / (10 d (g + 1))` (uses `BlockScale`);
* `exists_core`: the resulting data `η, ρ` with `2ρ ≤ 320 (a/d)(g + 1) η`;
* `fourierInt_le_gauss`: `I(x) ≤ η π / (2v) + 2ρ` if `0 < v ≤ V_H - 1/2`
  (the integral of `2|t| exp(-2 v t²/π²)`);
* `fourierInt_le_const`: `I(x) ≤ 4 g η + 2ρ`;
* `C1_of_core`: (C.1) with the factor `ε` from these bounds;
* `C1_signed`, `C1_few`: the two per-instance conclusions (many vacancies / a fixed number of
  vacancies).
-/

open Polynomial Finset

open scoped Classical Real

namespace UpperMatching

namespace Edits

/-! ### The labelling -/

/-- `Inst.EditWithin a` gives a labelled copy of the benchmark with at most `a` added edges. -/
lemma exists_labelling (Γ : Inst) {a : ℕ} (h : Γ.EditWithin a) :
    ∃ (H' : SimpleGraph Γ.V) (_ : H' ≃g blockGraph Γ.d Γ.r), (added Γ.G H').card ≤ a := by
  obtain ⟨H', ⟨φ⟩, hc⟩ := h
  refine ⟨H', φ, ?_⟩
  have h1 : ((added Γ.G H' : Finset (Sym2 Γ.V)) : Set (Sym2 Γ.V))
      = Γ.G.edgeSet \ H'.edgeSet := by
    ext e
    simp [mem_added]
  rw [← Set.ncard_coe_finset, h1]
  exact hc

/-- At a saddle for `k ≤ N`: `r (d - q) = N - k`. -/
lemma saddle_gap (Γ : Inst) {k : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x) (hk : k ≤ Γ.N) :
    (Γ.r : ℝ) * ((Γ.d : ℝ) - pmean (blockR Γ.d) x) = Γ.vac k := by
  have h := saddle_block Γ hs
  rw [Inst.vac, Nat.cast_sub hk, Inst.N, mul_sub, h]
  push_cast
  ring

/-! ### The lower bound for the paired contributions -/

/-- With `g = d - q`: if `0 < g`, `2g ≤ d` and `d ≥ 6` then `x V / d²` and
`x (g q - V) / (d² (d - 1))` are at least `1 / (10 d (g + 1))`. -/
lemma eta_lower (hbs : BlockScale) {d : ℕ} (hd : 6 ≤ d) {x : ℝ} (hx : 0 < x)
    (hg0 : 0 < (d : ℝ) - pmean (blockR d) x) (hg : 2 * ((d : ℝ) - pmean (blockR d) x) ≤ d) :
    1 / (10 * (d : ℝ) * (((d : ℝ) - pmean (blockR d) x) + 1))
      ≤ min (eta2 d x) (eta3 d x) := by
  obtain ⟨h1, h2, h3⟩ := hbs d x hx
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  unfold eta2 eta3
  set q := pmean (blockR d) x with hq
  set V := pvar (blockR d) x with hV
  set g := (d : ℝ) - q with hgdef
  have hgq : g ≤ q := by linarith
  rw [min_eq_left hgq] at h2 h3
  have hxV : x * V ≤ x * g := mul_le_mul_of_nonneg_left h3 hx.le
  have hxg : (d : ℝ) ≤ 2 * (g * (g + 1) * x) := by nlinarith
  have hD : (0 : ℝ) < 10 * (d : ℝ) * (g + 1) := by positivity
  have hgx : 0 < (g + 1) * x := by positivity
  refine le_min ?_ ?_
  · have hW : g * d / 3 ≤ g * q - V := by nlinarith
    have hk : (d : ℝ) * ((d : ℝ) - 1) ≤ 10 * ((g + 1) * x * (g * q - V)) := by
      have e1 := mul_le_mul_of_nonneg_left hW hgx.le
      have e2 := mul_le_mul_of_nonneg_left hxg (by linarith : (0 : ℝ) ≤ (d : ℝ) / 3)
      nlinarith
    have hd1 : (0 : ℝ) < (d : ℝ) ^ 2 * ((d : ℝ) - 1) := by
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      positivity
    rw [div_le_div_iff₀ hD hd1]
    have e3 := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ (d : ℝ))
    nlinarith
  · have hk : (d : ℝ) ≤ 10 * ((g + 1) * x * V) := by
      have e1 := mul_le_mul_of_nonneg_left h2 hgx.le
      nlinarith
    have hd1 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hD hd1]
    have e3 := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ (d : ℝ))
    nlinarith

/-- The data of `Edits.core` for an instance within `a` edits of a labelled benchmark, with the
remainder compared to the linear term. -/
theorem exists_core (hbs : BlockScale) (Γ : Inst) {x : ℝ} (hx : 0 < x) {a : ℕ}
    (hedit : Γ.EditWithin a) (had : 8 * a ≤ Γ.d) (hd : 6 ≤ Γ.d)
    (hg0 : 0 < (Γ.d : ℝ) - pmean (blockR Γ.d) x)
    (hg : 2 * ((Γ.d : ℝ) - pmean (blockR Γ.d) x) ≤ Γ.d) :
    ∃ η ρ : ℝ, 0 ≤ η ∧ 0 ≤ ρ ∧ |Γ.relDeficit x - η| ≤ ρ ∧
      2 * ρ ≤ 320 * ((a : ℝ) / Γ.d) * (((Γ.d : ℝ) - pmean (blockR Γ.d) x) + 1) * η ∧
      ∀ t : ℝ, Γ.FG.eval x / Γ.FH.eval x * ‖pchar Γ.FH x t - pchar Γ.FG x t‖
        ≤ η * beta Γ.d Γ.r x t + 2 * ρ := by
  obtain ⟨H', φ, hc⟩ := exists_labelling Γ hedit
  obtain ⟨η, h1, h2, h3⟩ := core Γ φ rfl (le_trans (Nat.mul_le_mul_left 8 hc) had)
    (by omega) hx
  have hlow := eta_lower hbs hd hx hg0 hg
  set a₀ := (added Γ.G H').card with ha₀
  set g := (Γ.d : ℝ) - pmean (blockR Γ.d) x with hgdef
  set L : ℝ := 1 / (10 * (Γ.d : ℝ) * (g + 1)) with hL
  have hd0 : (0 : ℝ) < Γ.d := by
    have : (6 : ℝ) ≤ Γ.d := by exact_mod_cast hd
    linarith
  have hL0 : 0 < L := by positivity
  have hLe : 10 * (Γ.d : ℝ) * (g + 1) * L = 1 := by
    rw [hL]; field_simp
  have ha0 : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg _
  have hη : (a₀ : ℝ) * L ≤ η := (mul_le_mul_of_nonneg_left hlow ha0).trans h1
  have hη0 : 0 ≤ η := (mul_nonneg ha0 hL0.le).trans hη
  refine ⟨η, (4 * (a₀ : ℝ) / Γ.d) ^ 2, hη0, sq_nonneg _, h2, ?_, h3⟩
  set A : ℝ := (a₀ : ℝ) / Γ.d with hA
  have hA0 : 0 ≤ A := by positivity
  have hAa : A ≤ (a : ℝ) / Γ.d :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hd0.le
  have haA : (a₀ : ℝ) = A * Γ.d := by rw [hA]; field_simp
  have h4 : 4 * (a₀ : ℝ) / Γ.d = 4 * A := by rw [hA]; ring
  rw [h4]
  have hg1 : 0 < g + 1 := by linarith
  calc 2 * (4 * A) ^ 2 = 320 * A * (g + 1) * (A * Γ.d * L) := by
        linear_combination (-(32 * A ^ 2)) * hLe
    _ ≤ 320 * A * (g + 1) * η := by
        rw [← haA]
        exact mul_le_mul_of_nonneg_left hη
          (mul_nonneg (mul_nonneg (by norm_num) hA0) hg1.le)
    _ ≤ 320 * ((a : ℝ) / Γ.d) * (g + 1) * η := by
        have : 320 * A * (g + 1) ≤ 320 * ((a : ℝ) / Γ.d) * (g + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hη0

/-! ### The integral over the circle -/

/-- A bound for `I(x)` from a pointwise bound by an even function of `t`. -/
lemma fourierInt_le_half (Γ : Inst) (x : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (h : ∀ t : ℝ, |t| ≤ π →
      Γ.FG.eval x / Γ.FH.eval x * ‖pchar Γ.FH x t - pchar Γ.FG x t‖ ≤ w |t|) :
    Γ.fourierInt x ≤ (∫ t in (0 : ℝ)..π, w t) / π := by
  set c := Γ.FG.eval x / Γ.FH.eval x with hc
  set f : ℝ → ℝ := fun t => c * ‖pchar Γ.FH x t - pchar Γ.FG x t‖ with hf
  have hfc : Continuous f :=
    continuous_const.mul ((continuous_pchar _ _).sub (continuous_pchar _ _)).norm
  have hI : Γ.fourierInt x = (∫ t in (-π)..π, f t) / (2 * π) := by
    rw [Inst.fourierInt, hf, intervalIntegral.integral_const_mul]
    ring
  have hsplit : (∫ t in (-π)..π, f t) = (∫ t in (-π)..0, f t) + ∫ t in (0 : ℝ)..π, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)).symm
  have hneg : (∫ t in (-π)..0, f t) = ∫ t in (0 : ℝ)..π, f (-t) := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have h1 : (∫ t in (0 : ℝ)..π, f t) ≤ ∫ t in (0 : ℝ)..π, w t :=
    intervalIntegral.integral_mono_on Real.pi_pos.le (hfc.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _) fun t ht => by
        have h' := h t (by rw [abs_of_nonneg ht.1]; exact ht.2)
        rwa [abs_of_nonneg ht.1] at h'
  have h2 : (∫ t in (0 : ℝ)..π, f (-t)) ≤ ∫ t in (0 : ℝ)..π, w t :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      ((hfc.comp continuous_neg).intervalIntegrable _ _)
      (hw.intervalIntegrable _ _) fun t ht => by
        have h' := h (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)
        rwa [abs_neg, abs_of_nonneg ht.1] at h'
  rw [hI, hsplit, hneg, div_le_div_iff₀ (by positivity) Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- `β(t) ≤ 4 g`. -/
lemma beta_le_const {d r : ℕ} {x : ℝ} (hg : 0 ≤ (d : ℝ) - pmean (blockR d) x) (t : ℝ) :
    beta d r x t ≤ 4 * ((d : ℝ) - pmean (blockR d) x) := by
  unfold beta
  set g := (d : ℝ) - pmean (blockR d) x
  have h1 : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_exp_I, norm_one]; norm_num
  have h2 : min 2 (2 * g) ≤ 2 * g := min_le_right _ _
  have h3 : min 1 (gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t) ≤ 1 := min_le_left _ _
  have h4 : 0 ≤ min 1 (gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t) :=
    le_min zero_le_one (gauss_pos _ _).le
  calc min 2 (2 * g) * ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖
        * min 1 (gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t)
      ≤ 2 * g * 2 * 1 :=
        mul_le_mul (mul_le_mul h2 h1 (norm_nonneg _) (by linarith)) h3 h4 (by positivity)
    _ = 4 * g := by ring

/-- `β(t) ≤ 2 |t| exp(-2 v t² / π²)` for `|t| ≤ π` and `0 ≤ v ≤ V_H - 1/2`. -/
lemma beta_le_gauss {d r : ℕ} {x v : ℝ} (hg : 0 ≤ (d : ℝ) - pmean (blockR d) x) (hv0 : 0 ≤ v)
    (hv : v ≤ (r : ℝ) * pvar (blockR d) x - 1 / 2) {t : ℝ} (ht : |t| ≤ π) :
    beta d r x t ≤ 2 * |t| * Real.exp (-(2 * v / π ^ 2) * |t| ^ 2) := by
  unfold beta
  set g := (d : ℝ) - pmean (blockR d) x
  have h1 : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rwa [Real.norm_eq_abs] at this
  have h2 : min 2 (2 * g) ≤ 2 := min_le_left _ _
  have h0 : 0 ≤ min 2 (2 * g) := le_min zero_le_two (by linarith)
  have h4 : 0 ≤ min 1 (gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t) :=
    le_min zero_le_one (gauss_pos _ _).le
  have h3 : min 1 (gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t)
      ≤ Real.exp (-(2 * v / π ^ 2) * |t| ^ 2) := by
    refine (min_le_right _ _).trans ((gauss_anti hv t).trans ?_)
    rw [gauss, Real.exp_le_exp, sq_abs]
    have e1 := Bernoulli.sq_div_pi_sq_le_sin_sq ht
    have e2 := mul_le_mul_of_nonneg_left e1 (mul_nonneg zero_le_two hv0)
    have e3 : -(2 * v / π ^ 2) * t ^ 2 = -(2 * v * (t ^ 2 / π ^ 2)) := by ring
    rw [e3]
    linarith
  exact mul_le_mul (mul_le_mul h2 h1 (norm_nonneg _) zero_le_two) h3 h4
    (mul_nonneg zero_le_two (abs_nonneg _))

/-- `∫_0^π 2 t exp(-α t²) dt ≤ 1/α`. -/
lemma integral_gauss_le {α : ℝ} (hα : 0 < α) :
    (∫ t in (0 : ℝ)..π, 2 * t * Real.exp (-α * t ^ 2)) ≤ 1 / α := by
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun t : ℝ => -Real.exp (-α * t ^ 2) / α)
        (2 * t * Real.exp (-α * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -α * t ^ 2) (-α * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-α)
    have h2 := (h1.exp.neg).div_const α
    convert h2 using 1
    field_simp
  have hcont : Continuous fun t : ℝ => 2 * t * Real.exp (-α * t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  have h3 : 0 < Real.exp (-α * π ^ 2) / α := div_pos (Real.exp_pos _) hα
  have h4 : -Real.exp (-α * π ^ 2) / α - -Real.exp (-α * (0 : ℝ) ^ 2) / α
      = 1 / α - Real.exp (-α * π ^ 2) / α := by
    simp
    ring
  rw [h4]
  linarith

/-- `I(x) ≤ η π / (2v) + 2ρ` when `0 < v ≤ V_H - 1/2`. -/
lemma fourierInt_le_gauss (Γ : Inst) {x η ρ v : ℝ} (hη : 0 ≤ η)
    (hg : 0 ≤ (Γ.d : ℝ) - pmean (blockR Γ.d) x) (hv0 : 0 < v)
    (hv : v ≤ (Γ.r : ℝ) * pvar (blockR Γ.d) x - 1 / 2)
    (h : ∀ t : ℝ, Γ.FG.eval x / Γ.FH.eval x * ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ η * beta Γ.d Γ.r x t + 2 * ρ) :
    Γ.fourierInt x ≤ η * (π / (2 * v)) + 2 * ρ := by
  set α : ℝ := 2 * v / π ^ 2 with hα
  have hα0 : 0 < α := by positivity
  have hcont : Continuous fun t : ℝ => 2 * t * Real.exp (-α * t ^ 2) := by fun_prop
  have hle := fourierInt_le_half Γ x (fun t => η * (2 * t * Real.exp (-α * t ^ 2)) + 2 * ρ)
    (by fun_prop) (fun t ht => (h t).trans (by
      have := mul_le_mul_of_nonneg_left (beta_le_gauss hg hv0.le hv ht) hη
      linarith))
  refine hle.trans ?_
  rw [intervalIntegral.integral_add ((hcont.const_mul η).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, div_le_iff₀ Real.pi_pos]
  have h1 := mul_le_mul_of_nonneg_left (integral_gauss_le hα0) hη
  have h2 : η * (1 / α) = η * (π / (2 * v)) * π := by
    rw [hα]; field_simp
  simp only [sub_zero, smul_eq_mul]
  linarith

/-- `I(x) ≤ 4 g η + 2ρ`. -/
lemma fourierInt_le_const (Γ : Inst) {x η ρ : ℝ} (hη : 0 ≤ η)
    (hg : 0 ≤ (Γ.d : ℝ) - pmean (blockR Γ.d) x)
    (h : ∀ t : ℝ, Γ.FG.eval x / Γ.FH.eval x * ‖pchar Γ.FH x t - pchar Γ.FG x t‖
      ≤ η * beta Γ.d Γ.r x t + 2 * ρ) :
    Γ.fourierInt x ≤ η * (4 * ((Γ.d : ℝ) - pmean (blockR Γ.d) x)) + 2 * ρ := by
  have hle := fourierInt_le_half Γ x
    (fun _ => η * (4 * ((Γ.d : ℝ) - pmean (blockR Γ.d) x)) + 2 * ρ)
    continuous_const (fun t _ => (h t).trans (by
      have := mul_le_mul_of_nonneg_left (beta_le_const (r := Γ.r) hg t) hη
      linarith))
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp

/-! ### The conclusion for one instance -/

/-- (C.1) with the factor `ε` from the estimates of `exists_core` and a bound `B` for the
integral: it suffices that `B ≤ ε p₀ / 2` and `T (2 + ε p₀) ≤ ε p₀`, where `2ρ ≤ T η` and
`p₀ ≤ p_H(x, k)`. -/
theorem C1_of_core (Γ : Inst) {k : ℕ} {x η ρ B T ε p₀ : ℝ} (hη : 0 ≤ η)
    (hδ : |Γ.relDeficit x - η| ≤ ρ) (hρ : 2 * ρ ≤ T * η)
    (hI : Γ.fourierInt x ≤ η * B + 2 * ρ) (hε : 0 < ε) (hp0 : 0 < p₀)
    (hp : p₀ ≤ pprob Γ.FH x k) (hB : B ≤ ε * p₀ / 2) (hT : T * (2 + ε * p₀) ≤ ε * p₀) :
    Γ.C1 ε k x := by
  unfold Inst.C1
  set δ := Γ.relDeficit x with hδdef
  set e := ε * p₀ with he
  have he0 : 0 < e := mul_pos hε hp0
  have h1 : ρ * (2 + e) ≤ e * η / 2 := by
    have e1 := mul_le_mul_of_nonneg_right hρ (by linarith : (0 : ℝ) ≤ 2 + e)
    have e2 := mul_le_mul_of_nonneg_right hT hη
    nlinarith
  have h2 : ρ ≤ η / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos he0 (sub_pos.mpr hcon)
    nlinarith
  have h3 : η - ρ ≤ δ := by
    have := abs_le.mp hδ
    linarith
  have h4 : Γ.fourierInt x ≤ e * (η - ρ) := by
    have e1 := mul_le_mul_of_nonneg_left hB hη
    nlinarith
  have h5 : 0 ≤ δ := by linarith
  calc Γ.fourierInt x ≤ e * (η - ρ) := h4
    _ ≤ e * δ := mul_le_mul_of_nonneg_left h3 he0.le
    _ = ε * (δ * p₀) := by rw [he]; ring
    _ ≤ ε * (δ * pprob Γ.FH x k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp h5) hε.le

/-- **Lemma 4.9 for one instance** (`proof.md`, lines 519–521).  With `m = N - k = s²`,
`s ≥ 3`, `d ≥ m²`, `(a/d) m³ ≤ 1`, `p_H(x, k) ≥ c/√m` with `0 < c ≤ 1`, and `m` large enough
(`ε c √m ≥ 40`, `ε c m ≥ 640 (2 + ε)`), the inequality (C.1) holds with the factor `ε`. -/
theorem C1_signed (hbs : BlockScale) (Γ : Inst) {k : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x) {a : ℕ}
    (hedit : Γ.EditWithin a) {s c ε : ℝ} (hsm : s ^ 2 = Γ.vac k) (hs3 : 3 ≤ s)
    (hdm : Γ.vac k ^ 2 ≤ Γ.d) (ham : (a : ℝ) / Γ.d * Γ.vac k ^ 3 ≤ 1) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hp : c ≤ pprob Γ.FH x k * s) (hε : 0 < ε) (h1 : 40 ≤ ε * c * s)
    (h2 : 640 * (2 + ε) ≤ ε * c * s ^ 2) : Γ.C1 ε k x := by
  have hx := hs.1
  set m := Γ.vac k with hm
  have hs0 : 0 < s := by linarith
  have hm9 : 9 ≤ m := by rw [← hsm]; nlinarith
  have hkN : k < Γ.N := by
    have : (0 : ℝ) < ((Γ.N - k : ℕ) : ℝ) := by
      have : m = ((Γ.N - k : ℕ) : ℝ) := rfl
      linarith
    have : 0 < Γ.N - k := by exact_mod_cast this
    omega
  have hN : 0 < Γ.d * Γ.r := lt_of_le_of_lt (Nat.zero_le _) hkN
  have hr0 : 0 < Γ.r := by
    rcases Nat.eq_zero_or_pos Γ.r with h | h
    · rw [h] at hN; simp at hN
    · exact h
  have hr1 : (1 : ℝ) ≤ Γ.r := by exact_mod_cast hr0
  have hrg := saddle_gap Γ hs hkN.le
  rw [← hm] at hrg
  set g := (Γ.d : ℝ) - pmean (blockR Γ.d) x with hgdef
  have hg0 : 0 < g := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Γ.r) (neg_nonneg.mpr hcon)
    nlinarith
  have hgm : g ≤ m := by nlinarith
  have hd81 : (81 : ℝ) ≤ Γ.d := by nlinarith
  have hd0 : (0 : ℝ) < Γ.d := by linarith
  have hd6 : 6 ≤ Γ.d := by
    have : (6 : ℝ) ≤ Γ.d := by linarith
    exact_mod_cast this
  have hg2 : 2 * g ≤ Γ.d := by nlinarith
  have had0 : (0 : ℝ) ≤ (a : ℝ) / Γ.d := by positivity
  have ham3 : (a : ℝ) / Γ.d ≤ 1 / m ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; exact ham
  have had : 8 * a ≤ Γ.d := by
    have h8 : (8 : ℝ) ≤ m ^ 3 := by nlinarith [sq_nonneg m]
    have e1 := mul_le_mul_of_nonneg_left h8 had0
    have e2 : (a : ℝ) / Γ.d * 8 ≤ 1 := by linarith
    have e3 : (8 : ℝ) * a ≤ Γ.d := by
      rw [div_mul_eq_mul_div, div_le_one hd0] at e2
      linarith
    exact_mod_cast e3
  obtain ⟨η, ρ, hη, -, hδ, hρ, hpt⟩ := exists_core hbs Γ hx hedit had hd6 hg0 hg2
  -- the variance
  obtain ⟨-, hV, -⟩ := hbs Γ.d x hx
  rw [← hgdef, min_eq_left (by linarith : g ≤ pmean (blockR Γ.d) x)] at hV
  have hrV : m / 5 ≤ (Γ.r : ℝ) * pvar (blockR Γ.d) x := by
    have := mul_le_mul_of_nonneg_left hV (by linarith : (0 : ℝ) ≤ Γ.r)
    nlinarith
  have hI := fourierInt_le_gauss Γ (v := m / 10) hη hg0.le (by linarith) (by linarith) hpt
  -- the reference probability
  have hp' : c / s ≤ pprob Γ.FH x k := by rw [div_le_iff₀ hs0]; exact hp
  have hcs : c / s ≤ 1 := by rw [div_le_one hs0]; linarith
  have hcs0 : 0 < c / s := div_pos hc0 hs0
  refine C1_of_core Γ hη hδ hρ hI hε hcs0 hp' ?_ ?_
  · rw [← hsm, div_le_iff₀ (by positivity)]
    have e1 : ε * (c / s) / 2 * (2 * (s ^ 2 / 10)) = ε * c * s / 10 := by field_simp
    rw [e1]
    linarith [Real.pi_le_four]
  · have hT : 320 * ((a : ℝ) / Γ.d) * (g + 1) ≤ 640 / m ^ 2 := by
      have e1 : 320 * ((a : ℝ) / Γ.d) * (g + 1) ≤ 320 * (1 / m ^ 3) * (2 * m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ham3 (by norm_num)) (by linarith)
          (by linarith) (by positivity)
      refine e1.trans (le_of_eq ?_)
      field_simp
      ring
    have hT0 : 0 ≤ 320 * ((a : ℝ) / Γ.d) * (g + 1) := by positivity
    have h3 : 640 * (2 + ε) ≤ ε * c * s ^ 3 := by
      have : 0 ≤ ε * c * s ^ 2 := by positivity
      nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ s - 1)]
    have hεcs : 2 + ε * (c / s) ≤ 2 + ε := by
      have := mul_le_mul_of_nonneg_left hcs hε.le
      linarith
    have hεcs0 : 0 ≤ 2 + ε * (c / s) := by positivity
    have hm0 : (0 : ℝ) ≤ 640 / m ^ 2 := by positivity
    calc 320 * ((a : ℝ) / Γ.d) * (g + 1) * (2 + ε * (c / s))
        ≤ 640 / m ^ 2 * (2 + ε) := mul_le_mul hT hεcs hεcs0 hm0
      _ = 640 * (2 + ε) / s ^ 4 := by rw [← hsm]; ring
      _ ≤ ε * c * s ^ 3 / s ^ 4 := div_le_div_of_nonneg_right h3 (by positivity)
      _ = ε * (c / s) := by field_simp

/-- **The parallel step of Theorem 5.2 for one instance** (`proof.md`, lines 585–595).  With
`N - k = s₀ ≥ 1`, `r ≥ s₀`, `d ≥ 6`, `8a ≤ d`, `p_H(x, k) ≥ p₀ > 0`, `8 s₀ ≤ ε p₀ r` and
`640 (a/d)(2 + ε p₀) ≤ ε p₀`, the inequality (C.1) holds with the factor `ε`. -/
theorem C1_few (hbs : BlockScale) (Γ : Inst) {k : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x) {a : ℕ}
    (hedit : Γ.EditWithin a) {s₀ : ℕ} (hk : k + s₀ = Γ.N) (hs0 : 0 < s₀) (hd : 6 ≤ Γ.d)
    (hrs : s₀ ≤ Γ.r) (had : 8 * a ≤ Γ.d) {ε p₀ : ℝ} (hε : 0 < ε) (hp0 : 0 < p₀)
    (hp : p₀ ≤ pprob Γ.FH x k) (hB : 8 * (s₀ : ℝ) ≤ ε * p₀ * Γ.r)
    (ha : 640 * ((a : ℝ) / Γ.d) * (2 + ε * p₀) ≤ ε * p₀) : Γ.C1 ε k x := by
  have hx := hs.1
  have hvac : Γ.vac k = s₀ := by
    rw [Inst.vac]
    congr 1
    omega
  have hrg := saddle_gap Γ hs (by omega)
  rw [hvac] at hrg
  set g := (Γ.d : ℝ) - pmean (blockR Γ.d) x with hgdef
  have hs1 : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs0
  have hrs' : (s₀ : ℝ) ≤ Γ.r := by exact_mod_cast hrs
  have hr0 : (0 : ℝ) < Γ.r := by linarith
  have hg0 : 0 < g := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonneg hr0.le (neg_nonneg.mpr hcon)
    nlinarith
  have hg1 : g ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos hr0 (sub_pos.mpr hcon)
    nlinarith
  have hd6 : (6 : ℝ) ≤ Γ.d := by exact_mod_cast hd
  have had0 : (0 : ℝ) ≤ (a : ℝ) / Γ.d := by positivity
  obtain ⟨η, ρ, hη, -, hδ, hρ, hpt⟩ :=
    exists_core hbs Γ hx hedit had hd hg0 (by linarith)
  have hI := fourierInt_le_const Γ hη hg0.le hpt
  rw [← hgdef] at hI
  have he0 : 0 < ε * p₀ := mul_pos hε hp0
  refine C1_of_core Γ hη hδ hρ hI hε hp0 hp ?_ ?_
  · have e1 := mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr hr0.le)
    have e2 : 8 * g * Γ.r ≤ ε * p₀ * Γ.r := by nlinarith
    have e3 : 8 * g ≤ ε * p₀ := le_of_mul_le_mul_right e2 hr0
    linarith
  · have e1 : 320 * ((a : ℝ) / Γ.d) * (g + 1) ≤ 640 * ((a : ℝ) / Γ.d) := by nlinarith
    exact (mul_le_mul_of_nonneg_right e1 (by linarith)).trans ha

end Edits

end UpperMatching
