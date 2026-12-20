import UpperMatching.Interior.Statements

/-!
# Sections 4 and 5: the assembly

The derivations that combine the lemma statements of `Interior/Statements.lean`:

* `editStability_of`: Lemma 4.8 from Lemmas 4.4, 4.5, 4.7, the rounding statement and the
  one-block inequality (`proof.md`, lines 458–461);
* `interiorTheorem_of`: Theorem 4.1 (`proof.md`, C.9, lines 523–531);
* `interiorBound_of`: `m_k(G) ≤ m_k(H)` for `K ≤ k ≤ N - K`, through the Fourier criterion;
* `fixedVacancy_of`, `manyBlocks_of`, `manyBlocksBound_of`: Theorem 5.2 (`proof.md`, E.2,
  lines 573–595);
* `localization_of_bounds`, `localization_of`: Corollary 5.3 (`proof.md`, E.3, lines 597–608).

Everything here is proved; the hypotheses are the propositions of `Interior/Statements.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

/-! ### Instances from the pinned data -/

/-- The instance made of the data of the pinned statements. -/
def Inst.of {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r : ℕ)
    (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) : Inst :=
  { V := V, G := G, d := d, r := r, hreg := hreg, hV := hV }

/-! ### The one-block inequality: the deficit is nondecreasing -/

lemma eval_nonneg_of_coeff_nonneg (P : ℝ[X]) (hP : ∀ j, 0 ≤ P.coeff j) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ P.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hP j) (pow_nonneg hx j)

/-- The numerator of the derivative of `F_H / F_G` is nonnegative on `[0, ∞)`. -/
lemma oneBlock_eval_nonneg (h30 : OneBlockCoeffNonneg) (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (derivative Γ.FH).eval x * Γ.FG.eval x - Γ.FH.eval x * (derivative Γ.FG).eval x := by
  set Q : ℚ[X] := (Γ.r : ℚ[X]) * derivative (blockPoly Γ.d) * matchPoly Γ.G Finset.univ
      - blockPoly Γ.d * derivative (matchPoly Γ.G Finset.univ) with hQ
  have hQc : ∀ j, 0 ≤ (Q.map (algebraMap ℚ ℝ)).coeff j := fun j => by
    have hj : 0 ≤ Q.coeff j := h30 Γ.V Γ.G Γ.d Γ.r Γ.hreg Γ.hV j
    rw [Polynomial.coeff_map, eq_ratCast]
    exact Rat.cast_nonneg.mpr hj
  have hQe := eval_nonneg_of_coeff_nonneg _ hQc hx
  have hQmap : Q.map (algebraMap ℚ ℝ)
      = (Γ.r : ℝ[X]) * derivative (blockR Γ.d) * Γ.FG - blockR Γ.d * derivative Γ.FG := by
    simp [hQ, blockR, Inst.FG, Polynomial.derivative_map]
  have hid : blockR Γ.d * (derivative Γ.FH * Γ.FG - Γ.FH * derivative Γ.FG)
      = blockR Γ.d ^ Γ.r * Q.map (algebraMap ℚ ℝ) := by
    rw [hQmap, Γ.FH_eq_pow]
    generalize Γ.r = r
    rcases r with _ | n
    · simp
    · rw [derivative_pow]
      simp only [Nat.add_one_sub_one, Polynomial.C_eq_natCast]
      ring
  have hb := Inst.blockR_eval_pos Γ.d hx
  have hev := congrArg (Polynomial.eval x) hid
  simp only [eval_mul, eval_sub, eval_pow] at hev
  have h2 : 0 ≤ (blockR Γ.d).eval x *
      ((derivative Γ.FH).eval x * Γ.FG.eval x - Γ.FH.eval x * (derivative Γ.FG).eval x) := by
    rw [hev]
    exact mul_nonneg (pow_nonneg hb.le _) hQe
  exact (mul_nonneg_iff_of_pos_left hb).mp h2

/-- `F_H / F_G` is nondecreasing on `[0, ∞)`. -/
lemma ratio_monotoneOn (h30 : OneBlockCoeffNonneg) (Γ : Inst) :
    MonotoneOn (fun x => Γ.FH.eval x / Γ.FG.eval x) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact Γ.FH.continuous.continuousOn.div Γ.FG.continuous.continuousOn
      (fun x hx => (Γ.FG_eval_pos hx).ne')
  · intro x hx
    rw [interior_Ici] at hx
    exact (Γ.FH.differentiableAt.div Γ.FG.differentiableAt
      (Γ.FG_eval_pos (le_of_lt hx)).ne').differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hG := Γ.FG_eval_pos (le_of_lt hx)
    have hd : HasDerivAt (fun x => Γ.FH.eval x / Γ.FG.eval x)
        (((derivative Γ.FH).eval x * Γ.FG.eval x - Γ.FH.eval x * (derivative Γ.FG).eval x)
          / Γ.FG.eval x ^ 2) x :=
      (Γ.FH.hasDerivAt x).div (Γ.FG.hasDerivAt x) hG.ne'
    rw [hd.deriv]
    exact div_nonneg (oneBlock_eval_nonneg h30 Γ (le_of_lt hx)) (sq_nonneg _)

/-- The deficit is nondecreasing on `[0, ∞)` (`proof.md`, line 271). -/
lemma deficit_mono (h30 : OneBlockCoeffNonneg) (Γ : Inst) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : Γ.deficit x ≤ Γ.deficit y := by
  unfold Inst.deficit
  exact Real.log_le_log (div_pos (Γ.FH_eval_pos hx) (Γ.FG_eval_pos hx))
    (ratio_monotoneOn h30 Γ hx (hx.trans hxy) hxy)

lemma deficit_zero (Γ : Inst) : Γ.deficit 0 = 0 := by
  have h1 : Γ.FG.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Γ.FG_coeff, matchCount_zero, Nat.cast_one]
  have h2 : Γ.FH.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Γ.FH_coeff, matchCount_zero, Nat.cast_one]
  rw [Inst.deficit, h1, h2, div_one, Real.log_one]

lemma deficit_nonneg (h30 : OneBlockCoeffNonneg) (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Γ.deficit x := by
  rw [← deficit_zero Γ]
  exact deficit_mono h30 Γ le_rfl hx

/-! ### Elementary bounds for (C.1) -/

lemma fourierJ_nonneg (Γ : Inst) (x : ℝ) :
    0 ≤ ∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖ :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => norm_nonneg _

/-- The trivial bound `∫ |φ_H - φ_G| dt ≤ 4π`. -/
lemma fourierJ_le (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖) ≤ 2 * (2 * π) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := 2)
    (f := fun t : ℝ => ‖pchar Γ.FH x t - pchar Γ.FG x t‖) (fun t _ => by
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_pchar_le_one Γ.FH Γ.FH_coeff_nonneg hx (Γ.FH_eval_pos hx) t
      have h2 := norm_pchar_le_one Γ.FG Γ.FG_coeff_nonneg hx (Γ.FG_eval_pos hx) t
      linarith)
  have h3 : |π - -π| = 2 * π := by
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring
  rw [h3] at h
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact h)

/-- `I(x) ≤ (F_G(x)/F_H(x)) · J / (2π) ≤ J/(2π)` when the deficit is nonnegative. -/
lemma fourierInt_le_J (h30 : OneBlockCoeffNonneg) (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    Γ.fourierInt x ≤ (∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖) / (2 * π) := by
  have hr : Γ.FG.eval x / Γ.FH.eval x ≤ 1 := by
    rw [← Γ.exp_neg_deficit hx]
    exact Real.exp_le_one_iff.mpr (by linarith [deficit_nonneg h30 Γ hx])
  have hJ : 0 ≤ (∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖) / (2 * π) :=
    div_nonneg (fourierJ_nonneg Γ x) (by linarith [Real.pi_pos])
  unfold Inst.fourierInt
  nlinarith

/-- `I(x) ≤ 2 e^{-D(x)}`. -/
lemma fourierInt_le_exp (Γ : Inst) {x : ℝ} (hx : 0 ≤ x) :
    Γ.fourierInt x ≤ 2 * Real.exp (-Γ.deficit x) := by
  have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
  have hJ : (∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖) / (2 * π) ≤ 2 := by
    rw [div_le_iff₀ hpi]
    exact fourierJ_le Γ hx
  have he : 0 ≤ Real.exp (-Γ.deficit x) := (Real.exp_pos _).le
  rw [Inst.fourierInt, ← Γ.exp_neg_deficit hx]
  nlinarith

/-- A sufficient condition for (C.1): a lower bound `η` for the deficit and `c` for the
reference probability. -/
lemma C1_of_bound (Γ : Inst) {x ε η c : ℝ} {k : ℕ} (hx : 0 ≤ x) (hε : 0 < ε) (hη0 : 0 ≤ η)
    (hη : η ≤ Γ.deficit x) (hc0 : 0 ≤ c) (hc : c ≤ pprob Γ.FH x k)
    (h : Γ.fourierInt x ≤ ε * ((1 - Real.exp (-η)) * c)) : Γ.C1 ε k x := by
  have h1 : 1 - Real.exp (-η) ≤ Γ.relDeficit x := by
    rw [Γ.relDeficit_eq hx]
    have : Real.exp (-Γ.deficit x) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h0 : 0 ≤ 1 - Real.exp (-η) := by
    have : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h2 : (1 - Real.exp (-η)) * c ≤ Γ.relDeficit x * pprob Γ.FH x k :=
    mul_le_mul h1 hc hc0 (h0.trans h1)
  exact h.trans (mul_le_mul_of_nonneg_left h2 hε.le)

/-! ### Closure properties of negligible sequences -/

lemma Negl.mul_polyBdd {f g m : ℕ → ℝ} (hf : Negl f m) (hg : PolyBdd g m)
    (hm : Tendsto m atTop atTop) : Negl (fun n => f n * g n) m := by
  obtain ⟨B, hB⟩ := hg
  intro A
  filter_upwards [hf (A + B), hB, hm.eventually_ge_atTop 0] with n h1 h2 h3
  rw [abs_mul]
  calc |f n| * |g n| * m n ^ A ≤ |f n| * m n ^ B * m n ^ A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (pow_nonneg h3 A)
    _ = |f n| * m n ^ (A + B) := by ring
    _ ≤ 1 := h1

/-- If `c₃ e⁴ ≤ D` eventually and `D` is negligible, then `e` is negligible
(`proof.md`, line 525: "Thus `1/d` is negligible"). -/
lemma negl_of_pow_four_le {D m e : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hD : Negl D m)
    {c₃ : ℝ} (hc : 0 < c₃) (he0 : ∀ n, 0 ≤ e n) (h : ∀ᶠ n in atTop, c₃ * e n ^ 4 ≤ D n) :
    Negl e m := by
  intro A
  filter_upwards [hD (4 * A + 1), h, hm.eventually_ge_atTop (max 1 (1 / c₃))] with n h1 h2 h3
  have hm1 : 1 ≤ m n := le_trans (le_max_left _ _) h3
  have hmc : 1 / c₃ ≤ m n := le_trans (le_max_right _ _) h3
  have he4 : 0 ≤ e n ^ 4 := pow_nonneg (he0 n) 4
  have hD0 : 0 ≤ D n := le_trans (mul_nonneg hc.le he4) h2
  rw [abs_of_nonneg hD0] at h1
  rw [abs_of_nonneg (he0 n)]
  have hmA : 0 ≤ m n ^ (4 * A) := pow_nonneg (by linarith) _
  have h4 : (e n * m n ^ A) ^ 4 ≤ 1 := by
    have hy : (e n * m n ^ A) ^ 4 = e n ^ 4 * m n ^ (4 * A) := by ring
    rw [hy]
    have h5 : c₃ * (e n ^ 4 * m n ^ (4 * A)) ≤ D n * m n ^ (4 * A) := by
      have := mul_le_mul_of_nonneg_right h2 hmA
      linarith
    have h6 : D n * m n ^ (4 * A) * m n ≤ 1 := by
      rw [pow_succ] at h1; linarith
    have h7 : 1 ≤ c₃ * m n := by
      rw [div_le_iff₀ hc] at hmc; linarith
    have hy0 : 0 ≤ e n ^ 4 * m n ^ (4 * A) := mul_nonneg he4 hmA
    calc e n ^ 4 * m n ^ (4 * A) ≤ e n ^ 4 * m n ^ (4 * A) * (c₃ * m n) :=
          le_mul_of_one_le_right hy0 h7
      _ = c₃ * (e n ^ 4 * m n ^ (4 * A)) * m n := by ring
      _ ≤ D n * m n ^ (4 * A) * m n := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ ≤ 1 := h6
  by_contra hcon
  rw [not_le] at hcon
  have : 1 < (e n * m n ^ A) ^ 4 := one_lt_pow₀ hcon (by norm_num)
  linarith

/-! ### Consequences of Lemma 4.4 and of the one-block inequality -/

/-- `D(x) ≥ D(ρ/d) ≥ c (T (ρ/d)³ + U (ρ/d)⁴)` for `d x ≥ ρ`. -/
lemma deficit_ge_of_C5 (h30 : OneBlockCoeffNonneg) {ρ c C : ℝ} (hρ : 0 < ρ) (h5 : C5 ρ c C)
    (Γ : Inst) (hd : 0 < Γ.d) {x : ℝ} (hx : ρ ≤ Γ.d * x) :
    c * (Γ.T * (ρ / Γ.d) ^ 3 + Γ.U * (ρ / Γ.d) ^ 4) ≤ Γ.deficit x := by
  have hd' : (0 : ℝ) < Γ.d := Nat.cast_pos.mpr hd
  have hx0 : 0 < ρ / Γ.d := div_pos hρ hd'
  have he : (Γ.d : ℝ) * (ρ / Γ.d) = ρ := by field_simp
  have h1 := (h5 Γ (ρ / Γ.d) hx0 (le_of_eq he)).1
  have h2 : ρ / Γ.d ≤ x := by
    rw [div_le_iff₀ hd']; linarith [mul_comm (Γ.d : ℝ) x]
  exact h1.trans (deficit_mono h30 Γ hx0.le h2)

/-- If the two matching polynomials differ, there is a triangle or a three-edge path with
nonadjacent ends. -/
lemma defect_of_ne (hnd : NoDefect) (Γ : Inst) (hne : Γ.FG ≠ Γ.FH) :
    (1 : ℝ) ≤ (Γ.T : ℝ) + Γ.U := by
  have h : ¬ (Γ.T = 0 ∧ Γ.U = 0) := fun h => hne (by rw [Inst.FG, Inst.FH, hnd Γ h.1 h.2])
  have h' : 1 ≤ Γ.T + Γ.U := by omega
  exact_mod_cast h'

/-- `D(x) ≥ c₃ / d⁴` for `d x ≥ ρ` when the graphs differ (`proof.md`, line 525). -/
lemma deficit_ge_inv_pow (h30 : OneBlockCoeffNonneg) {ρ c C : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (h5 : C5 ρ c C) (hnd : NoDefect) (Γ : Inst) (hd : 0 < Γ.d) (hne : Γ.FG ≠ Γ.FH) {x : ℝ}
    (hx : ρ ≤ Γ.d * x) :
    c * min (ρ ^ 3) (ρ ^ 4) * (1 / (Γ.d : ℝ)) ^ 4 ≤ Γ.deficit x := by
  refine le_trans ?_ (deficit_ge_of_C5 h30 hρ h5 Γ hd hx)
  have hTU := defect_of_ne hnd Γ hne
  have hT : (0 : ℝ) ≤ Γ.T := Nat.cast_nonneg _
  have hU : (0 : ℝ) ≤ Γ.U := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ Γ.d := by exact_mod_cast hd
  set e : ℝ := 1 / (Γ.d : ℝ) with he
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one (by linarith)]; exact hd'
  set μ : ℝ := min (ρ ^ 3) (ρ ^ 4) with hμ
  have hμ0 : 0 < μ := lt_min (pow_pos hρ 3) (pow_pos hρ 4)
  have hμ3 : μ ≤ ρ ^ 3 := min_le_left _ _
  have hμ4 : μ ≤ ρ ^ 4 := min_le_right _ _
  have h3 : (ρ / Γ.d) ^ 3 = ρ ^ 3 * e ^ 3 := by rw [he]; ring
  have h4 : (ρ / Γ.d) ^ 4 = ρ ^ 4 * e ^ 4 := by rw [he]; ring
  have he34 : e ^ 4 ≤ e ^ 3 := by
    have : e ^ 4 = e ^ 3 * e := by ring
    rw [this]
    exact mul_le_of_le_one_right (pow_nonneg he0.le 3) he1
  have he4 : 0 ≤ e ^ 4 := pow_nonneg he0.le 4
  have ha : μ * e ^ 4 ≤ ρ ^ 3 * e ^ 3 :=
    (mul_le_mul_of_nonneg_left he34 hμ0.le).trans
      (mul_le_mul_of_nonneg_right hμ3 (pow_nonneg he0.le 3))
  have hb : μ * e ^ 4 ≤ ρ ^ 4 * e ^ 4 := mul_le_mul_of_nonneg_right hμ4 he4
  rw [h3, h4, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h6 : μ * e ^ 4 ≤ ((Γ.T : ℝ) + Γ.U) * (μ * e ^ 4) :=
    le_mul_of_one_le_left (mul_nonneg hμ0.le he4) hTU
  have h7 := mul_le_mul_of_nonneg_left ha hT
  have h8 := mul_le_mul_of_nonneg_left hb hU
  linarith

/-! ### The scale of the saddle (`proof.md`, lines 527–530) -/

/-- At a saddle the block mean is `k / r`. -/
lemma saddle_block (Γ : Inst) {k : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x) :
    (Γ.r : ℝ) * pmean (blockR Γ.d) x = k := by
  have h := hs.2
  rw [Γ.FH_eq_pow, pmean_pow _ _ (Inst.blockR_eval_pos Γ.d hs.1.le).ne'] at h
  exact h

/-- `proof.md`, lines 527–530.  At a saddle with `d x > ρ`, `m = min(k, N - k)` large and
`d ≥ m²`: the minimum is `N - k`, and `d / x ≤ m³`. -/
lemma saddle_scale (hbs : BlockScale) (Γ : Inst) {k : ℕ} {x ρ : ℝ} (hs : Γ.IsSaddle k x)
    (hkN : k ≤ Γ.N) (hr : 0 < Γ.r) (hρ : 0 < ρ) (hdx : ρ < Γ.d * x) (hm3 : 3 ≤ Γ.mIn k)
    (hmρ : 1 / min (1 / 2) (ρ / 4) < Γ.mIn k) (hd : Γ.mIn k ^ 2 ≤ Γ.d) :
    Γ.vac k = Γ.mIn k ∧ (Γ.d : ℝ) / x ≤ Γ.mIn k ^ 3 := by
  have hq := saddle_block Γ hs
  obtain ⟨hx, -⟩ := hs
  obtain ⟨h1, h2, h3⟩ := hbs Γ.d x hx
  set q := pmean (blockR Γ.d) x with hqdef
  set V := pvar (blockR Γ.d) x with hVdef
  have hr1 : (1 : ℝ) ≤ Γ.r := by exact_mod_cast hr
  have hNr : (Γ.N : ℝ) = Γ.d * Γ.r := by simp [Inst.N]
  have hmin : 0 ≤ min ((Γ.d : ℝ) - q) q := by linarith
  have hg0 : 0 ≤ (Γ.d : ℝ) - q := le_trans hmin (min_le_left _ _)
  have hq0 : 0 ≤ q := le_trans hmin (min_le_right _ _)
  have hV0 : 0 ≤ V := le_trans (by linarith) h2
  have hVg : V ≤ (Γ.d : ℝ) - q := h3.trans (min_le_left _ _)
  have hmk : Γ.mIn k ≤ k := by
    rw [Inst.mIn]; exact_mod_cast min_le_left _ _
  have hvacN : Γ.vac k = (Γ.N : ℝ) - k := by rw [Inst.vac, Nat.cast_sub hkN]
  set ρ' : ℝ := min (1 / 2) (ρ / 4) with hρ'
  have hρ'pos : 0 < ρ' := lt_min (by norm_num) (by positivity)
  have hd0 : (0 : ℝ) ≤ Γ.d := Nat.cast_nonneg _
  -- `q ≥ ρ' d`
  have hqd : ρ' * Γ.d ≤ q := by
    rcases le_or_gt ((Γ.d : ℝ) - q) (Γ.d / 2) with hg | hg
    · have h5 : ρ' ≤ 1 / 2 := min_le_left _ _
      have := mul_le_mul_of_nonneg_right h5 hd0
      linarith
    · have h5 : ρ' ≤ ρ / 4 := min_le_right _ _
      have hxg : x * ((Γ.d : ℝ) - q) ^ 2 ≤ q := by
        have := mul_nonneg hx.le hV0
        nlinarith
      have hg2 : (Γ.d : ℝ) / 2 * ((Γ.d : ℝ) / 2) ≤ ((Γ.d : ℝ) - q) ^ 2 := by
        rw [sq]
        exact mul_le_mul hg.le hg.le (by linarith) hg0
      have h6 : x * ((Γ.d : ℝ) / 2 * ((Γ.d : ℝ) / 2)) ≤ q :=
        le_trans (mul_le_mul_of_nonneg_left hg2 hx.le) hxg
      have h7 : ρ' * Γ.d ≤ ρ / 4 * Γ.d := mul_le_mul_of_nonneg_right h5 hd0
      have h8 : ρ * Γ.d ≤ Γ.d * x * Γ.d := mul_le_mul_of_nonneg_right hdx.le hd0
      nlinarith
  have hm0 : 0 < Γ.mIn k := by linarith
  have hk1 : ρ' * Γ.mIn k ^ 2 ≤ k := by
    have h5 : q ≤ Γ.r * q := le_mul_of_one_le_left hq0 hr1
    have h6 : ρ' * Γ.mIn k ^ 2 ≤ ρ' * Γ.d := mul_le_mul_of_nonneg_left hd hρ'pos.le
    linarith
  have hkm : Γ.mIn k < k := by
    have h6 : 1 < ρ' * Γ.mIn k := by
      rw [div_lt_iff₀ hρ'pos] at hmρ; linarith
    have h7 : Γ.mIn k * 1 < Γ.mIn k * (ρ' * Γ.mIn k) := mul_lt_mul_of_pos_left h6 hm0
    nlinarith
  have hvac : Γ.vac k = Γ.mIn k := by
    have hlt : min k (Γ.N - k) < k := by
      have h5 : ((min k (Γ.N - k) : ℕ) : ℝ) < (k : ℝ) := hkm
      exact_mod_cast h5
    rw [Inst.vac, Inst.mIn]
    congr 1
    omega
  have hrg : (Γ.r : ℝ) * ((Γ.d : ℝ) - q) = Γ.mIn k := by
    rw [← hvac, hvacN, hNr, ← hq]; ring
  have hg : (Γ.d : ℝ) - q ≤ Γ.mIn k := by
    rw [← hrg]; exact le_mul_of_one_le_left hg0 hr1
  have h2m : 2 * Γ.mIn k ≤ Γ.d := by nlinarith
  have hq2 : (Γ.d : ℝ) / 2 ≤ q := by linarith
  have hgV : ((Γ.d : ℝ) - q) ^ 2 + V ≤ Γ.mIn k ^ 2 + Γ.mIn k := by
    have : ((Γ.d : ℝ) - q) ^ 2 ≤ Γ.mIn k ^ 2 := pow_le_pow_left₀ hg0 hg 2
    linarith
  have hq3 : q ≤ x * (Γ.mIn k ^ 2 + Γ.mIn k) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_left hgV hx.le
  have hm3' : 2 * (Γ.mIn k ^ 2 + Γ.mIn k) ≤ Γ.mIn k ^ 3 := by nlinarith [sq_nonneg (Γ.mIn k)]
  refine ⟨hvac, ?_⟩
  rw [div_le_iff₀ hx]
  have := mul_le_mul_of_nonneg_left hm3' hx.le
  linarith

/-! ### Theorem 4.1 (`proof.md`, C.9) -/

/-- **Theorem 4.1** (`proof.md`, lines 523–531): the interior theorem from the lemmas of
Section 4. -/
theorem interiorTheorem_of (h30 : OneBlockCoeffNonneg) (hbs : BlockScale) (hL2 : LargeDeficit)
    (hgap : SmallActivityGap) (hnd : NoDefect) (hsa : SmallActivity) (hes : EditStability)
    (hse : SignedEdits) : InteriorTheorem := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- a violating sequence with `min(k, N - k) ≥ n + 1`
  choose S k x hsad hk hkN hbad using fun n : ℕ => hcon (n + 1)
  obtain ⟨ρ, c, C, hρ, hc, hC, h5⟩ := hgap
  set m : ℕ → ℝ := fun n => (S n).mIn (k n) with hmdef
  have hmn : ∀ n : ℕ, (n : ℝ) ≤ m n := by
    intro n
    have h1 : n ≤ min (k n) ((S n).N - k n) := le_min (by have := hk n; omega)
      (by have := hkN n; omega)
    simp only [hmdef, Inst.mIn]
    exact_mod_cast h1
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono hmn tendsto_natCast_atTop_atTop
  have hxpos : ∀ n, 0 < x n := fun n => (hsad n).1
  have hNpos : ∀ n, 0 < (S n).d * (S n).r := fun n => by
    have := hkN n
    have h2 : (S n).N = (S n).d * (S n).r := rfl
    omega
  have hdpos : ∀ n, 0 < (S n).d := fun n => Nat.pos_of_ne_zero fun h => by
    have := hNpos n; rw [h] at this; simp at this
  have hrpos : ∀ n, 0 < (S n).r := fun n => Nat.pos_of_ne_zero fun h => by
    have := hNpos n; rw [h] at this; simp at this
  have hne : ∀ n, (S n).FG ≠ (S n).FH := fun n h =>
    hbad n ((S n).C1_of_eq h ε (k n) (hxpos n).le)
  -- Step 1 (Lemma 4.3): the deficit is negligible
  have hD : Negl (fun n => (S n).deficit (x n)) m := by
    by_contra hnot
    simp only [Negl, not_forall] at hnot
    obtain ⟨A, hA⟩ := hnot
    rw [not_eventually] at hA
    obtain ⟨φ, hφ, hφA⟩ := extraction_of_frequently_atTop hA
    have hge : ∀ n, 1 ≤ (S (φ n)).deficit (x (φ n)) * (S (φ n)).mIn (k (φ n)) ^ A := by
      intro n
      have h1 := hφA n
      rw [not_le, abs_of_nonneg (deficit_nonneg h30 _ (hxpos _).le)] at h1
      exact h1.le
    have hc1 := hL2 (S ∘ φ) (k ∘ φ) (x ∘ φ) (fun n => hsad (φ n))
      (hm.comp hφ.tendsto_atTop) ⟨A, Eventually.of_forall hge⟩ ε hε
    obtain ⟨n, hn⟩ := hc1.exists
    exact hbad (φ n) hn
  -- Step 2 (small-activity application): `d x > ρ` eventually
  have hdx : ∀ᶠ n in atTop, ρ < (S n).d * x n := by
    by_contra hnot
    rw [not_eventually] at hnot
    obtain ⟨φ, hφ, hφA⟩ := extraction_of_frequently_atTop hnot
    have hc1 := hsa ρ c C hρ hc hC h5 (S ∘ φ) (k ∘ φ) (x ∘ φ) (fun n => hsad (φ n))
      (hm.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => not_lt.mp (hφA n))
      ((hD.tendsto_zero hm).comp hφ.tendsto_atTop) ε hε
    obtain ⟨n, hn⟩ := hc1.exists
    exact hbad (φ n) hn
  -- Step 3: `1/d` is negligible
  have hinv : Negl (fun n => 1 / ((S n).d : ℝ)) m := by
    refine negl_of_pow_four_le hm hD (c₃ := c * min (ρ ^ 3) (ρ ^ 4))
      (mul_pos hc (lt_min (pow_pos hρ 3) (pow_pos hρ 4))) (fun n => by positivity) ?_
    filter_upwards [hdx] with n hn
    exact deficit_ge_inv_pow h30 hρ hc h5 hnd (S n) (hdpos n) (hne n) hn.le
  -- Step 4: the scale of the saddle
  have hscale : ∀ᶠ n in atTop,
      (S n).vac (k n) = m n ∧ ((S n).d : ℝ) / x n ≤ m n ^ 3 := by
    filter_upwards [hdx, hinv 2, hm.eventually_ge_atTop 3,
      hm.eventually_gt_atTop (1 / min (1 / 2) (ρ / 4))] with n h1 h2 h3 h4
    refine saddle_scale hbs (S n) (hsad n) (by have := hkN n; omega) (hrpos n) hρ h1 h3 h4 ?_
    have hd' : (0 : ℝ) < (S n).d := Nat.cast_pos.mpr (hdpos n)
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul, div_le_one hd'] at h2
    exact h2
  have hpoly : PolyBdd (fun n => ((S n).d : ℝ) / x n) m := ⟨3, by
    filter_upwards [hscale] with n hn
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (hxpos n).le)]
    exact hn.2⟩
  -- Steps 5 and 6: Lemmas 4.8 and 4.9
  obtain ⟨a, ha, hedit⟩ := hes S x m hm hdpos hxpos hinv hpoly hD
  have hvm : ∀ᶠ n in atTop, m n = (S n).vac (k n) := hscale.mono fun n hn => hn.1.symm
  have hc1 := hse S k x a hsad (hm.congr' hvm) (hinv.congr_param hvm) (ha.congr_param hvm)
    hedit ε hε
  obtain ⟨n, hn⟩ := hc1.exists
  exact hbad n hn

/-! ### Lemma 4.8 from its parts (`proof.md`, lines 458–461) -/

/-- `D'(y) = Δ(y) / y` for `y > 0`. -/
lemma hasDerivAt_deficit (Γ : Inst) {y : ℝ} (hy : 0 < y) :
    HasDerivAt Γ.deficit (Γ.meanGap y / y) y := by
  have hG := Γ.FG_eval_pos hy.le
  have hH := Γ.FH_eval_pos hy.le
  have h1 : HasDerivAt (fun y => Γ.FH.eval y / Γ.FG.eval y)
      (((derivative Γ.FH).eval y * Γ.FG.eval y - Γ.FH.eval y * (derivative Γ.FG).eval y)
        / Γ.FG.eval y ^ 2) y :=
    (Γ.FH.hasDerivAt y).div (Γ.FG.hasDerivAt y) hG.ne'
  have h2 := h1.log (div_pos hH hG).ne'
  have h3 : Γ.meanGap y / y
      = ((derivative Γ.FH).eval y * Γ.FG.eval y - Γ.FH.eval y * (derivative Γ.FG).eval y)
        / Γ.FG.eval y ^ 2 / (Γ.FH.eval y / Γ.FG.eval y) := by
    unfold Inst.meanGap pmean
    field_simp
  rw [h3]
  exact h2

lemma Inst.Wedge_nonneg (Γ : Inst) (M : Finset (Sym2 Γ.V)) (u v : Γ.V) : 0 ≤ Γ.Wedge M u v :=
  div_nonneg (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (by positivity) (by positivity))

lemma Inst.W_nonneg (Γ : Inst) (M : Finset (Sym2 Γ.V)) : 0 ≤ Γ.W M := by
  refine div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_) (by norm_num)
  split_ifs
  · exact Γ.Wedge_nonneg M u v
  · exact le_rfl

lemma Inst.expect_nonneg (Γ : Inst) {y : ℝ} (hy : 0 ≤ y) {f : Finset (Sym2 Γ.V) → ℝ}
    (hf : ∀ M, 0 ≤ f M) : 0 ≤ Γ.expect y f :=
  div_nonneg (Finset.sum_nonneg fun M _ => mul_nonneg (pow_nonneg hy _) (hf M))
    (Finset.sum_nonneg fun M _ => pow_nonneg hy _)

/-- `proof.md`, line 458: an activity `y ∈ [Y/2, Y]`, `Y = min(d, x)`, at which the gap of the
means is at most `2 D(x)` (the source has `D(x)/log 2`; the mean value theorem gives `2`). -/
lemma exists_small_meanGap (h30 : OneBlockCoeffNonneg) (Γ : Inst) (hd : 0 < Γ.d) {x : ℝ}
    (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ y ≤ Γ.d ∧ (Γ.d : ℝ) / y ≤ 2 * max 1 (Γ.d / x) ∧
      Γ.meanGap y ≤ 2 * Γ.deficit x := by
  have hd' : (0 : ℝ) < Γ.d := Nat.cast_pos.mpr hd
  set Y : ℝ := min (Γ.d : ℝ) x with hY
  have hY0 : 0 < Y := lt_min hd' hx
  have hab : Y / 2 < Y := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Γ.deficit (fun y => Γ.meanGap y / y) hab
    (fun y hy => (hasDerivAt_deficit Γ (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_deficit Γ (by linarith [hy.1]))
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  have hYd : Y ≤ Γ.d := min_le_left _ _
  have hYx : Y ≤ x := min_le_right _ _
  refine ⟨ξ, hξ0, by linarith [hξ.2], ?_, ?_⟩
  · have h1 : (Γ.d : ℝ) / ξ ≤ Γ.d / (Y / 2) :=
      div_le_div_of_nonneg_left hd'.le (by linarith) hξ.1.le
    have h2 : (Γ.d : ℝ) / (Y / 2) = 2 * (Γ.d / Y) := by field_simp
    have h3 : (Γ.d : ℝ) / Y ≤ max 1 (Γ.d / x) := by
      rcases le_total (Γ.d : ℝ) x with h | h
      · rw [hY, min_eq_left h, div_self hd'.ne']; exact le_max_left _ _
      · rw [hY, min_eq_right h]; exact le_max_right _ _
    linarith
  · have hmono : Γ.deficit (Y / 2) ≤ Γ.deficit Y := deficit_mono h30 Γ (by linarith) hab.le
    have h0 : 0 ≤ Γ.deficit (Y / 2) := deficit_nonneg h30 Γ (by linarith)
    have hYx' : Γ.deficit Y ≤ Γ.deficit x := deficit_mono h30 Γ hY0.le hYx
    rw [div_eq_iff hξ0.ne'] at hslope
    have h4 : (Γ.deficit Y - Γ.deficit (Y / 2)) / (Y - Y / 2) * ξ
        = 2 * (Γ.deficit Y - Γ.deficit (Y / 2)) * (ξ / Y) := by field_simp; ring
    have h5 : ξ / Y ≤ 1 := by rw [div_le_one hY0]; exact hξ.2.le
    have h6 : 2 * (Γ.deficit Y - Γ.deficit (Y / 2)) * (ξ / Y)
        ≤ 2 * (Γ.deficit Y - Γ.deficit (Y / 2)) * 1 :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    rw [hslope, h4]
    linarith

/-- **Lemma 4.8** (`proof.md`, lines 454–471) from the mismatch lemma, the sparse set of bad
edges, Lemma 4.4, the one-block inequality and the rounding statement. -/
theorem editStability_of (h30 : OneBlockCoeffNonneg) (hgap : SmallActivityGap)
    (hmis : Mismatch) (hsb : SparseBadEdges) (hround : Rounding) : EditStability := by
  intro S x m hm hdpos hxpos hinv hpoly hD
  obtain ⟨ρ, c, C, hρ, hc, hC, h5⟩ := hgap
  obtain ⟨θ, hθ, d₀, hround⟩ := hround
  choose y hy0 hyd hyr hyg using fun n => exists_small_meanGap h30 (S n) (hdpos n) (hxpos n)
  have hd' : ∀ n, (0 : ℝ) < (S n).d := fun n => Nat.cast_pos.mpr (hdpos n)
  have hD0 : ∀ n, 0 ≤ (S n).deficit (x n) := fun n => deficit_nonneg h30 _ (hxpos n).le
  obtain ⟨A, hA⟩ := hpoly
  -- `d / y` is polynomially bounded
  have hratio : PolyBdd (fun n => ((S n).d : ℝ) / y n) m := ⟨A + 1, by
    filter_upwards [hA, hm.eventually_ge_atTop 2] with n h1 h2
    rw [abs_of_nonneg (div_nonneg (hd' n).le (hy0 n).le)]
    have h3 : (1 : ℝ) ≤ m n ^ A := one_le_pow₀ (by linarith)
    have h4 : max 1 (((S n).d : ℝ) / x n) ≤ m n ^ A := max_le h3 ((le_abs_self _).trans h1)
    have h5 : 2 * m n ^ A ≤ m n ^ (A + 1) := by
      rw [pow_succ, mul_comm (m n ^ A)]
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith [hyr n]⟩
  -- `E W / d` is negligible
  have hEW : Negl (fun n => (S n).expect (y n) (S n).W / (S n).d) m := by
    have hf : Negl (fun n => (S n).deficit (x n) * (((S n).d : ℝ) / y n) * (((S n).d : ℝ) / y n))
        m := (hD.mul_polyBdd hratio hm).mul_polyBdd hratio hm
    refine hf.of_le hm 400 (Eventually.of_forall fun n => ?_)
    have hr0 : 0 ≤ ((S n).d : ℝ) / y n := div_nonneg (hd' n).le (hy0 n).le
    have hE0 : 0 ≤ (S n).expect (y n) (S n).W :=
      (S n).expect_nonneg (hy0 n).le (S n).W_nonneg
    rw [abs_of_nonneg (div_nonneg hE0 (hd' n).le),
      abs_of_nonneg (mul_nonneg (mul_nonneg (hD0 n) hr0) hr0), div_le_iff₀ (hd' n)]
    have h1 := hmis (S n) (y n) (hy0 n) (hyd n)
    have h2 : 200 * ((S n).d : ℝ) * (((S n).d : ℝ) / y n) ^ 2 * (S n).meanGap (y n)
        ≤ 200 * ((S n).d : ℝ) * (((S n).d : ℝ) / y n) ^ 2 * (2 * (S n).deficit (x n)) :=
      mul_le_mul_of_nonneg_left (hyg n) (by positivity)
    calc (S n).expect (y n) (S n).W
        ≤ 200 * ((S n).d : ℝ) * (((S n).d : ℝ) / y n) ^ 2 * (2 * (S n).deficit (x n)) :=
          h1.trans h2
      _ = 400 * ((S n).deficit (x n) * (((S n).d : ℝ) / y n) * (((S n).d : ℝ) / y n))
            * (S n).d := by ring
  have hreg : LocalRegime S y m :=
    { tendsto := hm, pos := hy0, le := hyd, inv_d := hinv, ratio := hratio, EW := hEW }
  have hb := hsb S y m hreg
  refine ⟨fun n => (S n).b0, hb, ?_⟩
  have hDt := hD.tendsto_zero hm
  have hbt := hb.tendsto_zero hm
  have hκ3 : 0 < θ * c * ρ ^ 3 := by positivity
  have hκ4 : 0 < θ * c * ρ ^ 4 := by positivity
  filter_upwards [hinv 1, hinv (A + 1), hA, hm.eventually_ge_atTop (max (d₀ : ℝ) (max 1 ρ)),
    hDt.eventually (eventually_le_nhds hκ3), hDt.eventually (eventually_le_nhds hκ4),
    hbt.eventually (eventually_le_nhds hθ)] with n h1 h2 h3 h4 h6 h7 h8
  have hmd : (d₀ : ℝ) ≤ m n := (le_max_left _ _).trans h4
  have hm1 : (1 : ℝ) ≤ m n := ((le_max_left _ _).trans (le_max_right _ _)).trans h4
  have hmρ : ρ ≤ m n := ((le_max_right _ _).trans (le_max_right _ _)).trans h4
  have hinvd : |1 / ((S n).d : ℝ)| = 1 / (S n).d := abs_of_nonneg (by positivity)
  -- `m ≤ d`
  have hmle : m n ≤ (S n).d := by
    rw [hinvd, pow_one, div_mul_eq_mul_div, one_mul, div_le_one (hd' n)] at h1
    exact h1
  -- `m^(A+1) ≤ d ≤ m^A x`, hence `m ≤ x` and `ρ ≤ d x`
  have hmA : 0 < m n ^ A := pow_pos (by linarith) _
  have hx1 : m n ≤ x n := by
    rw [hinvd, div_mul_eq_mul_div, one_mul, div_le_one (hd' n)] at h2
    rw [abs_of_nonneg (div_nonneg (hd' n).le (hxpos n).le), div_le_iff₀ (hxpos n)] at h3
    have h9 : m n ^ A * m n ≤ m n ^ A * x n := by rw [← pow_succ]; linarith
    exact le_of_mul_le_mul_left h9 hmA
  have hd1 : (1 : ℝ) ≤ (S n).d := by exact_mod_cast hdpos n
  have hdx : ρ ≤ (S n).d * x n := by
    have : (1 : ℝ) * m n ≤ (S n).d * x n := mul_le_mul hd1 hx1 (by linarith) (by linarith)
    linarith
  have hlow := deficit_ge_of_C5 h30 hρ h5 (S n) (hdpos n) hdx
  have hT0 : (0 : ℝ) ≤ (S n).T := Nat.cast_nonneg _
  have hU0 : (0 : ℝ) ≤ (S n).U := Nat.cast_nonneg _
  have hq : 0 < ρ / ((S n).d : ℝ) := div_pos hρ (hd' n)
  refine hround (S n) ?_ ?_ ?_ ?_
  · exact_mod_cast hmd.trans hmle
  · rwa [div_le_iff₀ (hd' n)] at h8
  · -- `T ≤ θ d³`
    have hκ : 0 < c * (ρ / ((S n).d : ℝ)) ^ 3 := by positivity
    have hTk : ((S n).T : ℝ) * (c * (ρ / ((S n).d : ℝ)) ^ 3) ≤ (S n).deficit (x n) := by
      have : 0 ≤ c * (((S n).U : ℝ) * (ρ / ((S n).d : ℝ)) ^ 4) := by positivity
      linarith
    have he : θ * c * ρ ^ 3 = θ * ((S n).d : ℝ) ^ 3 * (c * (ρ / ((S n).d : ℝ)) ^ 3) := by
      field_simp
    exact le_of_mul_le_mul_right (by rw [← he]; exact hTk.trans h6) hκ
  · -- `U ≤ θ d⁴`
    have hκ : 0 < c * (ρ / ((S n).d : ℝ)) ^ 4 := by positivity
    have hUk : ((S n).U : ℝ) * (c * (ρ / ((S n).d : ℝ)) ^ 4) ≤ (S n).deficit (x n) := by
      have : 0 ≤ c * (((S n).T : ℝ) * (ρ / ((S n).d : ℝ)) ^ 3) := by positivity
      linarith
    have he : θ * c * ρ ^ 4 = θ * ((S n).d : ℝ) ^ 4 * (c * (ρ / ((S n).d : ℝ)) ^ 4) := by
      field_simp
    exact le_of_mul_le_mul_right (by rw [← he]; exact hUk.trans h7) hκ

/-! ### Theorem 5.2 for a fixed number of vacancies (`proof.md`, lines 573–595) -/

/-- The deficit is positive at every positive activity when the two polynomials differ
(`proof.md`, line 334). -/
lemma deficit_pos (h30 : OneBlockCoeffNonneg) {ρ c C : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (h5 : C5 ρ c C) (hnd : NoDefect) (Γ : Inst) (hd : 0 < Γ.d) (hne : Γ.FG ≠ Γ.FH) {x : ℝ}
    (hx : 0 < x) : 0 < Γ.deficit x := by
  have hd' : (0 : ℝ) < Γ.d := Nat.cast_pos.mpr hd
  have h0 : 0 < min x (ρ / Γ.d) := lt_min hx (div_pos hρ hd')
  have hle : (Γ.d : ℝ) * min x (ρ / Γ.d) ≤ ρ := by
    have h : min x (ρ / Γ.d) ≤ ρ / Γ.d := min_le_right _ _
    rw [le_div_iff₀ hd'] at h
    linarith
  have h1 := (h5 Γ _ h0 hle).1
  have h2 := deficit_mono h30 Γ h0.le (min_le_left x (ρ / Γ.d))
  have hTU := defect_of_ne hnd Γ hne
  have hT : (0 : ℝ) ≤ Γ.T := Nat.cast_nonneg _
  have hU : (0 : ℝ) ≤ Γ.U := Nat.cast_nonneg _
  have ha : 0 < min x (ρ / Γ.d) ^ 3 := pow_pos h0 3
  have hb : 0 < min x (ρ / Γ.d) ^ 4 := pow_pos h0 4
  have h3 : 0 < (Γ.T : ℝ) * min x (ρ / Γ.d) ^ 3 + Γ.U * min x (ρ / Γ.d) ^ 4 := by
    rcases lt_or_ge (0 : ℝ) Γ.T with h | h
    · have h4 := mul_pos h ha
      have h5 := mul_nonneg hU hb.le
      linarith
    · have hU1 : (1 : ℝ) ≤ Γ.U := by linarith
      have h4 := mul_nonneg hT ha.le
      have h5 := mul_pos (lt_of_lt_of_le one_pos hU1) hb
      linarith
  have h4 := mul_pos hc h3
  linarith

/-- `proof.md`, line 585: at a saddle with `s₀` vacancies and `s₀/r ≤ τ/4 ≤ 1/4`, one has
`d ≤ τ x`. -/
lemma saddle_scale_vac (hbs : BlockScale) (Γ : Inst) {k s₀ : ℕ} {x τ : ℝ}
    (hs : Γ.IsSaddle k x) (hks : k + s₀ = Γ.N) (hd : 0 < Γ.d) (hr : 0 < Γ.r) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hrs : (s₀ : ℝ) ≤ τ / 4 * Γ.r) : (Γ.d : ℝ) ≤ τ * x := by
  have hq := saddle_block Γ hs
  obtain ⟨hx, -⟩ := hs
  obtain ⟨h1, h2, h3⟩ := hbs Γ.d x hx
  set q := pmean (blockR Γ.d) x with hqdef
  set V := pvar (blockR Γ.d) x with hVdef
  have hr' : (0 : ℝ) < Γ.r := Nat.cast_pos.mpr hr
  have hd1 : (1 : ℝ) ≤ Γ.d := by exact_mod_cast hd
  have hN : (k : ℝ) + s₀ = Γ.d * Γ.r := by
    have h : ((k + s₀ : ℕ) : ℝ) = (Γ.N : ℝ) := by rw [hks]
    simpa [Inst.N] using h
  have hmin : 0 ≤ min ((Γ.d : ℝ) - q) q := by linarith
  have hg0 : 0 ≤ (Γ.d : ℝ) - q := le_trans hmin (min_le_left _ _)
  have hVg : V ≤ (Γ.d : ℝ) - q := h3.trans (min_le_left _ _)
  have hrg : (Γ.r : ℝ) * ((Γ.d : ℝ) - q) = s₀ := by
    have h : (Γ.r : ℝ) * ((Γ.d : ℝ) - q) = Γ.d * Γ.r - Γ.r * q := by ring
    rw [h, hq]; linarith
  have hg : (Γ.d : ℝ) - q ≤ τ / 4 := by
    have h : (Γ.r : ℝ) * ((Γ.d : ℝ) - q) ≤ Γ.r * (τ / 4) := by rw [hrg]; linarith
    exact le_of_mul_le_mul_left h hr'
  have hg1 : (Γ.d : ℝ) - q ≤ 1 := by linarith
  have hgg : ((Γ.d : ℝ) - q) ^ 2 ≤ (Γ.d : ℝ) - q := by nlinarith
  have hsum : ((Γ.d : ℝ) - q) ^ 2 + V ≤ τ / 2 := by linarith
  have h4 : q ≤ x * (τ / 2) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_left hsum hx.le
  linarith

/-- The case `D → 0` of Theorem 5.2 (`proof.md`, lines 585–595): Lemma 4.8 applies with the
auxiliary parameter `m_* = log(1/D)`. -/
lemma fewVacancies_small (h30 : OneBlockCoeffNonneg) (hbs : BlockScale) {ρ c C : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (h5 : C5 ρ c C) (hnd : NoDefect) (hes : EditStability)
    (hfe : FewVacanciesEdits) {s₀ : ℕ} (hs₀ : 0 < s₀) (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ)
    (hsad : ∀ n, (S n).IsSaddle (k n) (x n)) (hks : ∀ n, k n + s₀ = (S n).N)
    (hrt : Tendsto (fun n => (S n).r) atTop atTop) (hne : ∀ n, (S n).FG ≠ (S n).FH)
    (hDt : Tendsto (fun n => (S n).deficit (x n)) atTop (𝓝 0)) : HoldsC1 S k x := by
  have hxpos : ∀ n, 0 < x n := fun n => (hsad n).1
  have hNpos : ∀ n, 0 < (S n).d * (S n).r := fun n => by
    have := hks n
    have h2 : (S n).N = (S n).d * (S n).r := rfl
    omega
  have hdpos : ∀ n, 0 < (S n).d := fun n => Nat.pos_of_ne_zero fun h => by
    have := hNpos n; rw [h] at this; simp at this
  have hrpos : ∀ n, 0 < (S n).r := fun n => Nat.pos_of_ne_zero fun h => by
    have := hNpos n; rw [h] at this; simp at this
  have hd' : ∀ n, (0 : ℝ) < (S n).d := fun n => Nat.cast_pos.mpr (hdpos n)
  have hDpos : ∀ n, 0 < (S n).deficit (x n) := fun n =>
    deficit_pos h30 hρ hc h5 hnd (S n) (hdpos n) (hne n) (hxpos n)
  have hτ0 : 0 < min 1 (1 / ρ) := lt_min one_pos (by positivity)
  have hrR : Tendsto (fun n => ((S n).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hrt
  -- `d ≤ τ x` with `τ = min(1, 1/ρ)`
  have hscale : ∀ᶠ n in atTop, ((S n).d : ℝ) ≤ min 1 (1 / ρ) * x n := by
    filter_upwards [hrR.eventually_ge_atTop (4 * s₀ / min 1 (1 / ρ))] with n hn
    refine saddle_scale_vac hbs (S n) (hsad n) (hks n) (hdpos n) (hrpos n) hτ0
      (min_le_left _ _) ?_
    rw [div_le_iff₀ hτ0] at hn
    linarith
  have hdx : ∀ᶠ n in atTop, ρ ≤ (S n).d * x n := by
    filter_upwards [hscale] with n hn
    have h1 : min 1 (1 / ρ) ≤ 1 / ρ := min_le_right _ _
    have h2 : ((S n).d : ℝ) ≤ 1 / ρ * x n :=
      hn.trans (mul_le_mul_of_nonneg_right h1 (hxpos n).le)
    have h3 : ρ * (S n).d ≤ x n := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hρ] at h2
      linarith
    have hd1 : (1 : ℝ) ≤ (S n).d := by exact_mod_cast hdpos n
    have h4 : (1 : ℝ) * (ρ * (S n).d) ≤ (S n).d * x n :=
      mul_le_mul hd1 h3 (by positivity) (by positivity)
    nlinarith
  -- the auxiliary parameter
  set m : ℕ → ℝ := fun n => -Real.log ((S n).deficit (x n)) with hm
  have hmt : Tendsto m atTop atTop := by
    have h1 : Tendsto (fun n => (S n).deficit (x n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hDt, Eventually.of_forall hDpos⟩
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  have hDexp : ∀ n, (S n).deficit (x n) = Real.exp (-m n) := fun n => by
    show (S n).deficit (x n) = Real.exp (-(-Real.log ((S n).deficit (x n))))
    rw [neg_neg, Real.exp_log (hDpos n)]
  have hDn : Negl (fun n => (S n).deficit (x n)) m := by
    intro A
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero A).comp hmt
    filter_upwards [h1.eventually (eventually_le_nhds one_pos)] with n hn
    simp only [Function.comp_apply] at hn
    rw [abs_of_pos (hDpos n), hDexp n]
    linarith [mul_comm (Real.exp (-m n)) (m n ^ A)]
  have hinv : Negl (fun n => 1 / ((S n).d : ℝ)) m := by
    refine negl_of_pow_four_le hmt hDn (c₃ := c * min (ρ ^ 3) (ρ ^ 4))
      (mul_pos hc (lt_min (pow_pos hρ 3) (pow_pos hρ 4))) (fun n => by positivity) ?_
    filter_upwards [hdx] with n hn
    exact deficit_ge_inv_pow h30 hρ hc h5 hnd (S n) (hdpos n) (hne n) hn
  have hpoly : PolyBdd (fun n => ((S n).d : ℝ) / x n) m := ⟨0, by
    filter_upwards [hscale] with n hn
    rw [abs_of_nonneg (div_nonneg (hd' n).le (hxpos n).le), pow_zero, div_le_one (hxpos n)]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 (1 / ρ)) (hxpos n).le
    linarith⟩
  obtain ⟨a, ha, hedit⟩ := hes S x m hmt hdpos hxpos hinv hpoly hDn
  have hdt : Tendsto (fun n => (S n).d) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' atTop ?_ hmt
    filter_upwards [hinv 1] with n h1
    rw [abs_of_nonneg (by positivity), pow_one, div_mul_eq_mul_div, one_mul,
      div_le_one (hd' n)] at h1
    exact h1
  exact hfe s₀ hs₀ S k x a hsad hks hrt hdt (ha.tendsto_zero hmt) hedit

/-- **Theorem 5.2 for a fixed number of vacancies** (`proof.md`, lines 573–595): the
subsequence argument with the three cases `D → ∞`, `D` bounded away from `0` and `∞`,
`D → 0`. -/
theorem fixedVacancy_of (h30 : OneBlockCoeffNonneg) (hbs : BlockScale)
    (hgap : SmallActivityGap) (hnd : NoDefect) (hes : EditStability) (hpm : PoissonMass)
    (hbd : BoundedDeficit) (hfe : FewVacanciesEdits) : FixedVacancy := by
  intro s₀ hs₀ ε hε
  by_contra hcon
  push Not at hcon
  -- a violating sequence with `r ≥ n`
  choose S k x hsad hks hr hbad using fun n : ℕ => hcon n
  obtain ⟨ρ, c, C, hρ, hc, hC, h5⟩ := hgap
  have hrt : Tendsto (fun n => (S n).r) atTop atTop := tendsto_atTop_mono hr tendsto_id
  have hxpos : ∀ n, 0 < x n := fun n => (hsad n).1
  have hne : ∀ n, (S n).FG ≠ (S n).FH := fun n h =>
    hbad n ((S n).C1_of_eq h ε (k n) (hxpos n).le)
  have hD0 : ∀ n, 0 ≤ (S n).deficit (x n) := fun n => deficit_nonneg h30 _ (hxpos n).le
  -- the reference probability has a positive limit
  have hp := hpm s₀ hs₀ S k x hsad hks hrt
  have hL : 0 < Real.exp (-(s₀ : ℝ)) * (s₀ : ℝ) ^ s₀ / (s₀.factorial : ℝ) := by positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.exp (-(s₀ : ℝ)) * (s₀ : ℝ) ^ s₀ / (s₀.factorial : ℝ) :=
    ⟨_, rfl⟩
  rw [← hLdef] at hp hL
  have hpc : ∀ᶠ n in atTop, L / 2 ≤ pprob (S n).FH (x n) (k n) :=
    hp.eventually (eventually_ge_nhds (by linarith))
  by_cases hI : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η ≤ (S n).deficit (x n)
  · obtain ⟨η, hη, hηD⟩ := hI
    have hη1 : 0 < 1 - Real.exp (-η) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hB : 0 < ε * ((1 - Real.exp (-η)) * (L / 2)) := by positivity
    by_cases hII : ∃ D₁ : ℝ, ∃ᶠ n in atTop, (S n).deficit (x n) ≤ D₁
    · -- deficits bounded away from `0` and `∞` on a subsequence
      obtain ⟨D₁, hD₁⟩ := hII
      obtain ⟨φ, hφ, hφD⟩ := extraction_of_frequently_atTop (hD₁.and_eventually (hηD.and hpc))
      have hJ := hbd s₀ hs₀ (S ∘ φ) (k ∘ φ) (x ∘ φ) (fun n => hsad (φ n))
        (fun n => hks (φ n)) (hrt.comp hφ.tendsto_atTop)
        ⟨η, D₁, hη, Eventually.of_forall fun n => ⟨(hφD n).2.1, (hφD n).1⟩⟩
      have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
      have hev := hJ.eventually (eventually_le_nhds (mul_pos hB hpi))
      obtain ⟨n, hn⟩ := hev.exists
      refine hbad (φ n) (C1_of_bound (S (φ n)) (hxpos _).le hε hη.le (hφD n).2.1
        (by linarith) (hφD n).2.2 ?_)
      refine (fourierInt_le_J h30 _ (hxpos _).le).trans ?_
      rw [div_le_iff₀ hpi]
      exact hn
    · -- `D → ∞`
      have h1 : ∀ᶠ n in atTop,
          ¬ (S n).deficit (x n) ≤ Real.log (2 / (ε * ((1 - Real.exp (-η)) * (L / 2)))) :=
        not_frequently.mp fun h => hII ⟨_, h⟩
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (hηD.and hpc)).exists
      refine hbad n (C1_of_bound (S n) (hxpos n).le hε hη.le hn2 (by linarith) hn3 ?_)
      have h2 := fourierInt_le_exp (S n) (hxpos n).le
      have h3 : Real.exp (-(S n).deficit (x n))
          ≤ Real.exp (-Real.log (2 / (ε * ((1 - Real.exp (-η)) * (L / 2))))) :=
        Real.exp_le_exp.mpr (by linarith [not_le.mp hn1])
      have h4 : Real.exp (-Real.log (2 / (ε * ((1 - Real.exp (-η)) * (L / 2)))))
          = ε * ((1 - Real.exp (-η)) * (L / 2)) / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      linarith
  · -- deficits tending to `0` on a subsequence
    have hfreq : ∀ j : ℕ, ∃ᶠ n in atTop, (S n).deficit (x n) < 1 / ((j : ℝ) + 1) := by
      intro j
      have h1 : ¬ ∀ᶠ n in atTop, 1 / ((j : ℝ) + 1) ≤ (S n).deficit (x n) :=
        fun h => hI ⟨_, by positivity, h⟩
      rw [not_eventually] at h1
      exact h1.mono fun n hn => not_le.mp hn
    obtain ⟨φ, hφ, hφD⟩ := extraction_forall_of_frequently hfreq
    have hDt : Tendsto (fun n => (S (φ n)).deficit (x (φ n))) atTop (𝓝 0) :=
      squeeze_zero (fun j => hD0 _) (fun j => (hφD j).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hc1 := fewVacancies_small h30 hbs hρ hc h5 hnd hes hfe hs₀ (S ∘ φ) (k ∘ φ) (x ∘ φ)
      (fun n => hsad (φ n)) (fun n => hks (φ n)) (hrt.comp hφ.tendsto_atTop)
      (fun n => hne (φ n)) hDt ε hε
    obtain ⟨n, hn⟩ := hc1.exists
    exact hbad (φ n) hn

/-! ### The Fourier criterion: from (C.1) to the coefficient bounds -/

/-- Theorem 4.1, the coefficient bound (`proof.md`, line 284): `m_k(G) ≤ m_k(H)` for
`K ≤ k ≤ N - K`, from the interior theorem through the Fourier criterion. -/
theorem interiorBound_of (hsad : SaddleExists) (hint : InteriorTheorem) : InteriorBound := by
  obtain ⟨K, hK⟩ := hint 1 one_pos
  refine ⟨K + 1, ?_⟩
  intro V _ G _ d r k hreg hV hk hkN
  have hkN' : k < (Inst.of G d r hreg hV).N := by
    show k < d * r
    omega
  obtain ⟨x, hx⟩ := hsad (Inst.of G d r hreg hV) k (by omega) hkN'
  exact (Inst.of G d r hreg hV).matchCount_le_of_C1 hx.1
    (hK (Inst.of G d r hreg hV) k x hx (by omega) (by show k + K ≤ d * r; omega))

/-- Theorem 5.2, the coefficient bound (`proof.md`, line 571). -/
theorem manyBlocksBound_of (hsad : SaddleExists) (hmb : ManyBlocks) : ManyBlocksBound := by
  obtain ⟨K, hK⟩ := hmb 1 one_pos
  refine ⟨K, ?_⟩
  intro V _ G _ d r k hreg hV hk0 hkN hk hrk
  obtain ⟨x, hx⟩ := hsad (Inst.of G d r hreg hV) k hk0 hkN
  exact (Inst.of G d r hreg hV).matchCount_le_of_C1 hx.1
    (hK (Inst.of G d r hreg hV) k x hx hk0 hkN hk hrk)

/-- Theorem 5.2 (`proof.md`, line 573, first sentences): a violation either has many vacancies,
excluded by the interior theorem, or one of finitely many numbers of vacancies. -/
theorem manyBlocks_of (hint : InteriorTheorem) (hfv : FixedVacancy) : ManyBlocks := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hint ε hε
  have hex : ∀ s₀ : ℕ, ∃ R : ℕ, 0 < s₀ → ∀ (Γ : Inst) (k : ℕ) (x : ℝ),
      Γ.IsSaddle k x → k + s₀ = Γ.N → R ≤ Γ.r → Γ.C1 ε k x := by
    intro s₀
    by_cases hs : 0 < s₀
    · obtain ⟨R, hR⟩ := hfv s₀ hs ε hε
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose R hR using hex
  refine ⟨K₀ + ∑ j ∈ Finset.range (K₀ + 1), R j, ?_⟩
  intro Γ k x hx hk0 hkN hk hrk
  by_cases hs : K₀ ≤ Γ.N - k
  · exact hK₀ Γ k x hx (by omega) (by omega)
  · have hle : R (Γ.N - k) ≤ ∑ j ∈ Finset.range (K₀ + 1), R j :=
      Finset.single_le_sum (f := R) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact hR (Γ.N - k) (by omega) Γ k x hx (by omega) (by omega)

/-! ### Corollary 5.3 -/

/-- Corollary 5.3 (`proof.md`, lines 597–608) from the two coefficient bounds: a violation has
`1 ≤ r ≤ C` and `1 ≤ N - k ≤ C`. -/
theorem localization_of_bounds (hfix : FixedSize) (hmb : ManyBlocksBound) : Localization := by
  obtain ⟨K, hK⟩ := hmb
  choose N₀ hN₀ using hfix
  refine ⟨K + ∑ j ∈ Finset.range K, N₀ j, ?_⟩
  intro V _ G _ d r k hreg hV hlt
  -- sizes at most two: equality
  have hk2 : 2 < k := by
    by_contra hcon
    rw [matchCount_le_two_eq G d r k hreg hV (by omega)] at hlt
    exact lt_irrefl _ hlt
  -- sizes above `N`: no matching
  have hkN : k ≤ d * r := by
    by_contra hcon
    have h0 : matchCount G k = 0 := matchCount_eq_zero_of_lt (by rw [hV]; nlinarith)
    omega
  -- size `N`: perfect matchings
  have hkN' : k ≠ d * r := by
    intro hcon
    have h1 := matchCount_perfect_le G d r hreg hV
    rw [hcon, matchCount_blockGraph_perfect] at hlt
    omega
  have hkN'' : k < d * r := lt_of_le_of_ne hkN hkN'
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hkN''; omega
    · exact h
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hkN''; omega
    · exact h
  have hrN : r ≤ d * r := Nat.le_mul_of_pos_left r hd
  refine ⟨hr, ?_, hkN'', ?_⟩
  · by_cases hkK : K ≤ k
    · have hnot : ¬ K ≤ r + (d * r - k) := fun h =>
        absurd (hK V G d r k hreg hV (by omega) hkN'' hkK h) (not_le.mpr hlt)
      omega
    · have hnot : ¬ N₀ k ≤ d * r := fun h =>
        absurd (hN₀ k V G d r hreg hV h) (not_le.mpr hlt)
      have hle : N₀ k ≤ ∑ j ∈ Finset.range K, N₀ j :=
        Finset.single_le_sum (f := N₀) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
  · by_cases hkK : K ≤ k
    · have hnot : ¬ K ≤ r + (d * r - k) := fun h =>
        absurd (hK V G d r k hreg hV (by omega) hkN'' hkK h) (not_le.mpr hlt)
      omega
    · have hnot : ¬ N₀ k ≤ d * r := fun h =>
        absurd (hN₀ k V G d r hreg hV h) (not_le.mpr hlt)
      have hle : N₀ k ≤ ∑ j ∈ Finset.range K, N₀ j :=
        Finset.single_le_sum (f := N₀) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega

/-! ### The whole chain -/

/-- Theorem 4.1 from the lemma statements of Section 4 (with Lemma 4.8 expanded). -/
theorem interiorTheorem_of_lemmas (h30 : OneBlockCoeffNonneg) (hbs : BlockScale)
    (hL2 : LargeDeficit) (hgap : SmallActivityGap) (hnd : NoDefect) (hsa : SmallActivity)
    (hmis : Mismatch) (hsb : SparseBadEdges) (hround : Rounding) (hse : SignedEdits) :
    InteriorTheorem :=
  interiorTheorem_of h30 hbs hL2 hgap hnd hsa (editStability_of h30 hgap hmis hsb hround) hse

/-- **Corollary 5.3** (`proof.md`, lines 597–608) from the lemma statements of Sections 3, 4
and 5. -/
theorem localization_of (h30 : OneBlockCoeffNonneg) (hsad : SaddleExists) (hbs : BlockScale)
    (hL2 : LargeDeficit) (hgap : SmallActivityGap) (hnd : NoDefect) (hsa : SmallActivity)
    (hmis : Mismatch) (hsb : SparseBadEdges) (hround : Rounding) (hse : SignedEdits)
    (hfix : FixedSize) (hpm : PoissonMass) (hbd : BoundedDeficit) (hfe : FewVacanciesEdits) :
    Localization := by
  have hes := editStability_of h30 hgap hmis hsb hround
  have hint := interiorTheorem_of h30 hbs hL2 hgap hnd hsa hes hse
  have hfv := fixedVacancy_of h30 hbs hgap hnd hes hpm hbd hfe
  exact localization_of_bounds hfix (manyBlocksBound_of hsad (manyBlocks_of hint hfv))

end UpperMatching
