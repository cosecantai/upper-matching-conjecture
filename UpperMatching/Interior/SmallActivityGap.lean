import UpperMatching.Interior.Statements

/-!
# Lemma 3.6(ii), equations (3.22)–(3.23): the gap at small activity

`smallActivityGap_of : TreeExpansion → SmallActivityGap`.

The input `TreeExpansion` is a statement about the coefficients `logDerivCoeff F j` of the formal
power series `z F'(z) / F(z)`.  The analytic content supplied here is:

* `Gap.eval_eq_exp_of_rec`: if a complex polynomial `F` with `F(0) = 1` and a sequence `c`
  satisfy `F' = (∑ c_{j+1} z^j) F` coefficientwise and `|c_j| R^j ≤ M q^j` with `q < 1`, then
  `∑_{j ≥ 1} c_j z^j / j` converges for `|z| < R` and its exponential is `F(z)`.  The proof
  differentiates the series term by term and shows that `F exp(-g)` has derivative zero on the
  disk.
* `Gap.exists_log`, `Gap.hasSum_log_real`: the same for `F ∈ ℚ[X]` with the coefficients
  `logDerivCoeff F j`, at complex points and (identifying the sum with the real logarithm) at
  real points.
* `Gap.c5_of_tree`: the estimates of (3.22)–(3.23) with `ρ = 1 / (2 B + 512 C₀ B⁵)`,
  `c = 1/16`, `C = 64`.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace Gap

/-! ### The analytic core -/

/-- The value of a polynomial as the sum of its (finitely supported) power series. -/
lemma hasSum_eval (P : ℂ[X]) (w : ℂ) : HasSum (fun n : ℕ => P.coeff n * w ^ n) (P.eval w) := by
  rw [Polynomial.eval_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- If `F(0) = 1`, `F' = (∑_j c_{j+1} z^j) F` coefficientwise and `|c_j| R^j ≤ M q^j` with
`q < 1`, then on the open disk of radius `R` the series `∑_{j ≥ 1} c_j z^j / j` converges and is
a logarithm of `F(z)`. -/
theorem eval_eq_exp_of_rec (F : ℂ[X]) (c : ℕ → ℂ) (hF0 : F.coeff 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℂ) + 1) * F.coeff (n + 1)
      = ∑ kl ∈ antidiagonal n, c (kl.1 + 1) * F.coeff kl.2)
    {R q M : ℝ} (hR : 0 < R) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ j : ℕ, ‖c (j + 1)‖ * R ^ (j + 1) ≤ M * q ^ (j + 1))
    {z : ℂ} (hz : ‖z‖ < R) :
    ∃ g : ℂ, HasSum (fun j : ℕ => c (j + 1) / ((j : ℂ) + 1) * z ^ (j + 1)) g ∧
      F.eval z = Complex.exp g := by
  set t : Set ℂ := Metric.ball 0 R with ht
  have htopen : IsOpen t := Metric.isOpen_ball
  have htconn : IsPreconnected t := (convex_ball (0 : ℂ) R).isPreconnected
  have h0t : (0 : ℂ) ∈ t := Metric.mem_ball_self hR
  have hzt : z ∈ t := by rw [ht, mem_ball_zero_iff]; exact hz
  set gn : ℕ → ℂ → ℂ := fun n w => c (n + 1) / ((n : ℂ) + 1) * w ^ (n + 1) with hgn
  set gn' : ℕ → ℂ → ℂ := fun n w => c (n + 1) * w ^ n with hgn'
  set u : ℕ → ℝ := fun n => M * q ^ (n + 1) / R with hu
  have hne : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n => by exact_mod_cast Nat.succ_ne_zero n
  have husum : Summable u := by
    have h := (summable_geometric_of_lt_one hq0 hq1).mul_left (M * q / R)
    refine h.congr fun n => ?_
    simp only [hu]
    ring
  have hderiv : ∀ n w, w ∈ t → HasDerivAt (gn n) (gn' n w) w := by
    intro n w _
    have h1 : HasDerivAt (fun w : ℂ => w ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * w ^ n) w := by
      simpa using hasDerivAt_pow (n + 1) w
    have h2 := h1.const_mul (c (n + 1) / ((n : ℂ) + 1))
    convert h2 using 1
    simp only [hgn']
    push_cast
    field_simp [hne n]
  have hbound : ∀ n w, w ∈ t → ‖gn' n w‖ ≤ u n := by
    intro n w hw
    have hw' : ‖w‖ ≤ R := by
      rw [ht, mem_ball_zero_iff] at hw
      exact hw.le
    calc ‖gn' n w‖ = ‖c (n + 1)‖ * ‖w‖ ^ n := by simp only [hgn', norm_mul, norm_pow]
      _ ≤ ‖c (n + 1)‖ * R ^ n := by gcongr
      _ = ‖c (n + 1)‖ * R ^ (n + 1) / R := by field_simp; ring
      _ ≤ u n := by
        simp only [hu]
        exact div_le_div_of_nonneg_right (hc n) hR.le
  have hsum0 : Summable fun n => gn n 0 := by
    have h : (fun n => gn n 0) = fun _ => (0 : ℂ) := by
      funext n
      simp [hgn]
    rw [h]
    exact summable_zero
  have hG : ∀ w ∈ t, HasDerivAt (fun y => ∑' n, gn n y) (∑' n, gn' n w) w := fun w hw =>
    hasDerivAt_tsum_of_isPreconnected husum htopen htconn hderiv hbound h0t hsum0 hw
  have hsumg : ∀ w ∈ t, Summable fun n => gn n w := fun w hw =>
    summable_of_summable_hasDerivAt_of_isPreconnected husum htopen htconn hderiv hbound h0t
      hsum0 hw
  -- the product identity `g' F = F'`
  have hprod : ∀ w ∈ t, (∑' n, gn' n w) * F.eval w = (derivative F).eval w := by
    intro w hw
    have hFs := hasSum_eval F w
    have hF's := hasSum_eval (derivative F) w
    have hn1 : Summable fun n => ‖gn' n w‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound n w hw) husum
    have hn2 : Summable fun n => ‖F.coeff n * w ^ n‖ := by
      refine summable_of_ne_finset_zero (s := range (F.natDegree + 1)) fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, norm_zero]
    rw [← hFs.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn1 hn2,
      ← hF's.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [Polynomial.coeff_derivative, mul_comm (F.coeff (n + 1)), hrec n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hkl' := Finset.HasAntidiagonal.mem_antidiagonal.1 hkl
    simp only [hgn']
    rw [← hkl', pow_add]
    ring
  set φ : ℂ → ℂ := fun w => F.eval w * Complex.exp (-(∑' n, gn n w)) with hφ
  have hφd : ∀ w ∈ t, HasDerivAt φ 0 w := by
    intro w hw
    have h1 : HasDerivAt (fun w => F.eval w) ((derivative F).eval w) w := F.hasDerivAt w
    have h2 := ((hG w hw).neg).cexp
    have h3 := h1.mul h2
    convert h3 using 1
    rw [← hprod w hw]
    ring
  have hconst : φ z = φ 0 :=
    htopen.is_const_of_deriv_eq_zero htconn
      (fun w hw => (hφd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hφd w hw).deriv) hzt h0t
  have hφ0 : φ 0 = 1 := by
    have h : (∑' n, gn n 0) = 0 := by simp [hgn]
    simp only [hφ]
    rw [h, neg_zero, Complex.exp_zero, mul_one, ← Polynomial.coeff_zero_eq_eval_zero, hF0]
  refine ⟨∑' n, gn n z, (hsumg z hzt).hasSum, ?_⟩
  have h := hconst
  rw [hφ0] at h
  simp only [hφ] at h
  rw [Complex.exp_neg] at h
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 h

/-! ### The formal logarithmic derivative -/

lemma logDerivCoeff_zero (F : ℚ[X]) : logDerivCoeff F 0 = 0 := by
  simp [logDerivCoeff]

/-- `z F' = (z F'/F) F`, coefficientwise. -/
lemma logDerivCoeff_rec (F : ℚ[X]) (hF0 : F.coeff 0 ≠ 0) (n : ℕ) :
    (n : ℚ) * F.coeff n = ∑ kl ∈ antidiagonal n, logDerivCoeff F kl.1 * F.coeff kl.2 := by
  have h : (((X * derivative F : ℚ[X]) : PowerSeries ℚ) * ((F : ℚ[X]) : PowerSeries ℚ)⁻¹)
      * ((F : ℚ[X]) : PowerSeries ℚ) = ((X * derivative F : ℚ[X]) : PowerSeries ℚ) := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simpa using hF0), mul_one]
  have h2 := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h2
  simp only [Polynomial.coeff_coe] at h2
  have h3 : (X * derivative F : ℚ[X]).coeff n = (n : ℚ) * F.coeff n := by
    rcases n with _ | m
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [← h3, ← h2]
  rfl

lemma logDerivCoeff_rec_succ (F : ℚ[X]) (hF0 : F.coeff 0 ≠ 0) (n : ℕ) :
    ((n : ℚ) + 1) * F.coeff (n + 1)
      = ∑ kl ∈ antidiagonal n, logDerivCoeff F (kl.1 + 1) * F.coeff kl.2 := by
  have h := logDerivCoeff_rec F hF0 (n + 1)
  rw [Finset.Nat.sum_antidiagonal_succ, logDerivCoeff_zero, zero_mul, zero_add] at h
  rw [← h]
  push_cast
  ring

/-- The logarithm series of a rational polynomial with `F(0) = 1` at a complex point: if
`|c_j| ≤ M K^j` for the coefficients `c_j` of `z F'/F`, the series `∑_{j ≥ 1} c_j z^j / j`
converges for `K |z| ≤ 1/2` and its exponential is `F(z)`. -/
theorem exists_log (F : ℚ[X]) (hF0 : F.coeff 0 = 1) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hc : ∀ j : ℕ, 1 ≤ j → |((logDerivCoeff F j : ℚ) : ℝ)| ≤ M * K ^ j)
    {z : ℂ} (hz : K * ‖z‖ ≤ 1 / 2) :
    ∃ g : ℂ,
      HasSum (fun j : ℕ => ((logDerivCoeff F (j + 1) : ℚ) : ℂ) / ((j : ℂ) + 1) * z ^ (j + 1)) g ∧
      (F.map (algebraMap ℚ ℂ)).eval z = Complex.exp g := by
  set R : ℝ := ‖z‖ + 1 / (4 * (K + 1)) with hR
  have hpos : 0 < 1 / (4 * (K + 1)) := by positivity
  have hRpos : 0 < R := by
    have := norm_nonneg z
    linarith
  have hzR : ‖z‖ < R := by linarith
  have hKR : K * R ≤ 3 / 4 := by
    have h : K * (1 / (4 * (K + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    rw [hR, mul_add]
    linarith
  have hKR0 : 0 ≤ K * R := mul_nonneg hK hRpos.le
  refine eval_eq_exp_of_rec (F.map (algebraMap ℚ ℂ)) (fun j => ((logDerivCoeff F j : ℚ) : ℂ))
    ?_ ?_ hRpos (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) (M := M) ?_ hzR
  · simp [hF0]
  · intro n
    have h := logDerivCoeff_rec_succ F (by rw [hF0]; exact one_ne_zero) n
    have h' := congrArg (fun q : ℚ => (q : ℂ)) h
    simp only [Polynomial.coeff_map, eq_ratCast]
    push_cast at h'
    exact h'
  · intro j
    have h := hc (j + 1) (by omega)
    have hn : ‖((logDerivCoeff F (j + 1) : ℚ) : ℂ)‖ = |((logDerivCoeff F (j + 1) : ℚ) : ℝ)| := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hn]
    calc |((logDerivCoeff F (j + 1) : ℚ) : ℝ)| * R ^ (j + 1)
        ≤ M * K ^ (j + 1) * R ^ (j + 1) := by gcongr
      _ = M * (K * R) ^ (j + 1) := by rw [mul_pow]; ring
      _ ≤ M * (3 / 4) ^ (j + 1) := by gcongr

lemma eval_map_ofReal (F : ℚ[X]) (x : ℝ) :
    (F.map (algebraMap ℚ ℂ)).eval (x : ℂ) = (((F.map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ F (algebraMap ℚ ℝ) Complex.ofRealHom x
  rw [Complex.ofRealHom_eq_coe] at h
  rw [h]
  congr 1

/-- The logarithm series at a real point sums to the real logarithm. -/
theorem hasSum_log_real (F : ℚ[X]) (hF0 : F.coeff 0 = 1) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hc : ∀ j : ℕ, 1 ≤ j → |((logDerivCoeff F j : ℚ) : ℝ)| ≤ M * K ^ j)
    {x : ℝ} (hx : K * |x| ≤ 1 / 2) :
    HasSum (fun j : ℕ => ((logDerivCoeff F (j + 1) : ℚ) : ℝ) / ((j : ℝ) + 1) * x ^ (j + 1))
      (Real.log ((F.map (algebraMap ℚ ℝ)).eval x)) := by
  obtain ⟨g, hg, hexp⟩ := exists_log F hF0 hK hM hc (z := (x : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)
  have hfun : (fun j : ℕ => ((logDerivCoeff F (j + 1) : ℚ) : ℂ) / ((j : ℂ) + 1) * (x : ℂ) ^ (j + 1))
      = fun j : ℕ =>
        ((((logDerivCoeff F (j + 1) : ℚ) : ℝ) / ((j : ℝ) + 1) * x ^ (j + 1) : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  rw [hfun] at hg
  have hre := Complex.reCLM.hasSum hg
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hgr : g = ((g.re : ℝ) : ℂ) := hg.unique (Complex.hasSum_ofReal.2 hre)
  rw [eval_map_ofReal, hgr, ← Complex.ofReal_exp] at hexp
  have h := Complex.ofReal_injective hexp
  rw [h, Real.log_exp]
  exact hre

/-! ### The two series sums of the main terms -/

/-- The main terms of `ℓ_{j+1} x^{j+1}`: `3 A₃` at `j + 1 = 3` and `4 A₄` at `j + 1 = 4`. -/
noncomputable def mainTerm (A₃ A₄ : ℝ) (j : ℕ) : ℝ :=
  if j = 2 then 3 * A₃ else if j = 3 then 4 * A₄ else 0

lemma hasSum_mainTerm (A₃ A₄ : ℝ) : HasSum (mainTerm A₃ A₄) (3 * A₃ + 4 * A₄) := by
  have h : HasSum (mainTerm A₃ A₄) (∑ j ∈ ({2, 3} : Finset ℕ), mainTerm A₃ A₄ j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [mainTerm, hj.1, hj.2])
  convert h using 1
  simp [mainTerm]

lemma hasSum_mainTerm_div (A₃ A₄ : ℝ) :
    HasSum (fun j : ℕ => mainTerm A₃ A₄ j / ((j : ℝ) + 1)) (A₃ + A₄) := by
  have h : HasSum (fun j : ℕ => mainTerm A₃ A₄ j / ((j : ℝ) + 1))
      (∑ j ∈ ({2, 3} : Finset ℕ), mainTerm A₃ A₄ j / ((j : ℝ) + 1)) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [mainTerm, hj.1, hj.2])
  convert h using 1
  simp [mainTerm]
  ring

lemma hasSum_half : HasSum (fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left ((1 : ℝ) / 2)
  convert h using 1
  · funext j
    rw [pow_succ]
    ring
  · norm_num

/-- The abstract summation step: if `v_j` is within `E (1/2)^{j+1}` of the main term, then
`∑ v_j / (j + 1) ≥ A₃ + A₄ - E` and `∑ |v_j| ≤ 3 A₃ + 4 A₄ + E` (as a summable bound). -/
lemma sum_bounds {v : ℕ → ℝ} {A₃ A₄ E D : ℝ} (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hE : 0 ≤ E)
    (hv : ∀ j : ℕ, |v j - mainTerm A₃ A₄ j| ≤ E * (1 / 2) ^ (j + 1))
    (hD : HasSum (fun j : ℕ => v j / ((j : ℝ) + 1)) D) :
    A₃ + A₄ - E ≤ D ∧
      HasSum (fun j : ℕ => mainTerm A₃ A₄ j + E * (1 / 2) ^ (j + 1)) (3 * A₃ + 4 * A₄ + E) ∧
      ∀ j : ℕ, |v j| ≤ mainTerm A₃ A₄ j + E * (1 / 2) ^ (j + 1) := by
  have hgeo : HasSum (fun j : ℕ => E * ((1 : ℝ) / 2) ^ (j + 1)) E := by
    simpa using hasSum_half.mul_left E
  have hmain_nonneg : ∀ j, 0 ≤ mainTerm A₃ A₄ j := by
    intro j
    unfold mainTerm
    split_ifs <;> positivity
  refine ⟨?_, ?_, ?_⟩
  · have hlow := (hasSum_mainTerm_div A₃ A₄).sub hgeo
    refine hasSum_le (fun j => ?_) hlow hD
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have h1 := (abs_le.1 (hv j)).1
    have hE' : 0 ≤ E * ((1 : ℝ) / 2) ^ (j + 1) := by positivity
    have h2 : (mainTerm A₃ A₄ j - E * (1 / 2) ^ (j + 1)) / ((j : ℝ) + 1) ≤ v j / ((j : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) hj0.le
    have h3 : E * ((1 : ℝ) / 2) ^ (j + 1) / ((j : ℝ) + 1) ≤ E * ((1 : ℝ) / 2) ^ (j + 1) :=
      div_le_self hE' hj
    rw [sub_div] at h2
    linarith
  · exact (hasSum_mainTerm A₃ A₄).add hgeo
  · intro j
    have h1 := abs_le.1 (hv j)
    have h0 := hmain_nonneg j
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-! ### The termwise estimate from the tree expansion -/

/-- With `ρ ≤ 1`, `B ρ ≤ 1/2` and `d x ≤ ρ`: the term `ℓ_{j+1} x^{j+1}` is within
`32 C₀ B⁵ ρ (T x³ + U x⁴) (1/2)^{j+1}` of its main term. -/
lemma term_bound {C₀ B ρ : ℝ} (hC₀ : 0 < C₀) (hB : 1 ≤ B) (hρ0 : 0 < ρ) (hρB : B * ρ ≤ 1 / 2)
    (Γ : Inst) (h1 : Γ.ell 1 = 0) (h2 : Γ.ell 2 = 0) (h3 : Γ.ell 3 = 3 * (Γ.T : ℚ))
    (h4 : |((Γ.ell 4 : ℚ) : ℝ) - (Γ.U : ℝ) / 2| ≤ C₀ * Γ.d * Γ.T)
    (h5 : ∀ j : ℕ, 5 ≤ j → |((Γ.ell j : ℚ) : ℝ)|
      ≤ C₀ * B ^ j * ((Γ.T : ℝ) * (Γ.d : ℝ) ^ (j - 3) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (j - 4)))
    {x : ℝ} (hx : 0 < x) (hdx : Γ.d * x ≤ ρ) (j : ℕ) :
    |((Γ.ell (j + 1) : ℚ) : ℝ) * x ^ (j + 1) - mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) j|
      ≤ 32 * C₀ * B ^ 5 * ρ * (Γ.T * x ^ 3 + Γ.U * x ^ 4) * (1 / 2) ^ (j + 1) := by
  have hT : (0 : ℝ) ≤ (Γ.T : ℝ) := Nat.cast_nonneg _
  have hU : (0 : ℝ) ≤ (Γ.U : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ (Γ.d : ℝ) := Nat.cast_nonneg _
  have hTx : 0 ≤ (Γ.T : ℝ) * x ^ 3 := by positivity
  have hUx : 0 ≤ (Γ.U : ℝ) * x ^ 4 := by positivity
  have hB0 : 0 < B := by linarith
  have hB5 : 1 ≤ B ^ 5 := one_le_pow₀ hB
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hy0 : 0 ≤ (Γ.d : ℝ) * x := by positivity
  set a : ℝ := Γ.T * x ^ 3 + Γ.U * x ^ 4 with ha
  have ha0 : 0 ≤ a := by positivity
  have hrhs : ∀ m : ℕ, 0 ≤ 32 * C₀ * B ^ 5 * ρ * a * (1 / 2) ^ m := fun m => by positivity
  rcases j with _ | _ | _ | _ | m
  · -- `j + 1 = 1`
    have e : ((Γ.ell (0 + 1) : ℚ) : ℝ) * x ^ (0 + 1)
        - mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) 0 = 0 := by
      simp [h1, mainTerm]
    rw [e, abs_zero]
    exact hrhs _
  · -- `j + 1 = 2`
    have e : ((Γ.ell (0 + 1 + 1) : ℚ) : ℝ) * x ^ (0 + 1 + 1)
        - mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) (0 + 1) = 0 := by
      simp [h2, mainTerm]
    rw [e, abs_zero]
    exact hrhs _
  · -- `j + 1 = 3`
    have e : ((Γ.ell (0 + 1 + 1 + 1) : ℚ) : ℝ) * x ^ (0 + 1 + 1 + 1)
        - mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) (0 + 1 + 1) = 0 := by
      have e' : mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) (0 + 1 + 1) = 3 * (Γ.T * x ^ 3) := by
        simp [mainTerm]
      rw [e']
      simp only [zero_add, Nat.reduceAdd, h3]
      push_cast
      ring
    rw [e, abs_zero]
    exact hrhs _
  · -- `j + 1 = 4`
    have e' : mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) (0 + 1 + 1 + 1)
        = 4 * (Γ.U * x ^ 4 / 8) := by
      simp [mainTerm]
    rw [e']
    simp only [zero_add, Nat.reduceAdd]
    have he : ((Γ.ell 4 : ℚ) : ℝ) * x ^ 4 - 4 * ((Γ.U : ℝ) * x ^ 4 / 8)
        = (((Γ.ell 4 : ℚ) : ℝ) - (Γ.U : ℝ) / 2) * x ^ 4 := by ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
    have hx4 : (0 : ℝ) ≤ x ^ 4 := by positivity
    calc |((Γ.ell 4 : ℚ) : ℝ) - (Γ.U : ℝ) / 2| * x ^ 4
        ≤ C₀ * Γ.d * Γ.T * x ^ 4 := mul_le_mul_of_nonneg_right h4 hx4
      _ = C₀ * ((Γ.d : ℝ) * x) * ((Γ.T : ℝ) * x ^ 3) := by ring
      _ ≤ C₀ * ρ * a := by
        have h6 : (Γ.T : ℝ) * x ^ 3 ≤ a := by rw [ha]; linarith
        gcongr
      _ ≤ C₀ * B ^ 5 * ρ * a * 2 := by
        have h7 : 0 ≤ C₀ * ρ * a := by positivity
        nlinarith
      _ = 32 * C₀ * B ^ 5 * ρ * a * (1 / 2) ^ 4 := by ring
  · -- `j + 1 = m + 5`
    have hmain : mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) (m + 1 + 1 + 1 + 1) = 0 := by
      simp [mainTerm]
    have hidx : m + 1 + 1 + 1 + 1 + 1 = m + 5 := by ring
    rw [hmain, sub_zero, hidx, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ (m + 5))]
    have h := h5 (m + 5) (by omega)
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    rw [e3, e4] at h
    have hxm : (0 : ℝ) ≤ x ^ (m + 5) := by positivity
    have hp1 : ((Γ.d : ℝ) * x) ^ (m + 2) ≤ ρ ^ (m + 1) :=
      calc ((Γ.d : ℝ) * x) ^ (m + 2) ≤ ρ ^ (m + 2) := pow_le_pow_left₀ hy0 hdx _
        _ ≤ ρ ^ (m + 1) := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
    have hp2 : ((Γ.d : ℝ) * x) ^ (m + 1) ≤ ρ ^ (m + 1) := pow_le_pow_left₀ hy0 hdx _
    have hBρ : (B * ρ) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by positivity) hρB _
    calc |((Γ.ell (m + 5) : ℚ) : ℝ)| * x ^ (m + 5)
        ≤ C₀ * B ^ (m + 5) * ((Γ.T : ℝ) * (Γ.d : ℝ) ^ (m + 2) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (m + 1))
            * x ^ (m + 5) := mul_le_mul_of_nonneg_right h hxm
      _ = C₀ * B ^ (m + 5) * ((Γ.T : ℝ) * x ^ 3 * ((Γ.d : ℝ) * x) ^ (m + 2)
            + (Γ.U : ℝ) * x ^ 4 * ((Γ.d : ℝ) * x) ^ (m + 1)) := by ring
      _ ≤ C₀ * B ^ (m + 5) * ((Γ.T : ℝ) * x ^ 3 * ρ ^ (m + 1)
            + (Γ.U : ℝ) * x ^ 4 * ρ ^ (m + 1)) := by gcongr
      _ = C₀ * B ^ 5 * ρ * a * (B * ρ) ^ m := by rw [ha]; ring
      _ ≤ C₀ * B ^ 5 * ρ * a * (1 / 2) ^ m := by gcongr
      _ = 32 * C₀ * B ^ 5 * ρ * a * (1 / 2) ^ (m + 5) := by ring

/-! ### Equations (3.22)–(3.23) -/

lemma matchPoly_coeff_zero (Γ : Inst) : (matchPoly Γ.G Finset.univ).coeff 0 = 1 := by
  rw [matchPoly_coeff, matchCount_zero]
  simp

lemma blockPow_coeff_zero (d r : ℕ) : (blockPoly d ^ r).coeff 0 = 1 := by
  rw [← matchPoly_blockGraph, matchPoly_coeff, matchCount_zero]
  simp

lemma circleValue_map (F : ℚ[X]) (x t : ℝ) :
    circleValue (F.map (algebraMap ℚ ℝ)) x t
      = (F.map (algebraMap ℚ ℂ)).eval ((x : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
  rw [circleValue, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- (3.22)–(3.23) for one instance, from the conclusions of the tree expansion for that
instance, with `ρ = 1 / (2 B + 512 C₀ B⁵)`, `c = 1/16` and `C = 64`.  The number `w` is the value at
`x e^{it}` of the series `∑_{j ≥ 1} ℓ_j z^j / j`. -/
theorem c5_of_tree {C₀ B : ℝ} (hC₀ : 0 < C₀) (hB : 1 ≤ B) (Γ : Inst)
    (h1 : Γ.ell 1 = 0) (h2 : Γ.ell 2 = 0) (h3 : Γ.ell 3 = 3 * (Γ.T : ℚ))
    (h4 : |((Γ.ell 4 : ℚ) : ℝ) - (Γ.U : ℝ) / 2| ≤ C₀ * Γ.d * Γ.T)
    (h5 : ∀ j : ℕ, 5 ≤ j → |((Γ.ell j : ℚ) : ℝ)|
      ≤ C₀ * B ^ j * ((Γ.T : ℝ) * (Γ.d : ℝ) ^ (j - 3) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (j - 4)))
    (hlog : ∀ j : ℕ, 1 ≤ j →
      |((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ)| ≤ B ^ j * Γ.N * (Γ.d : ℝ) ^ j ∧
      |((logDerivCoeff (blockPoly Γ.d ^ Γ.r) j : ℚ) : ℝ)| ≤ B ^ j * Γ.N * (Γ.d : ℝ) ^ j)
    {x : ℝ} (hx : 0 < x) (hdx : Γ.d * x ≤ 1 / (2 * B + 512 * C₀ * B ^ 5)) :
    1 / 16 * (Γ.T * x ^ 3 + Γ.U * x ^ 4) ≤ Γ.deficit x ∧
    ∀ t : ℝ, ∃ w : ℂ,
      circleValue Γ.FH x t = circleValue Γ.FG x t * Complex.exp w ∧
      ‖w - ((Γ.deficit x : ℝ) : ℂ)‖ ≤ 64 * |t| * Γ.deficit x := by
  set ρ : ℝ := 1 / (2 * B + 512 * C₀ * B ^ 5) with hρ
  have hB0 : 0 < B := by linarith
  have hB5 : 0 < B ^ 5 := by positivity
  have hCB : 0 < C₀ * B ^ 5 := mul_pos hC₀ hB5
  have hden : 0 < 2 * B + 512 * C₀ * B ^ 5 := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hρB : B * ρ ≤ 1 / 2 := by
    rw [hρ, mul_one_div, div_le_iff₀ hden]
    linarith
  have hE : 32 * C₀ * B ^ 5 * ρ ≤ 1 / 16 := by
    rw [hρ, mul_one_div, div_le_iff₀ hden]
    linarith
  have hd : (0 : ℝ) ≤ (Γ.d : ℝ) := Nat.cast_nonneg _
  have hK : 0 ≤ B * (Γ.d : ℝ) := by positivity
  have hM : (0 : ℝ) ≤ (Γ.N : ℝ) := Nat.cast_nonneg _
  have hKx : B * (Γ.d : ℝ) * x ≤ 1 / 2 :=
    calc B * (Γ.d : ℝ) * x = B * ((Γ.d : ℝ) * x) := by ring
      _ ≤ B * ρ := by gcongr
      _ ≤ 1 / 2 := hρB
  have hKx' : B * (Γ.d : ℝ) * |x| ≤ 1 / 2 := by rw [abs_of_pos hx]; exact hKx
  have hcG : ∀ j : ℕ, 1 ≤ j → |((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ)|
      ≤ Γ.N * (B * (Γ.d : ℝ)) ^ j := by
    intro j hj
    have h := (hlog j hj).1
    have e : (Γ.N : ℝ) * (B * (Γ.d : ℝ)) ^ j = B ^ j * Γ.N * (Γ.d : ℝ) ^ j := by
      rw [mul_pow]; ring
    rw [e]
    exact h
  have hcH : ∀ j : ℕ, 1 ≤ j → |((logDerivCoeff (blockPoly Γ.d ^ Γ.r) j : ℚ) : ℝ)|
      ≤ Γ.N * (B * (Γ.d : ℝ)) ^ j := by
    intro j hj
    have h := (hlog j hj).2
    have e : (Γ.N : ℝ) * (B * (Γ.d : ℝ)) ^ j = B ^ j * Γ.N * (Γ.d : ℝ) ^ j := by
      rw [mul_pow]; ring
    rw [e]
    exact h
  -- the real series of the deficit
  have hGr := hasSum_log_real _ (matchPoly_coeff_zero Γ) hK hM hcG hKx'
  have hHr := hasSum_log_real _ (blockPow_coeff_zero Γ.d Γ.r) hK hM hcH hKx'
  have hD : HasSum (fun j : ℕ => ((Γ.ell (j + 1) : ℚ) : ℝ) * x ^ (j + 1) / ((j : ℝ) + 1))
      (Γ.deficit x) := by
    have h := hHr.sub hGr
    have hdef : Γ.deficit x = Real.log (Γ.FH.eval x) - Real.log (Γ.FG.eval x) := by
      rw [Inst.deficit, Real.log_div (Γ.FH_eval_pos hx.le).ne' (Γ.FG_eval_pos hx.le).ne']
    have hfun : (fun j : ℕ => ((Γ.ell (j + 1) : ℚ) : ℝ) * x ^ (j + 1) / ((j : ℝ) + 1))
        = fun j : ℕ =>
          ((logDerivCoeff (blockPoly Γ.d ^ Γ.r) (j + 1) : ℚ) : ℝ) / ((j : ℝ) + 1) * x ^ (j + 1)
          - ((logDerivCoeff (matchPoly Γ.G Finset.univ) (j + 1) : ℚ) : ℝ) / ((j : ℝ) + 1)
            * x ^ (j + 1) := by
      funext j
      simp only [Inst.ell]
      push_cast
      ring
    rw [hfun, hdef]
    exact h
  -- the estimates on the positive axis
  have hTx : 0 ≤ (Γ.T : ℝ) * x ^ 3 := by positivity
  have hUx : 0 ≤ (Γ.U : ℝ) * x ^ 4 := by positivity
  have hUx8 : 0 ≤ (Γ.U : ℝ) * x ^ 4 / 8 := by positivity
  set a : ℝ := Γ.T * x ^ 3 + Γ.U * x ^ 4 with ha
  have ha0 : 0 ≤ a := by positivity
  set E : ℝ := 32 * C₀ * B ^ 5 * ρ * a with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hEa : E ≤ 1 / 16 * a := mul_le_mul_of_nonneg_right hE ha0
  have hterm : ∀ j : ℕ,
      |((Γ.ell (j + 1) : ℚ) : ℝ) * x ^ (j + 1) - mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) j|
        ≤ E * (1 / 2) ^ (j + 1) :=
    fun j => term_bound hC₀ hB hρ0 hρB Γ h1 h2 h3 h4 h5 hx hdx j
  obtain ⟨hlow, hsumb, habs⟩ :=
    sum_bounds (v := fun j : ℕ => ((Γ.ell (j + 1) : ℚ) : ℝ) * x ^ (j + 1)) hTx hUx8 hE0 hterm hD
  have hDlow : 1 / 16 * a ≤ Γ.deficit x := by
    rw [ha] at hEa ⊢
    linarith
  refine ⟨hDlow, fun t => ?_⟩
  -- the point `z = x e^{it}`
  set z : ℂ := (x : ℂ) * Complex.exp (Complex.I * (t : ℂ)) with hz
  have hnz : ‖z‖ = x := by
    rw [hz, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hKz : B * (Γ.d : ℝ) * ‖z‖ ≤ 1 / 2 := by rw [hnz]; exact hKx
  obtain ⟨gG, hgG, heG⟩ := exists_log _ (matchPoly_coeff_zero Γ) hK hM hcG hKz
  obtain ⟨gH, hgH, heH⟩ := exists_log _ (blockPow_coeff_zero Γ.d Γ.r) hK hM hcH hKz
  refine ⟨gH - gG, ?_, ?_⟩
  · rw [Inst.FH, Inst.FG, circleValue_map, circleValue_map, ← hz, heH, heG, ← Complex.exp_add]
    congr 1
    ring
  · have hw : HasSum (fun j : ℕ => ((Γ.ell (j + 1) : ℚ) : ℂ) / ((j : ℂ) + 1) * z ^ (j + 1))
        (gH - gG) := by
      have h := hgH.sub hgG
      have hfun : (fun j : ℕ => ((Γ.ell (j + 1) : ℚ) : ℂ) / ((j : ℂ) + 1) * z ^ (j + 1))
          = fun j : ℕ =>
            ((logDerivCoeff (blockPoly Γ.d ^ Γ.r) (j + 1) : ℚ) : ℂ) / ((j : ℂ) + 1) * z ^ (j + 1)
            - ((logDerivCoeff (matchPoly Γ.G Finset.univ) (j + 1) : ℚ) : ℂ) / ((j : ℂ) + 1)
              * z ^ (j + 1) := by
        funext j
        simp only [Inst.ell]
        push_cast
        ring
      rw [hfun]
      exact h
    have hDc : HasSum
        (fun j : ℕ => ((((Γ.ell (j + 1) : ℚ) : ℝ) * x ^ (j + 1) / ((j : ℝ) + 1) : ℝ) : ℂ))
        ((Γ.deficit x : ℝ) : ℂ) := Complex.hasSum_ofReal.2 hD
    have hdiff := hw.sub hDc
    have hb := hsumb.mul_left |t|
    refine (hdiff.norm_le_of_bounded hb (fun j => ?_)).trans ?_
    · set v : ℝ := ((Γ.ell (j + 1) : ℚ) : ℝ) * x ^ (j + 1) with hv
      have hzp : z ^ (j + 1) = ((x ^ (j + 1) : ℝ) : ℂ)
          * Complex.exp (Complex.I * ((((j : ℝ) + 1) * t : ℝ) : ℂ)) := by
        rw [hz, mul_pow, ← Complex.exp_nat_mul]
        push_cast
        ring_nf
      have he : ((Γ.ell (j + 1) : ℚ) : ℂ) / ((j : ℂ) + 1) * z ^ (j + 1)
            - ((v / ((j : ℝ) + 1) : ℝ) : ℂ)
          = ((v / ((j : ℝ) + 1) : ℝ) : ℂ)
            * (Complex.exp (Complex.I * ((((j : ℝ) + 1) * t : ℝ) : ℂ)) - 1) := by
        rw [hzp, hv]
        push_cast
        ring
      have hexp := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ((j : ℝ) + 1) * t)
      have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |v / ((j : ℝ) + 1)| * ‖Complex.exp (Complex.I * ((((j : ℝ) + 1) * t : ℝ) : ℂ)) - 1‖
          ≤ |v / ((j : ℝ) + 1)| * ‖((j : ℝ) + 1) * t‖ := by gcongr
        _ = |t| * |v| := by
          rw [Real.norm_eq_abs, abs_div, abs_mul ((j : ℝ) + 1) t, abs_of_pos hj0]
          field_simp
        _ ≤ |t| * (mainTerm (Γ.T * x ^ 3) (Γ.U * x ^ 4 / 8) j + E * (1 / 2) ^ (j + 1)) := by
          gcongr
          exact habs j
    · have h : 3 * ((Γ.T : ℝ) * x ^ 3) + 4 * ((Γ.U : ℝ) * x ^ 4 / 8) + E ≤ 64 * Γ.deficit x := by
        rw [ha] at hEa hDlow
        linarith
      calc |t| * (3 * ((Γ.T : ℝ) * x ^ 3) + 4 * ((Γ.U : ℝ) * x ^ 4 / 8) + E)
          ≤ |t| * (64 * Γ.deficit x) := mul_le_mul_of_nonneg_left h (abs_nonneg t)
        _ = 64 * |t| * Γ.deficit x := by ring

end Gap

/-- **Lemma 3.6(ii), equations (3.22)–(3.23)**: the small-activity gap, from the
rooted-tree expansion.  With the constants `C₀, B` of the expansion, (3.22)–(3.23) hold with
`ρ = 1 / (2 B + 512 C₀ B⁵)`, `c = 1/16` and `C = 64`. -/
theorem smallActivityGap_of (htree : TreeExpansion) : SmallActivityGap := by
  obtain ⟨C₀, B, hC₀, hB, h⟩ := htree
  have hB0 : 0 < B := by linarith
  refine ⟨1 / (2 * B + 512 * C₀ * B ^ 5), 1 / 16, 64, by positivity, by norm_num, by norm_num, ?_⟩
  intro Γ x hx hdx
  obtain ⟨h1, h2, h3, h4, h5, hlog⟩ := h Γ
  obtain ⟨hlow, hcirc⟩ := Gap.c5_of_tree hC₀ hB Γ h1 h2 h3 h4 h5 hlog hx hdx
  exact ⟨hlow, fun t _ => hcirc t⟩

end UpperMatching
