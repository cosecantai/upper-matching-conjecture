import UpperMatching.Fixed.Column.Moments

/-!
# Lemma 6.3, the probabilistic core: `RevealColumnBound`

`revealColumnBound_of`: from the pointwise inequalities `RevealDivergenceBounds` of (D.1), for a
graph `H` with at most `κ d` vertices, all degrees in `[d - C, d]`, and for every retention
probability `p ∈ [p₀, 1/2]`,
`J(p) ≥ (1/128) (1 - p) ∑_l λ_l² (1 - λ_l²)² - C'/d` (`proof.md` lines 667–688, (D.4)–(D.5)).
The constant `c = 1/128` is absolute, `C' = (errConst C p₀ · κ + κ)/2` and `d₀ = 1`.

## The route (files `UpperMatching/Fixed/Column/*.lean`)

* `Bern.lean`: moments of independent centred indicators under `bernE`.
* `Pointwise.lean`: for a supported `σ`, every `R` and every `k`,
  `(1 - T_{σ k})²/(1 + T_{σ k}) ≥ L'_k²/(16 (pd)²) - Err_k` with `Err_k ≥ 0`.
* `Moments.lean`: `𝔼 [η_k L'_k²] = p · p(1-p) ∑_{h ≠ k} c_{kh}²`, `𝔼 Err_k ≤ A/d²`; `column_bound`.
* `Matrix.lean`: `∑_{k,h} c_{kh}² = ‖B - BᵗB/d‖_F² ≥ (d²/4) coarseDefect`.

## Differences from the source

* No good event: the remainder of `1/s_i` is bounded for all `s_i ≥ 1` by
  `2 (s_i - m)²/m³ + 4 (s_i - m)⁴/m⁴`, and `(1 - T)²/(1 + T) ≥ (T-1)²/4 - (T-1)⁴/16` replaces
  `T ≤ 3`.  Moments of order up to `12` of `s_i - pd` are used (the source: order `14`, Markov
  and a union bound).
* The moment bounds come from the exponential moment, not from the expansion with the singleton
  rule (which is used only for the second moment of the quadratic form).
* No conditioning on `η_k = 1`: error terms are bounded by their unconditional moments
  (`η_k ≤ 1`), and the main term is `𝔼 [η_k L'_k²]` with `L'_k` not involving `ξ_k`.
* The matrix inequality is proved without eigenvalues and directly in the trace form.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

open Column

/-- **The probabilistic core of Lemma 6.3** ((D.5) with the linear algebra of line 688), from
the pointwise divergence bounds of Lemma 6.2. -/
theorem revealColumnBound_of (hdiv : RevealDivergenceBounds) : RevealColumnBound := by
  intro C κ
  refine ⟨1 / 128, by norm_num, ?_⟩
  intro p₀ hp₀
  refine ⟨(errConst C p₀ * κ + κ) / 2, 1, ?_⟩
  intro W _ _ H _ d hd hcard hdeg hne p hp hp2
  have hd0 : 0 < d := hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hp
  have hp1 : p ≤ 1 := by linarith
  have hA : 0 ≤ errConst C p₀ := errConst_nonneg C hp₀
  have hn : (Fintype.card W : ℝ) / (d : ℝ) ^ 2 ≤ (κ : ℝ) / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd']
    have : (Fintype.card W : ℝ) ≤ (κ : ℝ) * (d : ℝ) := by exact_mod_cast hcard
    nlinarith
  have hn0 : (0 : ℝ) ≤ (Fintype.card W : ℝ) / (d : ℝ) ^ 2 := by positivity
  -- the bound for one supported permutation
  have key : ∀ σ ∈ suppPerms H,
      (1 - p) / 64 * coarseDefect H d - (errConst C p₀ * κ + κ) / (d : ℝ)
        ≤ bernE p (fun R => ∑ j ∈ R.image σ,
            (1 - revealT H σ R j) ^ 2 / (1 + revealT H σ R j)) := by
    intro σ hσ
    have hσ' := mem_suppPerms.mp hσ
    have hdegU : ∀ v, H.degree v ≤ d := fun v => (hdeg v).2
    have h1 := column_bound (C := C) hp₀ hp hp1 hd0 hσ' hdeg
    have h2 := coarseDefect_le H σ hd0 hdegU
    refine le_trans ?_ h1
    have hc : 0 ≤ (1 - p) / (16 * (d : ℝ) ^ 2) := by
      apply div_nonneg (by linarith) (by positivity)
    have h3 : ∀ k, ∑ h, cK H σ d k h ^ 2 - 1
        ≤ ∑ h ∈ (Finset.univ : Finset W).erase k, cK H σ d k h ^ 2 := by
      intro k
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
      have := sq_le_of_abs_le (abs_cK_le H σ hd0 hdegU k k)
      linarith
    have h4 : ∑ k, ((1 - p) / (16 * (d : ℝ) ^ 2) * (∑ h, cK H σ d k h ^ 2 - 1)
          - errConst C p₀ / (d : ℝ) ^ 2)
        ≤ ∑ k, ((1 - p) / (16 * (d : ℝ) ^ 2)
            * ∑ h ∈ (Finset.univ : Finset W).erase k, cK H σ d k h ^ 2
          - errConst C p₀ / (d : ℝ) ^ 2) :=
      Finset.sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_left (h3 k) hc]
    refine le_trans ?_ h4
    have h5 : ∑ k, ((1 - p) / (16 * (d : ℝ) ^ 2) * (∑ h, cK H σ d k h ^ 2 - 1)
          - errConst C p₀ / (d : ℝ) ^ 2)
        = (1 - p) / 16 * ((∑ k, ∑ h, cK H σ d k h ^ 2) / (d : ℝ) ^ 2)
          - (1 - p) / 16 * ((Fintype.card W : ℝ) / (d : ℝ) ^ 2)
          - errConst C p₀ * ((Fintype.card W : ℝ) / (d : ℝ) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [h5]
    have h2' : coarseDefect H d / 4 ≤ (∑ k, ∑ h, cK H σ d k h ^ 2) / (d : ℝ) ^ 2 := by
      have : coarseDefect H d ≤ 4 * ((∑ k, ∑ h, cK H σ d k h ^ 2) / (d : ℝ) ^ 2) := h2
      linarith
    have a1 := mul_le_mul_of_nonneg_left h2' (by linarith : (0 : ℝ) ≤ (1 - p) / 16)
    have a2 : (1 - p) / 16 * ((Fintype.card W : ℝ) / (d : ℝ) ^ 2) ≤ 1 * ((κ : ℝ) / (d : ℝ)) :=
      mul_le_mul (by linarith) hn hn0 zero_le_one
    have a3 := mul_le_mul_of_nonneg_left hn hA
    have e : (errConst C p₀ * κ + κ) / (d : ℝ)
        = errConst C p₀ * ((κ : ℝ) / (d : ℝ)) + (κ : ℝ) / (d : ℝ) := by ring
    rw [e]
    linarith
  -- averaging over `σ` and `R`
  have hΩ : (0 : ℝ) < ((suppPerms H).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  unfold revealJ revealE
  have step1 : bernE p (fun R => (((suppPerms H).card : ℝ))⁻¹ * ∑ σ ∈ suppPerms H,
        (1 / 2 : ℝ) * ∑ j ∈ R.image σ, (1 - revealT H σ R j) ^ 2 / (1 + revealT H σ R j))
      ≤ bernE p (fun R => (((suppPerms H).card : ℝ))⁻¹
          * ∑ σ ∈ suppPerms H, revealK H (suppPerms H) σ R) := by
    refine bernE_mono hp0.le hp1 fun R => ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ hσ => ?_) (inv_nonneg.mpr hΩ.le)
    have h := hdiv W H (suppPerms H) (Finset.Subset.refl _) σ hσ R
    exact h.1.trans h.2
  refine le_trans ?_ step1
  rw [bernE_const_mul, bernE_sum]
  have step2 : ∀ σ ∈ suppPerms H,
      (1 / 2 : ℝ) * ((1 - p) / 64 * coarseDefect H d - (errConst C p₀ * κ + κ) / (d : ℝ))
        ≤ bernE p (fun R => (1 / 2 : ℝ) * ∑ j ∈ R.image σ,
            (1 - revealT H σ R j) ^ 2 / (1 + revealT H σ R j)) := by
    intro σ hσ
    rw [bernE_const_mul]
    linarith [key σ hσ]
  calc 1 / 128 * (1 - p) * coarseDefect H d - (errConst C p₀ * κ + κ) / 2 / (d : ℝ)
      = (((suppPerms H).card : ℝ))⁻¹ * ∑ _σ ∈ suppPerms H,
          (1 / 2 : ℝ) * ((1 - p) / 64 * coarseDefect H d
            - (errConst C p₀ * κ + κ) / (d : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hΩ.ne', one_mul]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum step2) (inv_nonneg.mpr hΩ.le)

end Fixed

end UpperMatching
