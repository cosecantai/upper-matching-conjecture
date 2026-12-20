import UpperMatching.Interior.LargeDef.Saddle

/-!
# Lemma 4.3: deficits above an inverse power (`proof.md`, C.2, lines 307–325)

`largeDeficit_of : CentralMass → LargeDeficit`: on any sequence of saddles with
`m = min(k, N - k) → ∞` and `D(x) ≥ m^{-A}` for a fixed `A`, the inequality (C.1) holds with
every factor `ε > 0` for all large indices.

The proof is in the files of `Interior/LargeDef`:

* `Transfer.lean`: the polynomial transfer (step 4 of the source proof), pure complex analysis;
* `Continuation.lean`: the analytic continuation of `s ↦ D(x e^s)` and its bounds in the
  orientation in which both expected counts are `O(m)` (steps 2 and 3);
* `Arc.lean`: the integral over the circle from the estimate on the central arc, and the
  passage to (C.1) (steps 1 and 5);
* `Saddle.lean`: equation (C.4) and (C.1) at one saddle under explicit inequalities.

This file chooses the degree `ℓ = ⌈2 (A + 2) log m⌉` and checks the inequalities for large `m`.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace LargeDef

/-- The inequalities of `C1_of_scale` hold for the degree `ℓ = ⌈2 (A + 2) log y⌉` when `y` is
large. -/
lemma eventually_scale (A : ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop,
      (1950 : ℝ) ≤ (⌈2 * ((A : ℝ) + 2) * Real.log y⌉₊ : ℝ) ∧
      Real.log y ≤ (⌈2 * ((A : ℝ) + 2) * Real.log y⌉₊ : ℝ) / 4 ∧
      (⌈2 * ((A : ℝ) + 2) * Real.log y⌉₊ : ℝ) ^ 18 ≤ y ∧
      y ^ (A + 2) ≤ 2 ^ ⌈2 * ((A : ℝ) + 2) * Real.log y⌉₊ ∧
      936 ≤ ε * c * (⌈2 * ((A : ℝ) + 2) * Real.log y⌉₊ : ℝ) ^ 2 ∧
      ((A : ℝ) + 1) * ((⌈2 * ((A : ℝ) + 2) * Real.log y⌉₊ : ℝ) / 4) + Real.log (4 / (ε * c))
        ≤ (⌈2 * ((A : ℝ) + 2) * Real.log y⌉₊ : ℝ) ^ 2 / 150 := by
  set T : ℝ := max (max 1950 (936 / (ε * c)))
    (max (75 * ((A : ℝ) + 1)) (300 * Real.log (4 / (ε * c)))) with hT
  set B : ℝ := 3 * ((A : ℝ) + 2) with hB
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hB0 : 0 < B := by positivity
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 18 one_ne_zero
  have hev1 : ∀ᶠ y : ℝ in atTop, Real.log y ^ 18 / (1 * y + 0) < 1 / B ^ 18 :=
    hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev1, Real.tendsto_log_atTop.eventually_ge_atTop (max T 1),
    eventually_gt_atTop (0 : ℝ)] with y hy1 hy2 hy0
  set Λ := Real.log y with hΛ
  set ℓ := ⌈2 * ((A : ℝ) + 2) * Λ⌉₊ with hℓ
  have hΛ1 : 1 ≤ Λ := (le_max_right _ _).trans hy2
  have hΛT : T ≤ Λ := (le_max_left _ _).trans hy2
  have hle : 2 * ((A : ℝ) + 2) * Λ ≤ ℓ := Nat.le_ceil _
  have hlt : (ℓ : ℝ) < 2 * ((A : ℝ) + 2) * Λ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4Λ : 4 * Λ ≤ ℓ := by nlinarith
  have hℓT : T ≤ ℓ := by linarith
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hℓsq : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  have hT1 : 1950 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT2 : 936 / (ε * c) ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT3 : 75 * ((A : ℝ) + 1) ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT4 : 300 * Real.log (4 / (ε * c)) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hεc : 0 < ε * c := mul_pos hε hc
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (ℓ : ℝ) ≤ B * Λ := by rw [hB]; nlinarith
    have h2 : (ℓ : ℝ) ^ 18 ≤ (B * Λ) ^ 18 := pow_le_pow_left₀ (by linarith) h1 18
    have h3 : Λ ^ 18 * B ^ 18 < y := by
      rw [one_mul, add_zero, div_lt_div_iff₀ hy0 (by positivity)] at hy1
      linarith
    rw [mul_pow] at h2
    linarith
  · have e1 : y ^ (A + 2) = Real.exp (((A + 2 : ℕ) : ℝ) * Λ) := by
      rw [Real.exp_nat_mul, hΛ, Real.exp_log hy0]
    have e2 : (2 : ℝ) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e1, e2]
    apply Real.exp_le_exp.mpr
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (ℓ : ℝ) * (1 / 2) ≤ (ℓ : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    push_cast
    linarith
  · have h1 : 936 / (ε * c) ≤ (ℓ : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ hεc] at h1
    linarith
  · have h1 : ((A : ℝ) + 1) * ((ℓ : ℝ) / 4) ≤ (ℓ : ℝ) ^ 2 / 300 := by nlinarith
    have h2 : Real.log (4 / (ε * c)) ≤ (ℓ : ℝ) ^ 2 / 300 := by linarith
    linarith

end LargeDef

/-- Lemma 4.3 (`proof.md`, lines 307–325), from the central mass of Lemma 4.2. -/
theorem largeDeficit_of (hcm : CentralMass) : LargeDeficit := by
  intro S k x hsad hm hA ε hε
  obtain ⟨A, hA⟩ := hA
  obtain ⟨c, hc, K, hK⟩ := hcm
  have hev := hm.eventually (LargeDef.eventually_scale A hε hc)
  filter_upwards [hev, hA, hm.eventually_ge_atTop ((K : ℝ) + 1)] with n hn hAn hKn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  have hkK : K + 1 ≤ min (k n) ((S n).N - k n) := by
    unfold Inst.mIn at hKn
    exact_mod_cast hKn
  have hk1 : K + 1 ≤ k n := hkK.trans (min_le_left _ _)
  have hk2 : K + 1 ≤ (S n).N - k n := hkK.trans (min_le_right _ _)
  have hp := hK (S n) (k n) (x n) (hsad n) (by omega) (by omega)
  exact LargeDef.C1_of_scale (S n) (hsad n) hε hc A _ hp hAn h1 h2 h3 h4 h5 h6

end UpperMatching
