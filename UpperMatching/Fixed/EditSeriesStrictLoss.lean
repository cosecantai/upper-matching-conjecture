import UpperMatching.Fixed.Loss.Bound

/-!
# Lemma 6.7, the analytic half: strict loss of the edit series at positive edit density

`proof.md`, lines 802–827 (Lemma 6.7 and its proof, (D.13)–(D.14)); article lines 862–899.

Main result: `editSeriesStrictLoss : EditSeriesStrictLoss`.

## The argument

Let `K` be the complete model of the paired labelling, `ℰ = E_+ ∪ E_-` the changed edges,
`w_e(z) = ε_e z^{q(e)} / d` and `W(z) = ∑_{S matching in ℰ} ∏_{e ∈ S} w_e(z)`.

1. (`Loss/Fourier.lean`, `Loss/Edits.lean`.)  `editSeries = ⟨T(z) z^{-b} W(z)⟩`, the average
   being over the finite grid `z_j = exp (2π i k_j / M)`, `k ∈ {0, …, M-1}^r`, for any
   `M > 2 |V| + 2 L` (`Loss.editSeries_eq_avg`).  As `T ≥ 0` and `|z^{-b}| = 1`,
   `editSeries ≤ ⟨T |W|⟩` (`Loss.editSeries_le_avg`), and `c₀ = ⟨T⟩`
   (`Loss.tcoef_zero_eq_avg`).
2. (`Loss/MatchPoly.lean`.)  A general bound for the matching polynomial of a weighted set of
   pairs (`Loss.norm_mpoly_le_exp`): if the factor `|1 + ∑_{e ∋ v} w_e|` at every vertex is at
   most `exp (∑_{e ∋ v} g_e)`, then `|W| ≤ exp (∑_e g_e) + error`, the error being small when
   few pairs of changed edges collide at vertices of low degree.
3. (`Loss/Bound.lean`.)  The factor at `v` is `(1 - m_v) + (sum of a_v d terms of modulus 1/d)`
   with `1 - m_v ≥ 1/(8r)` by the partner degree hypothesis, so it is at most
   `exp (a_v - m_v)` on the whole torus and at most `exp (a_v - m_v - τ a_v / (32 r))` where
   `Re z^q ≤ 1 - τ` for the charges `q` of added edges.  With (D.12),
   `|W(z)| ≤ exp (r C²/d) + error` everywhere, and
   `|W(z)| ≤ exp (r C²/d - τ η / (32 r)) + error` on the box (`Loss.norm_W_le`).
4. (This file.)  The box contains the fraction `(24 r)^{-r}` of the grid, and `T ≥ 1/(2L)!` on
   it, so `editSeries ≤ (1 + o(1)) c₀ - (1 - e^{-τη/(32r)}) / ((2L)! (24r)^r)`.

The constants: `δ = (1 - exp (-τ η / (32 r))) / (2 (2L)! (24 r)^r)`, `τ = 1 - cos (π/(6r))`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Loss

/-- The arithmetic of the conclusion: from `es ≤ U c₀ - (U - Ub) t₀ / Q`, `U ≤ 1 + δ / c₀` and
`U - Ub ≥ lam`, with `δ = t₀ lam / (2 Q)`. -/
lemma final_arith {es c0 U Ub lam t0 Q : ℝ} (hc0 : 0 < c0) (ht0 : 0 < t0) (hQ : 0 < Q)
    (h1 : es ≤ U * c0 - (U - Ub) * (t0 / Q)) (h2 : U ≤ 1 + t0 * lam / (2 * Q) / c0)
    (h3 : lam ≤ U - Ub) : es ≤ c0 - t0 * lam / (2 * Q) := by
  have h4 : U * c0 ≤ c0 + t0 * lam / (2 * Q) := by
    have := mul_le_mul_of_nonneg_right h2 hc0.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hc0.ne'] at this
    exact this
  have h5 : lam * (t0 / Q) ≤ (U - Ub) * (t0 / Q) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h6 : lam * (t0 / Q) = 2 * (t0 * lam / (2 * Q)) := by
    field_simp
  linarith

end Loss

open Loss in
/-- **Lemma 6.7, the analytic half** (`proof.md` 812–827, (D.14)): for a paired cell structure
in which every vertex has at least `d/(4r)` neighbours in its partner class and with at least
`η d` added edges, the edit series is at most `c₀ - δ`, `δ = δ(r, L, η) > 0`, for
`d ≥ d₀(r, L, C, η)`. -/
theorem editSeriesStrictLoss : EditSeriesStrictLoss := by
  intro r L hr hL C η hη
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * (C : ℝ) + r * (C : ℝ) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = tau r / (32 * r) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (tau_pos hr) (by positivity)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 - Real.exp (-(c * η)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    have : Real.exp (-(c * η)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    rw [hlam]
    linarith
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 = 1 / ((2 * L).factorial : ℝ) := ⟨_, rfl⟩
  have ht0' : 0 < t0 := by rw [ht0]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (24 * (r : ℝ)) ^ r := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hc0' : 0 < tcoef r L 0 := tcoef_zero_pos hr L
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = t0 * lam / (2 * Q) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ / tcoef r L 0 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Nat.ceil (12 * Real.exp (2 * A) * A / ε) + 1 := ⟨_, rfl⟩
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq1 : Real.exp (2 * A) * (4 * A / q) ≤ ε / 3 := by
    have h1 : 12 * Real.exp (2 * A) * A / ε ≤ q := by
      refine (Nat.le_ceil _).trans ?_
      rw [hq]
      push_cast
      linarith
    rw [div_le_iff₀ hε0] at h1
    rw [mul_div_assoc', div_le_iff₀ hq']
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 6 * r * (C : ℝ) ^ 2 / ε
      + 12 * Real.exp (2 * A) * A ^ 2 * q / ε + r * (C : ℝ) ^ 2 := ⟨_, rfl⟩
  refine ⟨δ, Nat.ceil R + 8 * r * C + 1, hδ0, ?_⟩
  intro V _ G _ d hd hreg hV cls hstr hpd hadd
  have hd1 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdC : 8 * r * C ≤ d := by omega
  have hdR : R ≤ d := by
    refine (Nat.le_ceil R).trans ?_
    exact_mod_cast (by omega : Nat.ceil R ≤ d)
  -- consequences of `d ≥ R`
  have hR1 : 6 * r * (C : ℝ) ^ 2 / ε ≤ d := by
    have h1 : 0 ≤ 12 * Real.exp (2 * A) * A ^ 2 * q / ε := by positivity
    have h2 : 0 ≤ r * (C : ℝ) ^ 2 := by positivity
    linarith
  have hR2 : 12 * Real.exp (2 * A) * A ^ 2 * q / ε ≤ d := by
    have h1 : 0 ≤ 6 * r * (C : ℝ) ^ 2 / ε := by positivity
    have h2 : 0 ≤ r * (C : ℝ) ^ 2 := by positivity
    linarith
  have hR3 : r * (C : ℝ) ^ 2 ≤ d := by
    have h1 : 0 ≤ 6 * r * (C : ℝ) ^ 2 / ε := by positivity
    have h2 : 0 ≤ 12 * Real.exp (2 * A) * A ^ 2 * q / ε := by positivity
    linarith
  have hx0 : 0 ≤ (r : ℝ) * (C : ℝ) ^ 2 / d := by positivity
  have hx1 : (r : ℝ) * (C : ℝ) ^ 2 / d ≤ 1 := by
    rw [div_le_one hd']
    exact hR3
  have hx2 : 2 * ((r : ℝ) * (C : ℝ) ^ 2 / d) ≤ ε / 3 := by
    rw [div_le_iff₀ hε0] at hR1
    rw [mul_div_assoc', div_le_iff₀ hd']
    linarith
  have hx3 : Real.exp (2 * A) * (4 * A ^ 2 * q / d) ≤ ε / 3 := by
    rw [div_le_iff₀ hε0] at hR2
    rw [mul_div_assoc', div_le_iff₀ hd']
    linarith
  have hexp : Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d) ≤ 1 + ε / 3 := by
    have h1 := Real.abs_exp_sub_one_le (x := (r : ℝ) * (C : ℝ) ^ 2 / d)
      (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_of_nonneg hx0] at h1
    have h2 := (le_abs_self _).trans h1
    linarith
  -- the grid
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * Fintype.card V + 2 * L + 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by omega
  have hmM : m ≤ 24 * r * m := Nat.le_mul_of_pos_left m (by omega)
  have hM : 2 * Fintype.card V + 2 * L < 24 * r * m := by omega
  have h1 := editSeries_le_avg G cls d L hM
  have hc0avg := tcoef_zero_eq_avg (r := r) (L := L) (M := 24 * r * m) (by omega)
  -- the two bounds on `|W|`
  have hU : ∀ k ∈ grid r (24 * r * m), ‖mpoly (wgt cls d (ang (24 * r * m) k)) (chg G cls)‖
      ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d) := by
    intro k _
    have h := norm_W_le hr hd1 hreg hV hstr hpd hdC hadd (θ := ang (24 * r * m) k) (ς := 0)
      le_rfl (fun x y _ => by
        rw [sub_zero]
        exact (Complex.re_le_norm _).trans (norm_chi _ _).le) hq0
    rw [zero_div, zero_mul, sub_zero, ← hA] at h
    exact h
  have hUb : ∀ k ∈ box r m, ‖mpoly (wgt cls d (ang (24 * r * m) k)) (chg G cls)‖
      ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - c * η)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d) := by
    intro k hk
    have hbox := inBox_ang hr hm0 hk
    have h := norm_W_le hr hd1 hreg hV hstr hpd hdC hadd (θ := ang (24 * r * m) k)
      (ς := tau r) (tau_pos hr).le (fun x y hxy => chi_re_le_of_inBox hr hbox x y hxy) hq0
    rw [← hA, ← hc] at h
    exact h
  have hT0 : ∀ k ∈ box r m, t0 ≤ Tfun L (ang (24 * r * m) k) := by
    intro k hk
    rw [ht0]
    exact Tfun_ge_of_inBox hr L (inBox_ang hr hm0 hk)
  have hle : Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - c * η)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d)
      ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d) := by
    have : Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - c * η) ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hsum := sum_mul_le_of_box (grid r (24 * r * m)) (box r m) (box_subset_grid r m)
    (fun k => Tfun L (ang (24 * r * m) k))
    (fun k => ‖mpoly (wgt cls d (ang (24 * r * m) k)) (chg G cls)‖) _ _ t0
    (fun k _ => Tfun_nonneg _ _) hT0 hU hUb hle
  -- the fraction of the grid in the box
  have hratio : (((24 * r * m : ℕ) : ℝ) ^ r)⁻¹ * ((box r m).card : ℝ) = 1 / Q := by
    have hm' : (m : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm0.ne')
    rw [card_box, hQ]
    push_cast
    rw [mul_pow]
    field_simp
  -- assembling
  have h2 : editSeries G cls d L
      ≤ (Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d)
          + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d)) * tcoef r L 0
        - ((Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d)
              + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d))
            - (Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - c * η)
              + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d))) * (t0 / Q) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_))
    rw [mul_sub, hc0avg]
    have e : ∀ x y z w : ℝ, x * (y * (z * w)) = y * (z * (x * w)) := fun x y z w => by ring
    rw [e, hratio]
    ring
  have h3 : lam ≤ (Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d))
      - (Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - c * η)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d)) := by
    have e1 : Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - c * η)
        = Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d) * Real.exp (-(c * η)) := by
      rw [← Real.exp_add]
      congr 1
    have e2 : 1 ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d) := Real.one_le_exp hx0
    have e3 : 0 ≤ 1 - Real.exp (-(c * η)) := by rw [← hlam]; exact hlam0.le
    have e4 : lam ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d) * lam :=
      le_mul_of_one_le_left hlam0.le e2
    rw [hlam] at e4
    rw [e1, hlam]
    linarith
  have h4 : Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d)
      ≤ 1 + t0 * lam / (2 * Q) / tcoef r L 0 := by
    rw [← hδ, ← hε, mul_add]
    linarith
  have h5 := final_arith hc0' ht0' hQ0 h2 h4 h3
  rw [hδ]
  exact h5

end Fixed

end UpperMatching
