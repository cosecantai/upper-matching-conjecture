import UpperMatching.Fixed.Residual.Model

/-!
# Lemma 6.6, (D.10): the uniform bound for the residual counts

`residualBound : ResidualBound` (`proof.md` 765–769, proof 781–783; article (27)): for the
complete model `K₀` on `2r` classes of sizes `d ± C` paired by an involution (clique cells
allowed) and a set `T` of `2h` vertices,
`m_{k-h}(K₀ - T) ≤ C₂^{h+1} d^{-h} (d!)^r d^L`, `k = dr - L`, uniformly in `h ≤ k`.

## Route (different from the source)

The source chooses the `2L` uncovered vertices and bounds the number of perfect matchings of the
rest by `∏ √(w!)` over the surviving class sizes `w`.  Here the count is bounded by the value at
`x = d` of the matching polynomial: `m_n(K₀ - T) d^n ≤ P(d)` (`matchCountIn_mul_pow_le`), and
`P` is the product of the matching polynomials of the pieces (`K_{a,b}` for two exchanged classes,
`K_a` for a fixed class), each of which is bounded at `x = d` in `Residual/Pieces.lean` with the
same factorial estimate `w!/d! ≤ (e/d)^{d-w}` as the source.  No sum over the distributions of the
vacancies is needed.  The constant is `C₂ = e · K^{2r}`, `K = K₁(C)² + K₂(C)`, and `d₀ = max
(C, 1, L)`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

open Residual in
/-- **Lemma 6.6, (D.10)**. -/
theorem residualBound : ResidualBound := by
  intro r L hr hL C
  refine ⟨KK C ^ (2 * r) * Real.exp 1, max (max C 1) L, ?_⟩
  intro V _ ι _ d hd hV hι τ cls hτ hcell h T hT hh
  simp only [max_le_iff] at hd
  obtain ⟨⟨hC, hd1⟩, hLd⟩ := hd
  have hLdr : L ≤ d * r := hLd.trans (Nat.le_mul_of_pos_right d hr)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hb := count_bound C d r L h hC hd1 hV hι hτ hcell T hT hLdr hh
  set c : ℝ := (matchCountIn (modelGraph cls τ) (Finset.univ \ T) (d * r - L - h) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hΘ : 1 ≤ ∏ X, theta cls τ T X :=
    Finset.one_le_prod₀ fun X _ => one_le_theta cls τ T X
  have hKK : 1 ≤ KK C ^ (2 * r) := one_le_pow₀ (one_le_KK C)
  have he1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  set C₂ : ℝ := KK C ^ (2 * r) * Real.exp 1 with hC₂
  have hC₂1 : 1 ≤ C₂ := by nlinarith
  have hC₂K : KK C ^ (2 * r) ≤ C₂ := by nlinarith
  have hC₂e : Real.exp 1 ≤ C₂ := by nlinarith
  -- fourth powers
  have h1 : (c * (d : ℝ) ^ h) ^ 4 ≤ (C₂ ^ (h + 1) * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L)) ^ 4 := by
    have h2 : (c * (d : ℝ) ^ h) ^ 4 ≤ (c * (d : ℝ) ^ h) ^ 4 * ∏ X, theta cls τ T X :=
      le_mul_of_one_le_right (by positivity) hΘ
    have h3 : KK C ^ (2 * r) * Real.exp (4 * (h : ℝ)) ≤ (C₂ ^ (h + 1)) ^ 4 := by
      have h4 : Real.exp (4 * (h : ℝ)) = (Real.exp 1 ^ h) ^ 4 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h5 : (Real.exp 1 ^ h) ^ 4 ≤ (C₂ ^ h) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hC₂e h) 4
      have h6 : KK C ^ (2 * r) ≤ C₂ ^ 4 :=
        hC₂K.trans (le_self_pow₀ hC₂1 (by norm_num))
      calc KK C ^ (2 * r) * Real.exp (4 * (h : ℝ))
          ≤ C₂ ^ 4 * (C₂ ^ h) ^ 4 := by
            rw [h4]
            exact mul_le_mul h6 h5 (by positivity) (by positivity)
        _ = (C₂ ^ (h + 1)) ^ 4 := by ring
    calc (c * (d : ℝ) ^ h) ^ 4 ≤ (c * (d : ℝ) ^ h) ^ 4 * ∏ X, theta cls τ T X := h2
      _ ≤ KK C ^ (2 * r) * Real.exp (4 * (h : ℝ))
            * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) ^ 4 := hb
      _ ≤ (C₂ ^ (h + 1)) ^ 4 * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) ^ 4 := by gcongr
      _ = _ := by ring
  have h2 : c * (d : ℝ) ^ h ≤ C₂ ^ (h + 1) * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  unfold normZ
  calc c = (c * (d : ℝ) ^ h) * ((d : ℝ)⁻¹) ^ h := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, mul_one]
    _ ≤ (C₂ ^ (h + 1) * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L)) * ((d : ℝ)⁻¹) ^ h := by gcongr
    _ = _ := by ring

end Fixed

end UpperMatching
