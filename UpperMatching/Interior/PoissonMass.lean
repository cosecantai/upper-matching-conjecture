import UpperMatching.Interior.Statements
import UpperMatching.Interior.Poisson.Basic

/-!
# Theorem 5.2, the reference probability (`proof.md`, E.2, line 575)

`poissonMass : PoissonMass`: on a sequence of saddles with a constant number `s₀ ≥ 1` of
vacancies and `r → ∞`, `p_H(x, k) → e^{-s₀} s₀^{s₀} / s₀!`.

The benchmark polynomial `F_H = b^r` is written as a product of `r d` linear factors indexed by
`Fin r × Fin d` (`r` copies of the factorization of the block polynomial).  At a saddle with
`N - k = s₀` the vacancy probabilities `q = 1 / (1 + λ x)` of these factors sum to `s₀`, and each
is at most the mean number `s₀ / r` of vacancies of one block, so that `∑ q² ≤ s₀² / r`
(`exists_factor_FH_blocks`).  The quantitative Poisson approximation
`abs_pprob_sub_poisson_le` of `Interior/Poisson/Basic.lean` then gives the explicit bound

`|p_H(x, k) - e^{-s₀} s₀^{s₀} / s₀!| ≤ 8 s₀² / r`  (`abs_pprob_FH_sub_poisson_le`).
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace Poisson

open _root_.UpperMatching.Bernoulli

/-- At a saddle with `N - k = s₀ ≥ 1`, the benchmark has at least one block. -/
lemma r_pos_of_vac (Γ : Inst) {k s₀ : ℕ} (hk : k + s₀ = Γ.N) (hs₀ : 0 < s₀) : 0 < Γ.r := by
  rcases Nat.eq_zero_or_pos Γ.r with h | h
  · have : Γ.N = 0 := by simp [Inst.N, h]
    omega
  · exact h

/-- The factorization of the benchmark by blocks at a saddle with `s₀ = N - k ≥ 1` vacancies:
`F_H = ∏_{(a, i) ∈ Fin r × Fin d} (1 + λ_i X)`, the vacancy probabilities sum to `s₀`, each is at
most `s₀ / r`, and the sum of their squares is at most `s₀² / r`. -/
lemma exists_factor_FH_blocks (Γ : Inst) {k s₀ : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x)
    (hk : k + s₀ = Γ.N) (hs₀ : 0 < s₀) :
    ∃ l : Fin Γ.r × Fin Γ.d → ℝ, (∀ p, 0 ≤ l p) ∧ Γ.FH = ∏ p, (1 + C (l p) * X) ∧
      ∑ p, vacp (l p) x = s₀ ∧ (∀ p, vacp (l p) x ≤ s₀ / Γ.r) ∧
      ∑ p, vacp (l p) x ^ 2 ≤ (s₀ : ℝ) ^ 2 / Γ.r := by
  obtain ⟨hx, hmean⟩ := hs
  obtain ⟨lb, hlb, hb⟩ := exists_factor_blockR Γ.d
  have hlb0 : ∀ i ∈ (Finset.univ : Finset (Fin Γ.d)), 0 ≤ lb i := fun i _ => (hlb i).1.le
  have hr : 0 < Γ.r := r_pos_of_vac Γ hk hs₀
  have hr' : (0 : ℝ) < Γ.r := by exact_mod_cast hr
  -- the mean number of vacancies of one block
  have hbm : ∑ i, vacp (lb i) x = Γ.d - pmean (blockR Γ.d) x := by
    rw [hb, pmean_prod_linear hlb0 hx.le]
    simp [vacp, Finset.sum_sub_distrib]
  have hrm : (Γ.r : ℝ) * pmean (blockR Γ.d) x = k := by
    rw [← pmean_FH Γ hx.le]
    exact hmean
  have hN : (Γ.N : ℝ) = Γ.d * Γ.r := by simp [Inst.N]
  have hkN : (k : ℝ) + s₀ = Γ.N := by exact_mod_cast hk
  have hg : (Γ.r : ℝ) * ∑ i, vacp (lb i) x = s₀ := by
    rw [hbm, mul_sub, hrm]
    linarith
  have hsum : ∑ p : Fin Γ.r × Fin Γ.d, vacp (lb p.2) x = s₀ := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hg
  have hle : ∀ p : Fin Γ.r × Fin Γ.d, vacp (lb p.2) x ≤ s₀ / Γ.r := by
    intro p
    rw [le_div_iff₀ hr', ← hg, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => vacp (lb i) x)
        (fun i _ => vacp_nonneg (hlb i).1.le hx.le) (Finset.mem_univ p.2)) hr'.le
  refine ⟨fun p => lb p.2, fun p => (hlb p.2).1.le, ?_, hsum, hle, ?_⟩
  · rw [Γ.FH_eq_pow, hb, Fintype.prod_prod_type]
    simp
  · calc ∑ p : Fin Γ.r × Fin Γ.d, vacp (lb p.2) x ^ 2
        ≤ ∑ p : Fin Γ.r × Fin Γ.d, vacp (lb p.2) x * (s₀ / Γ.r) :=
          Finset.sum_le_sum fun p _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hle p) (vacp_nonneg (hlb p.2).1.le hx.le)
      _ = (s₀ : ℝ) ^ 2 / Γ.r := by
          rw [← Finset.sum_mul, hsum]
          ring

/-- The number of factors of the factorization by blocks. -/
lemma card_blocks (Γ : Inst) :
    #(Finset.univ : Finset (Fin Γ.r × Fin Γ.d)) = Γ.N := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Inst.N, mul_comm]

/-- The quantitative form of `PoissonMass`: at a saddle with `s₀ = N - k ≥ 1` vacancies,
`|p_H(x, k) - e^{-s₀} s₀^{s₀} / s₀!| ≤ 8 s₀² / r`. -/
theorem abs_pprob_FH_sub_poisson_le (Γ : Inst) {k s₀ : ℕ} {x : ℝ} (hs : Γ.IsSaddle k x)
    (hk : k + s₀ = Γ.N) (hs₀ : 0 < s₀) :
    |pprob Γ.FH x k - Real.exp (-(s₀ : ℝ)) * (s₀ : ℝ) ^ s₀ / (s₀.factorial : ℝ)|
      ≤ 8 * ((s₀ : ℝ) ^ 2 / Γ.r) := by
  obtain ⟨l, hl, hFH, hsum, -, hsq⟩ := exists_factor_FH_blocks Γ hs hk hs₀
  have h := abs_pprob_sub_poisson_le (Finset.univ : Finset (Fin Γ.r × Fin Γ.d)) l
    (fun p _ => hl p) hs.1.le k s₀ (by rw [card_blocks, hk])
  rw [← hFH, hsum] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))

end Poisson

open Poisson in
/-- Theorem 5.2, the reference probability (`proof.md`, line 575). -/
theorem poissonMass : PoissonMass := by
  intro s₀ hs₀ S k x hsad hk hr
  have hR : Tendsto (fun n => ((S n).r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have h0 : Tendsto (fun n => 8 * ((s₀ : ℝ) ^ 2 / ((S n).r : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (s₀ : ℝ) ^ 2)).div_atTop hR).const_mul 8
    rwa [mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  rw [Real.norm_eq_abs]
  exact abs_pprob_FH_sub_poisson_le (S n) (hsad n) (hk n) hs₀

end UpperMatching
