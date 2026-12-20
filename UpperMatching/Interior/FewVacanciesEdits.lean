import UpperMatching.Interior.Edits.Regime
import UpperMatching.Interior.BlockScale

/-!
# Theorem 5.2, the parallel step: edits with a fixed number of vacancies
(`proof.md`, lines 585–595)

`fewVacanciesEdits_of : PoissonMass → FewVacanciesEdits`: on a sequence of saddles with a
constant number `s₀ ≥ 1` of vacancies, `r → ∞`, `d → ∞` and a labelling of the benchmark with
`a/d → 0`, the inequality (C.1) holds with every factor `ε > 0` for all large indices.

The deterministic part is shared with Lemma 4.9 (`Interior/Edits`); the conclusion for one
instance is `Edits.C1_few`.  This file checks its hypotheses for large indices: the block gap
is `g = s₀/r → 0`, the integral over the circle is at most `4 g η + 2ρ`, and the reference
probability tends to the positive Poisson limit.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

/-- **Theorem 5.2, the parallel step** (`proof.md`, lines 585–595) from the Poisson limit of
the reference probability. -/
theorem fewVacanciesEdits_of (hpm : PoissonMass) : FewVacanciesEdits := by
  intro s₀ hs0 S k x a hs hk hr hd ha hedit ε hε
  have hlim := hpm s₀ hs0 S k x hs hk hr
  set L : ℝ := Real.exp (-(s₀ : ℝ)) * (s₀ : ℝ) ^ s₀ / (s₀.factorial : ℝ) with hL
  have hL0 : 0 < L := by
    have h1 : (0 : ℝ) < s₀ := by exact_mod_cast hs0
    have h2 : (0 : ℝ) < (s₀.factorial : ℝ) := by exact_mod_cast s₀.factorial_pos
    positivity
  set p₀ : ℝ := L / 2 with hp₀
  have hp0 : 0 < p₀ := by positivity
  have he0 : 0 < ε * p₀ := mul_pos hε hp0
  have hpe : ∀ᶠ n in atTop, p₀ < pprob (S n).FH (x n) (k n) :=
    (tendsto_order.1 hlim).1 p₀ (by rw [hp₀]; linarith)
  have hre : ∀ᶠ n in atTop, ⌈8 * (s₀ : ℝ) / (ε * p₀)⌉₊ + s₀ ≤ (S n).r :=
    hr.eventually_ge_atTop _
  have hde : ∀ᶠ n in atTop, 6 ≤ (S n).d := hd.eventually_ge_atTop 6
  set τ : ℝ := min (1 / 8) (ε * p₀ / (640 * (2 + ε * p₀))) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hae : ∀ᶠ n in atTop, (a n : ℝ) / (S n).d < τ := (tendsto_order.1 ha).2 τ hτ0
  filter_upwards [hedit, hpe, hre, hde, hae] with n hen hpn hrn hdn han
  have hd6 : (6 : ℝ) ≤ (S n).d := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) < (S n).d := by linarith
  have had : 8 * a n ≤ (S n).d := by
    have h1 : (a n : ℝ) / (S n).d < 1 / 8 := lt_of_lt_of_le han (min_le_left _ _)
    rw [div_lt_iff₀ hd0] at h1
    have h2 : ((8 * a n : ℕ) : ℝ) ≤ ((S n).d : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hB : 8 * (s₀ : ℝ) ≤ ε * p₀ * (S n).r := by
    have h1 : 8 * (s₀ : ℝ) / (ε * p₀) ≤ ⌈8 * (s₀ : ℝ) / (ε * p₀)⌉₊ := Nat.le_ceil _
    have h2 : ((⌈8 * (s₀ : ℝ) / (ε * p₀)⌉₊ : ℕ) : ℝ) ≤ ((S n).r : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ _).trans hrn
    have h3 := h1.trans h2
    rw [div_le_iff₀ he0] at h3
    linarith
  have ha' : 640 * ((a n : ℝ) / (S n).d) * (2 + ε * p₀) ≤ ε * p₀ := by
    have h1 : (a n : ℝ) / (S n).d ≤ ε * p₀ / (640 * (2 + ε * p₀)) :=
      (lt_of_lt_of_le han (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  exact Edits.C1_few blockScale (S n) (hs n) hen (hk n) hs0 hdn
    ((Nat.le_add_left _ _).trans hrn) had hε hp0 hpn.le hB ha'

end UpperMatching
