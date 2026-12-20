import UpperMatching.Interior.Edits.Regime
import UpperMatching.Interior.BlockScale

/-!
# Lemma 4.9: signed edits (`proof.md`, C.8, lines 473–521)

`signedEdits_of : CentralMass → SignedEdits`: on a sequence of saddles with `m = N - k → ∞`,
`1/d` negligible and a labelling of the benchmark with `a/d` negligible, the inequality (C.1)
holds with every factor `ε > 0` for all large indices.

The proof is in the files of `Interior/Edits`:

* `Expansion.lean`: the signed expansion (C.13) over the sets of changed edges;
* `Block.lean`: the residual block estimate `(d x)^s F_{H-U}(x) ≤ 2^s F_H(x)` and the residual
  polynomials of one or two removed vertices in a labelled benchmark;
* `Linear.lean`: the block identities behind (C.14)/(C.15) and the dominated polynomials;
* `Paired.lean`: the two paired contributions `L2`, `L3`: their values (C.14) and their
  decompositions (C.15);
* `Core.lean`: the remainder, and the deterministic estimate `Edits.core` for one instance;
* `Regime.lean`: the integral over the circle and (C.1) for one instance (`Edits.C1_signed`).

This file checks the hypotheses of `Edits.C1_signed` for large indices.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

/-- **Lemma 4.9** (`proof.md`, lines 473–521) from the central mass of Lemma 4.2. -/
theorem signedEdits_of (hcm : CentralMass) : SignedEdits := by
  intro S k x a hs hm hd ha hedit ε hε
  obtain ⟨c, hc, K, hK⟩ := hcm
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hec : 0 < ε * c' := mul_pos hε hc'0
  set M : ℝ := 9 + K + (40 / (ε * c')) ^ 2 + 640 * (2 + ε) / (ε * c') with hM
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (40 / (ε * c')) ^ 2 := sq_nonneg _
  have hr0 : (0 : ℝ) ≤ 640 * (2 + ε) / (ε * c') := by positivity
  filter_upwards [hedit, hd 2, ha 3, hm.eventually_ge_atTop M] with n hen hdn han hmn
  set m : ℝ := (S n).vac (k n) with hmdef
  have hm9 : 9 ≤ m := by linarith
  have hmK : (K : ℝ) ≤ m := by linarith
  have hm40 : (40 / (ε * c')) ^ 2 ≤ m := by linarith
  have hm640 : 640 * (2 + ε) / (ε * c') ≤ m := by linarith
  -- the natural number of vacancies
  set mn : ℕ := (S n).N - k n with hmn'
  have hmmn : m = (mn : ℝ) := rfl
  have hmn9 : 9 ≤ mn := by
    have : (9 : ℝ) ≤ (mn : ℝ) := by rw [← hmmn]; exact hm9
    exact_mod_cast this
  have hKmn : K ≤ mn := by
    have : (K : ℝ) ≤ (mn : ℝ) := by rw [← hmmn]; exact hmK
    exact_mod_cast this
  have hkN : k n + mn = (S n).N := by omega
  have hN : 0 < (S n).d * (S n).r := by
    have : 0 < (S n).N := by omega
    exact this
  have hd0n : 0 < (S n).d := by
    rcases Nat.eq_zero_or_pos (S n).d with h | h
    · rw [h] at hN; simp at hN
    · exact h
  have hr0n : 0 < (S n).r := by
    rcases Nat.eq_zero_or_pos (S n).r with h | h
    · rw [h] at hN; simp at hN
    · exact h
  have hd0 : (0 : ℝ) < (S n).d := by exact_mod_cast hd0n
  -- `d ≥ m²` and `(a/d) m³ ≤ 1`
  have hdm : m ^ 2 ≤ (S n).d := by
    have h1 : |1 / ((S n).d : ℝ)| * m ^ 2 ≤ 1 := hdn
    rw [abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hd0, mul_one] at h1
    exact h1
  have ham : (a n : ℝ) / (S n).d * m ^ 3 ≤ 1 := by
    have h1 : |(a n : ℝ) / (S n).d| * m ^ 3 ≤ 1 := han
    rwa [abs_of_nonneg (by positivity)] at h1
  -- the square root
  set s : ℝ := Real.sqrt m with hsdef
  have hs2 : s ^ 2 = m := Real.sq_sqrt (by linarith)
  have hs3 : 3 ≤ s := by
    rw [hsdef, Real.le_sqrt' (by norm_num)]
    linarith
  have hs0 : 0 < s := by linarith
  have h1 : 40 ≤ ε * c' * s := by
    have h : 40 / (ε * c') ≤ s := by
      rw [hsdef, Real.le_sqrt' (by positivity)]
      exact hm40
    rw [div_le_iff₀ hec] at h
    linarith
  have h2 : 640 * (2 + ε) ≤ ε * c' * s ^ 2 := by
    have h := hm640
    rw [div_le_iff₀ hec] at h
    rw [hs2]
    linarith
  -- the central mass
  have hdmn : mn * mn ≤ (S n).d := by
    have : ((mn * mn : ℕ) : ℝ) ≤ ((S n).d : ℝ) := by
      push_cast
      rw [← hmmn]
      nlinarith
    exact_mod_cast this
  have hdN : (S n).d ≤ (S n).N := Nat.le_mul_of_pos_right _ hr0n
  have h2mn : 2 * mn ≤ mn * mn := Nat.mul_le_mul_right mn (by omega)
  have hmk : mn ≤ k n := by omega
  have hmIn : (S n).mIn (k n) = m := by
    rw [Inst.mIn, hmmn, ← hmn', min_eq_right hmk]
  have hp := hK (S n) (k n) (x n) (hs n) (by omega) (by omega)
  rw [hmIn] at hp
  exact Edits.C1_signed blockScale (S n) (hs n) hen hs2 hs3 hdm ham hc'0 (min_le_right _ _)
    ((min_le_left _ _).trans hp) hε h1 h2

end UpperMatching
