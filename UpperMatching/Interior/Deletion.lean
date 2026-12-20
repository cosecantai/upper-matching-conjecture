import UpperMatching.Interior.Deletion.Bounds

/-!
# Lemma 4.6 (bounded-deletion probabilities)

`proof.md`, C.5, lines 406–428.  The two statements of `Interior/Statements.lean`:

* `boundedDeletion : BoundedDeletion`: in the regime of Lemma 4.6, after the deletion of at most
  `l` vertices every remaining vertex is free with probability between `1/(P d)` and `P/d`,
  with `P = 1 + 3 (16 d/y + l + 4) d/y`;
* `boundedDeletionEdges : BoundedDeletionEdges`: the statements about `l` given disjoint edges,
  from `boundedDeletion` with the budget `2 l`.

The work for one instance is in `Interior/Deletion/Bounds.lean`; here the hypotheses of
`LocalRegime` are turned into the numerical hypotheses used there, for all large indices.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

namespace Deletion

lemma polyBdd_mul {f g m : ℕ → ℝ} (hf : PolyBdd f m) (hg : PolyBdd g m) :
    PolyBdd (fun n => f n * g n) m := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with n h1 h2
  rw [abs_mul, pow_add]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

lemma polyBdd_pow {f m : ℕ → ℝ} (hf : PolyBdd f m) (k : ℕ) :
    PolyBdd (fun n => f n ^ k) m := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨A * k, ?_⟩
  filter_upwards [hA] with n h1
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 k

end Deletion

open Deletion

/-- **Lemma 4.6, vertices** (`proof.md`, lines 406–426). -/
theorem boundedDeletion : BoundedDeletion := by
  intro S y m hR l
  have hR1 : ∀ n, 1 ≤ ((S n).d : ℝ) / y n := fun n => (one_le_div (hR.pos n)).mpr (hR.le n)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  refine ⟨fun n => 1 + 3 * (16 * (((S n).d : ℝ) / y n) + l + 4) * (((S n).d : ℝ) / y n),
    fun n => ?_, ?_, ?_⟩
  · have := hR1 n
    have h : 0 ≤ 3 * (16 * (((S n).d : ℝ) / y n) + l + 4) * (((S n).d : ℝ) / y n) := by
      positivity
    linarith
  · obtain ⟨B, hB⟩ := hR.ratio
    refine ⟨2 * B + 1, ?_⟩
    filter_upwards [hB, hR.tendsto.eventually_ge_atTop (3 * (l : ℝ) + 61)] with n hn hm
    have h1 := hR1 n
    have hRn : ((S n).d : ℝ) / y n ≤ m n ^ B := (le_abs_self _).trans hn
    have hm1 : 1 ≤ m n := by linarith
    have hmB : 1 ≤ m n ^ B := one_le_pow₀ hm1
    rw [abs_of_nonneg (by positivity)]
    calc 1 + 3 * (16 * (((S n).d : ℝ) / y n) + l + 4) * (((S n).d : ℝ) / y n)
        ≤ 1 + 3 * (16 * m n ^ B + l + 4) * m n ^ B := by gcongr
      _ ≤ (3 * (l : ℝ) + 61) * (m n ^ B * m n ^ B) := by
          have hx2 : m n ^ B ≤ m n ^ B * m n ^ B := le_mul_of_one_le_left (by linarith) hmB
          have hlx : (l : ℝ) * m n ^ B ≤ l * (m n ^ B * m n ^ B) :=
            mul_le_mul_of_nonneg_left hx2 hl0
          nlinarith
      _ ≤ m n * (m n ^ B * m n ^ B) := by gcongr
      _ = m n ^ (2 * B + 1) := by ring
  · filter_upwards [hR.EW 0, hR.inv_d 1,
      hR.tendsto.eventually_ge_atTop (((6 * (l + 1) : ℕ) : ℝ))] with n h1 h2 h3 A hA v hv
    have hy := hR.pos n
    have hyd := hR.le n
    have hd1 := one_le_d (y n) hy hyd
    have hdpos : (0 : ℝ) < (S n).d := hy.trans_le hyd
    have hRn := hR1 n
    have hdm : m n ≤ (S n).d := by
      rw [pow_one, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hdpos, mul_one] at h2
      exact h2
    have hd6 : 6 * (l + 1) ≤ (S n).d := by exact_mod_cast h3.trans hdm
    have hEW1 : (S n).expect (y n) (S n).W ≤ (S n).d := by
      rw [pow_zero, mul_one] at h1
      have := (le_abs_self _).trans h1
      rwa [div_le_one hdpos] at this
    have hinv : 1 / y n ≤ ((S n).d : ℝ) / y n := div_le_div_of_nonneg_right hd1 hy.le
    have hc9 : ((S n).d : ℝ) * (1 + 1 / y n + 2 * (S n).d / y n)
        + 4 * (S n).expect (y n) (S n).W
        ≤ (S n).d * (16 * (((S n).d : ℝ) / y n) / 2) := by
      rw [mul_div_assoc 2]
      nlinarith
    exact freeProb_bounds (y n) hy hyd (K := 16 * (((S n).d : ℝ) / y n)) (by positivity)
      hc9 hd6 hA hv

/-- **Lemma 4.6, edges** (`proof.md`, lines 406 and 428), from the vertex statement with the
deletion budget `2 l`. -/
theorem boundedDeletionEdges : BoundedDeletionEdges := by
  intro S y m hR l
  obtain ⟨P, hP1, hPb, hP⟩ := boundedDeletion S y m hR (2 * l)
  have hR1 : ∀ n, 1 ≤ ((S n).d : ℝ) / y n := fun n => (one_le_div (hR.pos n)).mpr (hR.le n)
  refine ⟨fun n => P n * ((((S n).d : ℝ) / y n) ^ l * P n ^ (2 * l)), fun n => ?_, ?_, ?_⟩
  · have h1 : 1 ≤ (((S n).d : ℝ) / y n) ^ l := one_le_pow₀ (hR1 n)
    have h2 : 1 ≤ P n ^ (2 * l) := one_le_pow₀ (hP1 n)
    have h3 := hP1 n
    have h4 : 1 ≤ (((S n).d : ℝ) / y n) ^ l * P n ^ (2 * l) := by nlinarith
    nlinarith
  · exact polyBdd_mul hPb (polyBdd_mul (polyBdd_pow hR.ratio l) (polyBdd_pow hPb (2 * l)))
  · filter_upwards [hP] with n hn L hL hLl
    have hy := hR.pos n
    have hyd := hR.le n
    have hb := subset_expect_bounds (y n) hy hyd (hP1 n) hn hL hLl
    refine ⟨hb.1, hb.2, fun v => ?_⟩
    refine (subset_freeDeg_le (y n) hy hyd (hP1 n) hn hL hLl v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      ((S n).expect_nonneg hy.le fun M => by split_ifs <;> norm_num)
    have h1 : 1 ≤ (((S n).d : ℝ) / y n) ^ l := one_le_pow₀ (hR1 n)
    have h2 : 1 ≤ P n ^ (2 * l) := one_le_pow₀ (hP1 n)
    have h3 := hP1 n
    have h4 : 1 ≤ (((S n).d : ℝ) / y n) ^ l * P n ^ (2 * l) := by nlinarith
    nlinarith

end UpperMatching
