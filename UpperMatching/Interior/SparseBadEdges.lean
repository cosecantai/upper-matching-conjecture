import UpperMatching.Interior.BadEdges.Moment
import UpperMatching.Interior.Assembly

/-!
# Lemma 4.7: the set of bad edges is sparse

`sparseBadEdges_of : BoundedDeletion → BoundedDeletionEdges → SparseBadEdges`
(`proof.md`, lines 430–452).  Only `BoundedDeletionEdges` (with at most three edges) is used.

The proof for one instance is in `Interior/BadEdges/`:
* `Count.lean`: step 1, `geo_count` (at least `d⁴/80` configurations for `d ≥ 800`);
* `Swap.lean`, `Exchange.lean`: step 3, the exchange inequality `exchange_bound`;
* `Lower.lean`: step 2, `lower_bound`;
* `Moment.lean`: step 4, `second_moment` and `instance_bound`.

Here the asymptotic bookkeeping is done: with `N` the number of oriented bad edges, `β = N/d`
and `ε = E W / d`, `instance_bound` gives `β ≤ K (1 + β) ε` with `K` polynomially bounded, so
`β ≤ 2 K ε` once `K ε ≤ 1/2`, and `b₀ ≤ N`.
-/

set_option linter.unusedSectionVars false

open Finset Filter

open scoped Classical Topology

namespace UpperMatching.BadEdges

/-- A sequence bounded by a constant multiple of a power of a polynomially bounded sequence
`P ≥ 1` is polynomially bounded. -/
lemma polyBdd_of_le {f P m : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hP : PolyBdd P m)
    (hP1 : ∀ n, 1 ≤ P n) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (h : ∀ n, |f n| ≤ C * P n ^ k) :
    PolyBdd f m := by
  obtain ⟨A, hA⟩ := hP
  refine ⟨A * k + 1, ?_⟩
  filter_upwards [hA, hm.eventually_ge_atTop (max C 1)] with n h1 h2
  have hmC : C ≤ m n := (le_max_left _ _).trans h2
  have hm1 : 1 ≤ m n := (le_max_right _ _).trans h2
  have hP0 : 0 ≤ P n := by linarith [hP1 n]
  rw [abs_of_nonneg hP0] at h1
  have hmA : 0 ≤ m n ^ (A * k) := pow_nonneg (by linarith) _
  calc |f n| ≤ C * P n ^ k := h n
    _ ≤ C * (m n ^ A) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 h1 k) hC
    _ = C * m n ^ (A * k) := by rw [← pow_mul]
    _ ≤ m n * m n ^ (A * k) := mul_le_mul_of_nonneg_right hmC hmA
    _ = m n ^ (A * k + 1) := by ring

end UpperMatching.BadEdges

namespace UpperMatching

open BadEdges

/-- Lemma 4.7 (`proof.md`, lines 430–452): under the hypotheses of Lemma 4.6, `b₀ / d` is
negligible. -/
theorem sparseBadEdges_of (_hbd : BoundedDeletion) (hbe : BoundedDeletionEdges) :
    SparseBadEdges := by
  intro S y m hreg
  have hm := hreg.tendsto
  obtain ⟨P, hP1, hPbdd, hev⟩ := hbe S y m hreg 3
  have hd0 : ∀ n, (0 : ℝ) < (S n).d := fun n => (hreg.pos n).trans_le (hreg.le n)
  -- the degree tends to infinity
  have hd800 : ∀ᶠ n in atTop, 800 ≤ (S n).d := by
    have h0 := hreg.inv_d.tendsto_zero hm
    have h1 : ∀ᶠ n in atTop, 1 / ((S n).d : ℝ) < 1 / 800 :=
      h0.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h1] with n hn
    have h2 : (800 : ℝ) < (S n).d := by
      rw [div_lt_div_iff₀ (hd0 n) (by norm_num)] at hn
      linarith
    exact_mod_cast h2.le
  -- the bound for the free degrees
  set L : ℕ → ℕ := fun n => ⌈8 * P n⌉₊ with hLdef
  have hL1 : ∀ n, 8 * P n ≤ (L n : ℝ) := fun n => Nat.le_ceil _
  have hL2 : ∀ n, (L n : ℝ) ≤ 9 * P n := fun n => by
    have h := Nat.ceil_lt_add_one (by linarith [hP1 n] : (0 : ℝ) ≤ 8 * P n)
    have := hP1 n
    simp only [hLdef]
    linarith
  set ε : ℕ → ℝ := fun n => (S n).expect (y n) (S n).W / (S n).d with hεdef
  have hε : Negl ε m := hreg.EW
  -- the polynomially bounded factors
  set K : ℕ → ℝ := fun n =>
    2 * (640 * P n * (((L n : ℝ) + 2) ^ 2 * ((L n : ℝ) + 3) ^ 2)) ^ 2 * P n with hKdef
  have hK0 : ∀ n, 0 ≤ K n := fun n => by
    have := hP1 n
    simp only [hKdef]
    positivity
  have hKbdd : PolyBdd K m := by
    refine polyBdd_of_le hm hPbdd hP1 (C := 2 * (640 * (11 ^ 2 * 12 ^ 2)) ^ 2) (by norm_num) 11
      fun n => ?_
    have hP := hP1 n
    have hL0 : (0 : ℝ) ≤ L n := Nat.cast_nonneg _
    have h2 : (L n : ℝ) + 2 ≤ 11 * P n := by linarith [hL2 n]
    have h3 : (L n : ℝ) + 3 ≤ 12 * P n := by linarith [hL2 n]
    rw [abs_of_nonneg (hK0 n)]
    simp only [hKdef]
    have hA : ((L n : ℝ) + 2) ^ 2 * ((L n : ℝ) + 3) ^ 2 ≤ (11 * P n) ^ 2 * (12 * P n) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) h2 2) (pow_le_pow_left₀ (by linarith) h3 2)
        (by positivity) (by positivity)
    have hB : 640 * P n * (((L n : ℝ) + 2) ^ 2 * ((L n : ℝ) + 3) ^ 2)
        ≤ 640 * P n * ((11 * P n) ^ 2 * (12 * P n) ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have hC : (640 * P n * (((L n : ℝ) + 2) ^ 2 * ((L n : ℝ) + 3) ^ 2)) ^ 2
        ≤ (640 * P n * ((11 * P n) ^ 2 * (12 * P n) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB 2
    calc 2 * (640 * P n * (((L n : ℝ) + 2) ^ 2 * ((L n : ℝ) + 3) ^ 2)) ^ 2 * P n
        ≤ 2 * (640 * P n * ((11 * P n) ^ 2 * (12 * P n) ^ 2)) ^ 2 * P n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) (by linarith)
      _ = 2 * (640 * (11 ^ 2 * 12 ^ 2)) ^ 2 * P n ^ 11 := by ring
  set Q : ℕ → ℝ := fun n => 640 * P n * (1 + (L n : ℝ)) ^ 2 with hQdef
  have hQbdd : PolyBdd Q m := by
    refine polyBdd_of_le hm hPbdd hP1 (C := 64000) (by norm_num) 3 fun n => ?_
    have hP := hP1 n
    have hL0 : (0 : ℝ) ≤ L n := Nat.cast_nonneg _
    have h1 : 1 + (L n : ℝ) ≤ 10 * P n := by linarith [hL2 n]
    have hQ0 : 0 ≤ Q n := by simp only [hQdef]; positivity
    rw [abs_of_nonneg hQ0]
    simp only [hQdef]
    calc 640 * P n * (1 + (L n : ℝ)) ^ 2 ≤ 640 * P n * (10 * P n) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1 2) (by linarith)
      _ = 64000 * P n ^ 3 := by ring
  -- negligible products
  have hη : Negl (fun n => ε n * K n) m := hε.mul_polyBdd hKbdd hm
  have hsm : Negl (fun n => ε n * Q n) m := hε.mul_polyBdd hQbdd hm
  have hη0 := hη.tendsto_zero hm
  have hηhalf : ∀ᶠ n in atTop, ε n * K n < 1 / 2 := hη0.eventually (gt_mem_nhds (by norm_num))
  have hsm1 : ∀ᶠ n in atTop, |ε n * Q n| * m n ^ 0 ≤ 1 := hsm 0
  -- the inequality for all large indices
  refine hη.of_le hm 2 ?_
  filter_upwards [hev, hd800, hηhalf, hsm1] with n hn hdn hhalf hsmall
  have h46 : Lemma46 (S n) (y n) (P n) :=
    ⟨hreg.pos n, hreg.le n, hP1 n, fun Ls hLs hc => hn Ls hLs hc⟩
  have hsmall' : 640 * P n * (1 + (L n : ℝ)) ^ 2 *
      ((S n).expect (y n) (S n).W / (S n).d) ≤ 1 := by
    rw [pow_zero, mul_one] at hsmall
    have := le_trans (le_abs_self _) hsmall
    simp only [hεdef, hQdef] at this
    linarith
  have hinst := instance_bound h46 hdn (hL1 n) hsmall'
  set β := (NO (S n) : ℝ) / (S n).d with hβ
  have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (hd0 n).le
  have hinst' : β ≤ (ε n * K n) * (1 + β) := by
    simp only [hεdef, hKdef]
    linarith
  have hβle : β ≤ 2 * (ε n * K n) := by nlinarith
  have hb : ((S n).b0 : ℝ) / (S n).d ≤ β := by
    rw [hβ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast b0_le_NO (S n)) (hd0 n).le
  have hb0 : (0 : ℝ) ≤ ((S n).b0 : ℝ) / (S n).d := div_nonneg (Nat.cast_nonneg _) (hd0 n).le
  rw [abs_of_nonneg hb0]
  calc ((S n).b0 : ℝ) / (S n).d ≤ β := hb
    _ ≤ 2 * (ε n * K n) := hβle
    _ ≤ 2 * |ε n * K n| := by linarith [le_abs_self (ε n * K n)]

end UpperMatching
