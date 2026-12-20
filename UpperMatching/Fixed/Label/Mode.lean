import UpperMatching.Fixed.Label.Setup

/-!
# Section 6.3 (Lemma 6.4): a near-unit mode, deterministic estimates ((D.6))

Let `f` be a real eigenvector of the adjacency matrix for the eigenvalue `μ d`, scaled by
`∑ f_j² = d / 4`, with `9/10 ≤ |μ| ≤ 1`, in a graph with all degrees in `[d - C, d]`, `4 C ≤ d`,
on at most `κ d` vertices (`proof.md` 694–702).  With `a_i = ∑_j P_{ij} f_j` (`rowAvg`):

* `|f_i| ≤ 1`, `|a_i| ≤ 1`, `|a_i - μ f_i| ≤ 2 C / d`;
* `|∑_{i ∼ j} a_i - d μ² f_j| ≤ 2 C` and `|∑ a_i - ∑ f_j| ≤ 3 κ C`;
* `∑ P_{ij} (f_j - a_i)² ≥ (1 - μ²) d / 4 - C - 5 κ C` (`energy_ge`);
* `∑ P_{ij} (a_i - μ² f_j)² ≥ μ⁴ ∑ P_{ij} (f_j - a_i)²` (`slope_ge`).

The source uses `b_j = ∑_i A_{ij} a_i / e_j`; here `b_j = μ² f_j`, which differs from it by
`O(1/d)` and makes the second sum of (D.6) an exact computation.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label

section Mode

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- `a_i = ∑_j P_{ij} f_j`. -/
noncomputable def rowAvg (f : W → ℝ) (i : W) : ℝ :=
  (∑ j ∈ H.neighborFinset i, f j) / (H.degree i : ℝ)

lemma sum_sum_neighbor (φ : W → W → ℝ) :
    ∑ i, ∑ j ∈ H.neighborFinset i, φ i j = ∑ j, ∑ i ∈ H.neighborFinset j, φ i j := by
  refine Finset.sum_comm' fun i j => ?_
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]

lemma abs_rowAvg_le {f : W → ℝ} (hf : ∀ j, |f j| ≤ 1) (i : W) : |rowAvg H f i| ≤ 1 := by
  unfold rowAvg
  rw [abs_div, Nat.abs_cast]
  have h1 : |∑ j ∈ H.neighborFinset i, f j| ≤ (H.degree i : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ H.neighborFinset i, |f j| ≤ ∑ _j ∈ H.neighborFinset i, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hf j
      _ = (H.degree i : ℝ) := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  exact div_le_one_of_le₀ h1 (Nat.cast_nonneg _)

section Eigen

variable {d C κ : ℕ} {μ : ℝ} {f : W → ℝ}

lemma deg_ge (hd4 : 4 * C ≤ d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (i : W) :
    3 / 4 * (d : ℝ) ≤ (H.degree i : ℝ) := by
  have hdi : (d : ℝ) ≤ (H.degree i : ℝ) + C := by exact_mod_cast (hdeg i).1
  have hCd' : 4 * (C : ℝ) ≤ d := by exact_mod_cast hd4
  linarith

lemma degree_mul_rowAvg (hd1 : 0 < d) (hd4 : 4 * C ≤ d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (f : W → ℝ) (i : W) :
    (H.degree i : ℝ) * rowAvg H f i = ∑ j ∈ H.neighborFinset i, f j := by
  have h1 := deg_ge H hd4 hdeg i
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h2 : (H.degree i : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (H.degree i : ℝ) := by linarith
    exact this.ne'
  unfold rowAvg
  field_simp

lemma abs_f_le_one (hd1 : 0 < d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (hN : ∀ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * f i)
    (hnorm : ∑ j, f j ^ 2 = (d : ℝ) / 4) (hμ : 9 / 10 ≤ |μ|) (i : W) : |f i| ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
  have h1 : (∑ j ∈ H.neighborFinset i, f j) ^ 2
      ≤ (H.degree i : ℝ) * ∑ j ∈ H.neighborFinset i, f j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (H.neighborFinset i) (fun _ => (1 : ℝ)) f
    simpa using h
  have h2 : ∑ j ∈ H.neighborFinset i, f j ^ 2 ≤ (d : ℝ) / 4 := by
    rw [← hnorm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => sq_nonneg _)
  have h3 : (μ * (d : ℝ) * f i) ^ 2 ≤ (d : ℝ) * ((d : ℝ) / 4) := by
    rw [← hN i]
    refine h1.trans (mul_le_mul hdi' h2 (Finset.sum_nonneg fun j _ => sq_nonneg _) hd0.le)
  have hμ2 : 81 / 100 ≤ μ ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hd2 : 0 < (d : ℝ) ^ 2 := by positivity
  have h4 : 81 / 100 * ((d : ℝ) ^ 2 * f i ^ 2) ≤ μ ^ 2 * ((d : ℝ) ^ 2 * f i ^ 2) :=
    mul_le_mul_of_nonneg_right hμ2 (by positivity)
  have h5 : (d : ℝ) ^ 2 * f i ^ 2 ≤ (d : ℝ) ^ 2 * 1 := by nlinarith
  rw [← sq_le_one_iff_abs_le_one]
  exact le_of_mul_le_mul_left h5 hd2

lemma abs_rowAvg_sub_le (hd1 : 0 < d) (hd4 : 4 * C ≤ d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (hN : ∀ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * f i)
    (hf : ∀ j, |f j| ≤ 1) (hμ1 : |μ| ≤ 1) (i : W) :
    |rowAvg H f i - μ * f i| ≤ 2 * (C : ℝ) / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h1 := deg_ge H hd4 hdeg i
  have hdi : (d : ℝ) ≤ (H.degree i : ℝ) + C := by exact_mod_cast (hdeg i).1
  have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
  have hdi0 : (0 : ℝ) < (H.degree i : ℝ) := by linarith
  have e : rowAvg H f i - μ * f i
      = μ * f i * (((d : ℝ) - (H.degree i : ℝ)) / (H.degree i : ℝ)) := by
    unfold rowAvg
    rw [hN i]
    field_simp
  rw [e, abs_mul, abs_mul]
  have h2 : |μ| * |f i| ≤ 1 := by
    calc |μ| * |f i| ≤ 1 * 1 := mul_le_mul hμ1 (hf i) (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul _
  have h3 : |((d : ℝ) - (H.degree i : ℝ)) / (H.degree i : ℝ)| ≤ 2 * (C : ℝ) / (d : ℝ) := by
    rw [abs_div, abs_of_pos hdi0, abs_of_nonneg (by linarith), div_le_div_iff₀ hdi0 hd0]
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    nlinarith
  calc |μ| * |f i| * |((d : ℝ) - (H.degree i : ℝ)) / (H.degree i : ℝ)|
      ≤ 1 * (2 * (C : ℝ) / (d : ℝ)) := mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
    _ = 2 * (C : ℝ) / (d : ℝ) := one_mul _

lemma abs_sum_neighbor_rowAvg_sub_le (hd1 : 0 < d) (hd4 : 4 * C ≤ d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (hN : ∀ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * f i)
    (hf : ∀ j, |f j| ≤ 1) (hμ1 : |μ| ≤ 1) (j : W) :
    |∑ i ∈ H.neighborFinset j, rowAvg H f i - (d : ℝ) * (μ ^ 2 * f j)| ≤ 2 * (C : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdj' : (H.degree j : ℝ) ≤ d := by exact_mod_cast (hdeg j).2
  have e : ∑ i ∈ H.neighborFinset j, rowAvg H f i - (d : ℝ) * (μ ^ 2 * f j)
      = ∑ i ∈ H.neighborFinset j, (rowAvg H f i - μ * f i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hN j]
    ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ H.neighborFinset j, |rowAvg H f i - μ * f i|
      ≤ ∑ _i ∈ H.neighborFinset j, 2 * (C : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum fun i _ => abs_rowAvg_sub_le H hd1 hd4 hdeg hN hf hμ1 i
    _ = (H.degree j : ℝ) * (2 * (C : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (2 * (C : ℝ) / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hdj' (by positivity)
    _ = 2 * (C : ℝ) := by
      field_simp

lemma abs_sum_rowAvg_sub_le (hd1 : 0 < d) (hd4 : 4 * C ≤ d)
    (hcard : Fintype.card W ≤ κ * d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (hN : ∀ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * f i)
    (hf : ∀ j, |f j| ≤ 1) (hμ1 : |μ| ≤ 1) :
    |∑ i, rowAvg H f i - ∑ j, f j| ≤ 3 * (κ : ℝ) * (C : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hn : (Fintype.card W : ℝ) ≤ (κ : ℝ) * d := by exact_mod_cast hcard
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  -- first part
  have h1 : |∑ i, (rowAvg H f i - μ * f i)| ≤ 2 * (κ : ℝ) * (C : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |rowAvg H f i - μ * f i| ≤ ∑ _i : W, 2 * (C : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum fun i _ => abs_rowAvg_sub_le H hd1 hd4 hdeg hN hf hμ1 i
      _ = (Fintype.card W : ℝ) * (2 * (C : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (κ : ℝ) * d * (2 * (C : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 2 * (κ : ℝ) * (C : ℝ) := by
        field_simp
  -- second part: `(μ - 1) d ∑ f = ∑ (d_j - d) f_j`
  have h2 : (μ - 1) * (d : ℝ) * ∑ j, f j = ∑ j, ((H.degree j : ℝ) - d) * f j := by
    have e1 : ∑ i, ∑ j ∈ H.neighborFinset i, f j = ∑ j, (H.degree j : ℝ) * f j := by
      rw [sum_sum_neighbor H (fun _ j => f j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have e2 : ∑ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * ∑ i, f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hN i
    have e3 : ∑ j, ((H.degree j : ℝ) - d) * f j
        = ∑ j, (H.degree j : ℝ) * f j - (d : ℝ) * ∑ j, f j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e3, ← e1, e2]
    ring
  have h3 : |∑ j, ((H.degree j : ℝ) - d) * f j| ≤ (κ : ℝ) * d * (C : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |((H.degree j : ℝ) - d) * f j| ≤ ∑ _j : W, (C : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : (d : ℝ) ≤ (H.degree j : ℝ) + C := by exact_mod_cast (hdeg j).1
          have hdj' : (H.degree j : ℝ) ≤ d := by exact_mod_cast (hdeg j).2
          rw [abs_mul]
          have h4 : |(H.degree j : ℝ) - d| ≤ C := by
            rw [abs_le]
            constructor <;> linarith
          calc |(H.degree j : ℝ) - d| * |f j| ≤ (C : ℝ) * 1 :=
                mul_le_mul h4 (hf j) (abs_nonneg _) hC0
            _ = C := mul_one _
      _ = (Fintype.card W : ℝ) * (C : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (κ : ℝ) * d * (C : ℝ) := mul_le_mul_of_nonneg_right hn hC0
  have h5 : |(μ - 1) * ∑ j, f j| ≤ (κ : ℝ) * (C : ℝ) := by
    have e4 : (μ - 1) * ∑ j, f j = (∑ j, ((H.degree j : ℝ) - d) * f j) / (d : ℝ) := by
      rw [← h2]
      field_simp
    rw [e4, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    linarith
  have e5 : ∑ i, rowAvg H f i - ∑ j, f j
      = ∑ i, (rowAvg H f i - μ * f i) + (μ - 1) * ∑ j, f j := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [e5]
  have := abs_add_le (∑ i, (rowAvg H f i - μ * f i)) ((μ - 1) * ∑ j, f j)
  linarith

/-- The first sum of (D.6), from below. -/
lemma energy_ge (hd1 : 0 < d) (hd4 : 4 * C ≤ d)
    (hcard : Fintype.card W ≤ κ * d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (hN : ∀ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * f i)
    (hnorm : ∑ j, f j ^ 2 = (d : ℝ) / 4) (hf : ∀ j, |f j| ≤ 1) (hμ1 : |μ| ≤ 1) :
    (1 - μ ^ 2) * ((d : ℝ) / 4) - (C : ℝ) - 5 * (κ : ℝ) * (C : ℝ)
      ≤ energy H f (rowAvg H f) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hn : (Fintype.card W : ℝ) ≤ (κ : ℝ) * d := by exact_mod_cast hcard
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hCd' : 4 * (C : ℝ) ≤ d := by exact_mod_cast hd4
  -- each row
  have row : ∀ i, ((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, f j ^ 2
        - (μ ^ 2 * f i ^ 2 + 5 * (C : ℝ) / (d : ℝ))
      ≤ ((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, (f j - rowAvg H f i) ^ 2 := by
    intro i
    have h1 := deg_ge H hd4 hdeg i
    have hdi0 : (0 : ℝ) < (H.degree i : ℝ) := by linarith
    have hmul := degree_mul_rowAvg H hd1 hd4 hdeg f i
    have e : ∑ j ∈ H.neighborFinset i, (f j - rowAvg H f i) ^ 2
        = ∑ j ∈ H.neighborFinset i, f j ^ 2 - (H.degree i : ℝ) * rowAvg H f i ^ 2 := by
      have h2 : ∀ j ∈ H.neighborFinset i, (f j - rowAvg H f i) ^ 2
          = f j ^ 2 - 2 * rowAvg H f i * f j + rowAvg H f i ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← hmul, Finset.sum_const,
        SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      ring
    rw [e, mul_sub, ← mul_assoc, inv_mul_cancel₀ hdi0.ne', one_mul]
    -- `a_i² ≤ μ² f_i² + 5 C / d`
    have h3 := abs_le.1 (abs_rowAvg_sub_le H hd1 hd4 hdeg hN hf hμ1 i)
    have h4 : |μ * f i| ≤ 1 := by
      rw [abs_mul]
      calc |μ| * |f i| ≤ 1 * 1 := mul_le_mul hμ1 (hf i) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul _
    have h4' := abs_le.1 h4
    have hx0 : 0 ≤ 2 * (C : ℝ) / (d : ℝ) := by positivity
    have hx1 : 2 * (C : ℝ) / (d : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hd0]
      linarith
    have h5 : rowAvg H f i ^ 2 ≤ μ ^ 2 * f i ^ 2 + 5 * (C : ℝ) / (d : ℝ) := by
      have e2 : rowAvg H f i ^ 2
          = (μ * f i) ^ 2 + 2 * (μ * f i) * (rowAvg H f i - μ * f i)
            + (rowAvg H f i - μ * f i) ^ 2 := by ring
      have e3 : 5 * (C : ℝ) / (d : ℝ) = 5 / 2 * (2 * (C : ℝ) / (d : ℝ)) := by ring
      rw [e2, e3, mul_pow]
      set x := 2 * (C : ℝ) / (d : ℝ)
      set y := rowAvg H f i - μ * f i
      set z := μ * f i
      have h6 : 2 * z * y ≤ 2 * x := by
        have : |z * y| ≤ 1 * x := by
          rw [abs_mul]
          exact mul_le_mul h4 (abs_le.2 h3) (abs_nonneg _) (by norm_num)
        have := (abs_le.1 this).2
        linarith
      have h7 : y ^ 2 ≤ x ^ 2 := sq_le_sq' h3.1 h3.2
      have h8 : x ^ 2 ≤ 1 / 2 * x := by nlinarith
      have h9 : μ ^ 2 * f i ^ 2 = z ^ 2 := by
        show μ ^ 2 * f i ^ 2 = (μ * f i) ^ 2
        ring
      linarith
    linarith
  unfold energy
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => row i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  -- `∑_i d_i⁻¹ ∑_{j ∼ i} f_j² ≥ (d - C) / 4`
  have h1 : ((d : ℝ) - C) / 4 ≤ ∑ i, ((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, f j ^ 2 := by
    have h2 : ∑ i, ((d : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, f j ^ 2
        ≤ ∑ i, ((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, f j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 := deg_ge H hd4 hdeg i
      have hdi0 : (0 : ℝ) < (H.degree i : ℝ) := by linarith
      have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hdi0 hdi')
        (Finset.sum_nonneg fun j _ => sq_nonneg _)
    refine le_trans ?_ h2
    rw [← Finset.mul_sum, sum_sum_neighbor H (fun _ j => f j ^ 2)]
    have h4 : ((d : ℝ) - C) * ∑ j, f j ^ 2 ≤ ∑ j, ∑ _i ∈ H.neighborFinset j, f j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hdj : (d : ℝ) ≤ (H.degree j : ℝ) + C := by exact_mod_cast (hdeg j).1
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [hnorm] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hd0).le
    refine le_trans (le_of_eq ?_) h5
    field_simp
  have h6 : (Fintype.card W : ℝ) * (5 * (C : ℝ) / (d : ℝ)) ≤ 5 * (κ : ℝ) * (C : ℝ) := by
    calc (Fintype.card W : ℝ) * (5 * (C : ℝ) / (d : ℝ))
        ≤ (κ : ℝ) * d * (5 * (C : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 5 * (κ : ℝ) * (C : ℝ) := by
        field_simp
  nlinarith

/-- The second sum of (D.6), with `b_j = μ² f_j`, is at least `μ⁴` times the first. -/
lemma slope_ge (hd1 : 0 < d) (hd4 : 4 * C ≤ d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (f : W → ℝ) (μ : ℝ) :
    μ ^ 4 * energy H f (rowAvg H f)
      ≤ ∑ i, ((H.degree i : ℝ))⁻¹
          * ∑ j ∈ H.neighborFinset i, (rowAvg H f i - μ ^ 2 * f j) ^ 2 := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmul := degree_mul_rowAvg H hd1 hd4 hdeg f i
  have hdi0 : (0 : ℝ) ≤ ((H.degree i : ℝ))⁻¹ := by positivity
  have e : ∑ j ∈ H.neighborFinset i, (rowAvg H f i - μ ^ 2 * f j) ^ 2
      - μ ^ 4 * ∑ j ∈ H.neighborFinset i, (f j - rowAvg H f i) ^ 2
      = (H.degree i : ℝ) * ((1 - μ ^ 2) * rowAvg H f i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h2 : ∀ j ∈ H.neighborFinset i, (rowAvg H f i - μ ^ 2 * f j) ^ 2
          - μ ^ 4 * (f j - rowAvg H f i) ^ 2
        = (rowAvg H f i ^ 2 * (1 - μ ^ 4) + 2 * μ ^ 2 * (μ ^ 2 - 1) * rowAvg H f i * f j) :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum, ← hmul]
    ring
  have h3 : 0 ≤ (H.degree i : ℝ) * ((1 - μ ^ 2) * rowAvg H f i) ^ 2 := by positivity
  have h4 : μ ^ 4 * ∑ j ∈ H.neighborFinset i, (f j - rowAvg H f i) ^ 2
      ≤ ∑ j ∈ H.neighborFinset i, (rowAvg H f i - μ ^ 2 * f j) ^ 2 := by linarith
  calc μ ^ 4 * (((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, (f j - rowAvg H f i) ^ 2)
      = ((H.degree i : ℝ))⁻¹
          * (μ ^ 4 * ∑ j ∈ H.neighborFinset i, (f j - rowAvg H f i) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hdi0

end Eigen

end Mode

end Label

end Fixed

end UpperMatching
