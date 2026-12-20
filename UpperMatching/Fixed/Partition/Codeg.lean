import UpperMatching.Fixed.Statements

/-!
# Lemma 6.5, combinatorial half: common-neighbour counts (`proof.md` 745–753)

For a graph `G` on a finite vertex set, all of whose vertices have `d` neighbours (`Reg G d`),
`codeg G u v` is the number of common neighbours of `u` and `v`.

* `sum_codeg`: `∑_v codeg u v = d²`;
* `codeg_triangle`: `codeg u v + codeg v w ≤ d + codeg u w`;
* `trace_adjMatrix_pow_four`: `tr A⁴ = ∑_{u,v} (codeg u v)²`;
* `defect G d u = ∑_v codeg u v (d - codeg u v)`, the defect of the vertex `u`;
  `defect_eq_nbr`: it is also `∑_{x,y ∈ N(u)} (d - codeg x y)`;
* `sum_defect_le`: if `tr A⁴ ≥ 2 r d⁴ - C d³` on `2dr` vertices then the total defect is at most
  `K d³` for every natural number `K ≥ C`.

Everything is a finite double count.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Partition

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The neighbours of `u`, as a finite set. -/
noncomputable def nbr (u : V) : Finset V := univ.filter fun w => G.Adj u w

/-- The number of common neighbours of `u` and `v`. -/
noncomputable def codeg (u v : V) : ℕ := (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card

/-- Every vertex has exactly `d` neighbours. -/
def Reg (d : ℕ) : Prop := ∀ v, (nbr G v).card = d

/-- The defect of a vertex: `∑_v c(u,v) (d - c(u,v))` for the codegrees `c`. -/
noncomputable def defect (d : ℕ) (u : V) : ℕ := ∑ v, codeg G u v * (d - codeg G u v)

variable {G} {d : ℕ}

lemma mem_nbr {u w : V} : w ∈ nbr G u ↔ G.Adj u w := by simp [nbr]

lemma codeg_eq_card_filter_nbr (u v : V) :
    codeg G u v = ((nbr G u).filter fun w => G.Adj v w).card := by
  rw [codeg, nbr, Finset.filter_filter]

lemma codeg_comm (u v : V) : codeg G u v = codeg G v u := by
  unfold codeg
  congr 1
  ext w
  simp [and_comm]

lemma codeg_le (h : Reg G d) (u v : V) : codeg G u v ≤ d := by
  rw [← h u, codeg_eq_card_filter_nbr]
  exact Finset.card_filter_le _ _

lemma codeg_self (h : Reg G d) (u : V) : codeg G u u = d := by
  rw [← h u]
  unfold codeg nbr
  congr 1
  ext w
  simp

lemma codeg_eq_sum (x y : V) :
    codeg G x y = ∑ z, (if G.Adj x z then 1 else 0) * (if G.Adj y z then 1 else 0) := by
  rw [codeg, Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h1 : G.Adj x z <;> by_cases h2 : G.Adj y z <;> simp [h1, h2]

lemma sum_nbr_ind (u z : V) :
    ∑ x ∈ nbr G u, (if G.Adj x z then 1 else 0) = codeg G u z := by
  rw [codeg_eq_card_filter_nbr, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm x z]

/-- `∑_v |N(u) ∩ N(v)| = d²`. -/
lemma sum_codeg (h : Reg G d) (u : V) : ∑ v, codeg G u v = d * d := by
  have h1 : ∀ v, codeg G u v = ∑ z ∈ nbr G u, (if G.Adj z v then 1 else 0) := by
    intro v
    rw [sum_nbr_ind]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ z, ∑ v, (if G.Adj z v then 1 else 0) = d := by
    intro z
    rw [← Finset.card_filter]
    exact h z
  simp_rw [h2]
  rw [Finset.sum_const, h u, smul_eq_mul]

/-- Inclusion–exclusion inside `N(v)`. -/
lemma codeg_triangle (h : Reg G d) (u v w : V) :
    codeg G u v + codeg G v w ≤ d + codeg G u w := by
  have h1 := Finset.card_union_add_card_inter
    (univ.filter fun z => G.Adj u z ∧ G.Adj v z) (univ.filter fun z => G.Adj v z ∧ G.Adj w z)
  have h2 : ((univ.filter fun z => G.Adj u z ∧ G.Adj v z) ∪
      (univ.filter fun z => G.Adj v z ∧ G.Adj w z)).card ≤ d := by
    rw [← h v]
    refine Finset.card_le_card fun z hz => ?_
    rw [mem_nbr]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with hz | hz
    · exact hz.2
    · exact hz.1
  have h3 : ((univ.filter fun z => G.Adj u z ∧ G.Adj v z) ∩
      (univ.filter fun z => G.Adj v z ∧ G.Adj w z)).card ≤ codeg G u w := by
    refine Finset.card_le_card fun z hz => ?_
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.1, hz.2.2⟩
  unfold codeg at h3 ⊢
  omega

/-- The closed walks of length four: `tr A⁴ = ∑_{u,v} |N(u) ∩ N(v)|²`. -/
lemma trace_adjMatrix_pow_four [DecidableEq V] [DecidableRel G.Adj] :
    Matrix.trace (G.adjMatrix ℝ ^ 4) = ∑ u, ∑ v, ((codeg G u v : ℝ)) ^ 2 := by
  have hsq : ∀ u v, (G.adjMatrix ℝ * G.adjMatrix ℝ) u v = (codeg G u v : ℝ) := by
    intro u v
    rw [Matrix.mul_apply, codeg, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj w v <;> simp [h1, h2, G.adj_comm v w]
  have h4 : G.adjMatrix ℝ ^ 4 = (G.adjMatrix ℝ * G.adjMatrix ℝ) * (G.adjMatrix ℝ * G.adjMatrix ℝ) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  rw [h4, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hsq, hsq, codeg_comm v u, sq]

lemma defect_add_sq (h : Reg G d) (u : V) :
    defect G d u + ∑ v, codeg G u v ^ 2 = d ^ 3 := by
  unfold defect
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ v, codeg G u v * (d - codeg G u v) + codeg G u v ^ 2 = d * codeg G u v := by
    intro v
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (codeg_le h u v)
    rw [he, Nat.add_sub_cancel_left]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_codeg h u]
  ring

/-- Both sides count the triples `(x, y, z)` with `x, y ∈ N(u) ∩ N(z)`. -/
lemma sum_nbr_nbr_codeg (u : V) :
    ∑ x ∈ nbr G u, ∑ y ∈ nbr G u, codeg G x y = ∑ z, codeg G u z ^ 2 := by
  simp_rw [codeg_eq_sum (G := G)]
  have h1 : ∀ x ∈ nbr G u, ∑ y ∈ nbr G u,
      ∑ z, (if G.Adj x z then 1 else 0) * (if G.Adj y z then 1 else 0)
      = ∑ z, ∑ y ∈ nbr G u, (if G.Adj x z then 1 else 0) * (if G.Adj y z then 1 else 0) :=
    fun x _ => Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul_sum, sum_nbr_ind, ← codeg_eq_sum, sq]

/-- The defect of `u` through the pairs of neighbours of `u`. -/
lemma defect_eq_nbr (h : Reg G d) (u : V) :
    defect G d u = ∑ x ∈ nbr G u, ∑ y ∈ nbr G u, (d - codeg G x y) := by
  have h1 := defect_add_sq h u
  have h2 : (∑ x ∈ nbr G u, ∑ y ∈ nbr G u, (d - codeg G x y))
      + ∑ x ∈ nbr G u, ∑ y ∈ nbr G u, codeg G x y = d ^ 3 := by
    rw [← Finset.sum_add_distrib]
    have h3 : ∀ x ∈ nbr G u, (∑ y ∈ nbr G u, (d - codeg G x y)) + ∑ y ∈ nbr G u, codeg G x y
        = d * d := by
      intro x _
      rw [← Finset.sum_add_distrib]
      have h4 : ∀ y ∈ nbr G u, d - codeg G x y + codeg G x y = d :=
        fun y _ => Nat.sub_add_cancel (codeg_le h x y)
      rw [Finset.sum_congr rfl h4, Finset.sum_const, h u, smul_eq_mul]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, h u, smul_eq_mul]
    ring
  rw [sum_nbr_nbr_codeg] at h2
  omega

/-- From the fourth trace to the total defect. -/
lemma sum_defect_le (h : Reg G d) {r : ℕ} (hV : Fintype.card V = 2 * d * r) {C : ℝ} {K : ℕ}
    (hCK : C ≤ K)
    (htr : 2 * (r : ℝ) * (d : ℝ) ^ 4 - C * (d : ℝ) ^ 3 ≤ ∑ u, ∑ v, ((codeg G u v : ℝ)) ^ 2) :
    ∑ u, defect G d u ≤ K * d ^ 3 := by
  have h1 : ∑ u, defect G d u + ∑ u, ∑ v, codeg G u v ^ 2 = 2 * d * r * d ^ 3 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ => defect_add_sq h u,
      Finset.sum_const, Finset.card_univ, hV, smul_eq_mul]
  have h2 : ((∑ u, defect G d u : ℕ) : ℝ) + ∑ u, ∑ v, ((codeg G u v : ℝ)) ^ 2
      = 2 * (r : ℝ) * (d : ℝ) ^ 4 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h1
    push_cast at this ⊢
    rw [this]
    ring
  have h3 : (C : ℝ) * (d : ℝ) ^ 3 ≤ (K : ℝ) * (d : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hCK (by positivity)
  have h4 : ((∑ u, defect G d u : ℕ) : ℝ) ≤ ((K * d ^ 3 : ℕ) : ℝ) := by
    push_cast
    push_cast at h2
    linarith
  exact_mod_cast h4

end Partition

end Fixed

end UpperMatching
