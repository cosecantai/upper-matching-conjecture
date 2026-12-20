import UpperMatching.Interior.Statements
import UpperMatching.Interior.Tree.Low

/-!
# Lemma 4.4: the rooted-tree expansion (`proof.md`, lines 336–350)

`treeExpansion : TreeExpansion`.  With `ℓ_j = j [z^j] (log F_H - log F_G)`:
`ℓ_1 = ℓ_2 = 0`, `ℓ_3 = 3T`, `|ℓ_4 - U/2| ≤ C₀ d T`,
`|ℓ_j| ≤ C₀ B^j (T d^{j-3} + U d^{j-4})` for `j ≥ 5`, and `|j [z^j] log F| ≤ B^j N d^j` for both
graphs, with `C₀ = 200000` and `B = 128`.

The proof combines
* `Tree.logDerivCoeff_matchPoly` (`Tree/Count.lean`): `j [z^j] log F_A` is `(-1)^{j-1}/2` times
  the number `∑_v tl j v []` of path-injective maps of plane rooted trees with `j` edges;
* `Tree.natAbs_D_le`, `Tree.natAbs_D_sub_le` (`Tree/Compare.lean`): the difference between the
  tree counts and the model recursion `sm` is controlled by the discrepancies of the numbers of
  available children along paths;
* `Tree.PT_le` (`Tree/Paths.lean`): the discrepancies are counted by triangles and three-edge
  paths with nonadjacent ends;
* `Tree.sgnSum_two_sum`, `Tree.sgnSum_three_sum`, `Tree.Tri_eq`, `Tree.Ups_eq`,
  `Tree.Tri_blockGraph`, `Tree.Ups_blockGraph` (`Tree/Low.lean`).

The benchmark `r · K_{d,d}` is treated as a `d`-regular graph without triangles and without
three-edge paths with nonadjacent ends: its tree counts are then exactly the model counts.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Tree

section General

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The total difference between the tree counts and the model counts. -/
noncomputable def DS (G : SimpleGraph V) (d j : ℕ) : ℤ := ∑ v, D G d j v []

lemma DS_eq (j : ℕ) :
    DS G d j = ((∑ v, tl G j v [] : ℕ) : ℤ) - (Fintype.card V : ℤ) * (sm d j 0 : ℤ) := by
  simp [DS, D, Finset.sum_sub_distrib, Finset.card_univ]

lemma abs_cast_le {z : ℤ} {K : ℕ} (h : z.natAbs ≤ K) : |(z : ℝ)| ≤ (K : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The crude bound of `proof.md`, line 341. -/
lemma abs_logDerivCoeff_le (hd : ∀ v, (nbr G v).card ≤ d) (j : ℕ) (hj : 1 ≤ j) :
    |((logDerivCoeff (matchPoly G Finset.univ) j : ℚ) : ℝ)|
      ≤ 4 ^ j * (d : ℝ) ^ j * (Fintype.card V : ℝ) / 2 := by
  rw [logDerivCoeff_matchPoly j hj]
  push_cast
  rw [abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two]
  have h1 : (0 : ℝ) ≤ ∑ v : V, (tl G j v [] : ℝ) := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  rw [abs_of_nonneg h1]
  have h2 : ∑ v : V, (tl G j v [] : ℝ) ≤ 4 ^ j * (d : ℝ) ^ j * (Fintype.card V : ℝ) := by
    calc ∑ v : V, (tl G j v [] : ℝ) ≤ ∑ _v : V, (4 : ℝ) ^ j * (d : ℝ) ^ j :=
          Finset.sum_le_sum fun v _ => by exact_mod_cast tl_le_four_pow hd j v []
      _ = 4 ^ j * (d : ℝ) ^ j * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

variable (hreg : ∀ v, (nbr G v).card = d)
include hreg

lemma natAbs_DS_le (j : ℕ) : (DS G d j).natAbs ≤ 16 ^ j * PT G d j := by
  have hd : ∀ v, (nbr G v).card ≤ d := fun v => (hreg v).le
  calc (DS G d j).natAbs ≤ ∑ v, (D G d j v []).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ v, 16 ^ j * psi G d j v [] := Finset.sum_le_sum fun v _ => natAbs_D_le hd j v []
    _ = 16 ^ j * PT G d j := by rw [PT, Finset.mul_sum]

lemma natAbs_DS_sub_le (j : ℕ) :
    (DS G d (j + 1) - ∑ v, sgnSum G d j v []).natAbs ≤ 16 ^ (j + 1) * (d * PT G d j) := by
  have hd : ∀ v, (nbr G v).card ≤ d := fun v => (hreg v).le
  rw [DS, ← Finset.sum_sub_distrib]
  calc (∑ v, (D G d (j + 1) v [] - sgnSum G d j v [])).natAbs
      ≤ ∑ v, (D G d (j + 1) v [] - sgnSum G d j v []).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ v, 16 ^ (j + 1) * (d * psi G d j v []) :=
        Finset.sum_le_sum fun v _ => natAbs_D_sub_le hd j v []
    _ = 16 ^ (j + 1) * (d * PT G d j) := by rw [PT]; simp only [Finset.mul_sum]

lemma PT_eq_zero (hT : Tri G = 0) (hU : Ups G = 0) (j : ℕ) : PT G d j = 0 := by
  rcases Nat.lt_or_ge j 3 with h | h
  · exact PT_small hreg j (by omega)
  · rcases Nat.lt_or_ge j 4 with h4 | h4
    · have : j = 3 := by omega
      subst this
      have := PT_three hreg
      rw [hT] at this
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
      have := PT_le hreg m
      rw [hT, hU] at this
      simpa using this

/-- Without triangles and three-edge paths with nonadjacent ends the tree counts are the model
counts. -/
lemma DS_eq_zero (hT : Tri G = 0) (hU : Ups G = 0) (j : ℕ) : DS G d j = 0 := by
  have := natAbs_DS_le hreg j
  rw [PT_eq_zero hreg hT hU] at this
  simpa using this

lemma DS_small (j : ℕ) (hj : j ≤ 2) : DS G d j = 0 := by
  have := natAbs_DS_le hreg j
  rw [PT_small hreg j hj] at this
  simpa using this

lemma DS_three : DS G d 3 = -(Tri G : ℤ) := by
  have h := natAbs_DS_sub_le hreg 2
  rw [PT_small hreg 2 le_rfl, sgnSum_two_sum hreg] at h
  simp only [mul_zero, Nat.le_zero, Int.natAbs_eq_zero] at h
  linarith

lemma DS_four : (DS G d 4 - (Ups G : ℤ)).natAbs ≤ (16 ^ 4 + 1) * (d * Tri G) := by
  obtain ⟨R, hR, hS⟩ := sgnSum_three_sum hreg
  have h : (DS G d 4 - ∑ v, sgnSum G d 3 v []).natAbs ≤ 16 ^ 4 * (d * PT G d 3) :=
    natAbs_DS_sub_le hreg 3
  rw [hS] at h
  have h3 : d * PT G d 3 ≤ d * Tri G := Nat.mul_le_mul_left _ (PT_three hreg)
  generalize d * PT G d 3 = P at h h3
  generalize d * Tri G = X at hR h3 ⊢
  omega

lemma DS_large (m : ℕ) :
    (DS G d (m + 4)).natAbs ≤ 128 ^ (m + 4) * (d ^ (m + 1) * Tri G + d ^ m * Ups G) := by
  have h1 := natAbs_DS_le hreg (m + 4)
  have h2 := PT_le hreg m
  have h3 : (m + 2) ^ 3 ≤ 8 ^ (m + 4) := by
    have : m + 2 ≤ 2 ^ (m + 4) :=
      (Nat.lt_two_pow_self (n := m + 2)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc (m + 2) ^ 3 ≤ (2 ^ (m + 4)) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 ^ (m + 4) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : (m + 2) ^ 2 ≤ (m + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (DS G d (m + 4)).natAbs ≤ 16 ^ (m + 4) * PT G d (m + 4) := h1
    _ ≤ 16 ^ (m + 4)
          * ((m + 2) ^ 2 * d ^ (m + 1) * Tri G + (m + 2) ^ 3 * d ^ m * Ups G) :=
        Nat.mul_le_mul_left _ h2
    _ ≤ 16 ^ (m + 4) * (8 ^ (m + 4) * (d ^ (m + 1) * Tri G + d ^ m * Ups G)) := by
        refine Nat.mul_le_mul_left _ ?_
        calc (m + 2) ^ 2 * d ^ (m + 1) * Tri G + (m + 2) ^ 3 * d ^ m * Ups G
            = (m + 2) ^ 2 * (d ^ (m + 1) * Tri G) + (m + 2) ^ 3 * (d ^ m * Ups G) := by ring
          _ ≤ 8 ^ (m + 4) * (d ^ (m + 1) * Tri G) + 8 ^ (m + 4) * (d ^ m * Ups G) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (h4.trans h3)) (Nat.mul_le_mul_right _ h3)
          _ = 8 ^ (m + 4) * (d ^ (m + 1) * Tri G + d ^ m * Ups G) := by ring
    _ = 128 ^ (m + 4) * (d ^ (m + 1) * Tri G + d ^ m * Ups G) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

end General

/-! ### The two graphs of an instance -/

lemma card_nbr_inst (Γ : Inst) (v : Γ.V) : (nbr Γ.G v).card = Γ.d :=
  OneBlock.card_nb_of_regular Γ.G Γ.hreg v

lemma card_nbr_block (d r : ℕ) (v : Fin r × (Fin d ⊕ Fin d)) :
    (nbr (blockGraph d r) v).card = d :=
  OneBlock.card_nb_of_regular (blockGraph d r) (blockGraph_isRegular d r) v

/-- The tree counts of the benchmark are the model counts. -/
lemma sum_tl_block (d r j : ℕ) :
    ∑ v, tl (blockGraph d r) j v [] = 2 * d * r * sm d j 0 := by
  have h := DS_eq_zero (card_nbr_block d r) (Tri_blockGraph d r) (Ups_blockGraph d r) j
  rw [DS_eq, card_blockGraph_vertices] at h
  have h' : ((∑ v, tl (blockGraph d r) j v [] : ℕ) : ℤ) = ((2 * d * r * sm d j 0 : ℕ) : ℤ) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast h'

lemma logDerivCoeff_block (d r j : ℕ) (hj : 1 ≤ j) :
    logDerivCoeff (blockPoly d ^ r) j
      = -((-1) ^ j * ((2 * d * r * sm d j 0 : ℕ) : ℚ)) / 2 := by
  rw [← matchPoly_blockGraph, logDerivCoeff_matchPoly j hj, ← sum_tl_block]
  push_cast
  rfl

/-- `ℓ_j` through the total difference from the model. -/
lemma ell_eq (Γ : Inst) (j : ℕ) (hj : 1 ≤ j) :
    Γ.ell j = (-1) ^ j * ((DS Γ.G Γ.d j : ℤ) : ℚ) / 2 := by
  unfold Inst.ell
  rw [logDerivCoeff_block _ _ j hj, logDerivCoeff_matchPoly j hj, DS_eq, Γ.hV]
  push_cast
  ring

end Tree

/-- **The rooted-tree expansion of Lemma 4.4** (`proof.md`, lines 336–350). -/
theorem treeExpansion : TreeExpansion := by
  refine ⟨200000, 128, by norm_num, by norm_num, fun Γ => ?_⟩
  have hreg := Tree.card_nbr_inst Γ
  have hT : Tree.Tri Γ.G = 6 * Γ.T := Tree.Tri_eq Γ.G
  have hU : Tree.Ups Γ.G = Γ.U := Tree.Ups_eq Γ.G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Tree.ell_eq Γ 1 le_rfl, Tree.DS_small hreg 1 (by norm_num)]
    simp
  · rw [Tree.ell_eq Γ 2 (by norm_num), Tree.DS_small hreg 2 le_rfl]
    simp
  · rw [Tree.ell_eq Γ 3 (by norm_num), Tree.DS_three hreg, hT]
    push_cast
    ring
  · have h := Tree.DS_four hreg
    rw [hT, hU] at h
    have h' := Tree.abs_cast_le h
    rw [Tree.ell_eq Γ 4 (by norm_num)]
    push_cast at h' ⊢
    have e : (-1 : ℝ) ^ 4 * (Tree.DS Γ.G Γ.d 4 : ℝ) / 2 - (Γ.U : ℝ) / 2
        = ((Tree.DS Γ.G Γ.d 4 : ℝ) - (Γ.U : ℝ)) / 2 := by ring
    rw [e, abs_div, abs_two]
    have hnn : (0 : ℝ) ≤ (Γ.d : ℝ) * (Γ.T : ℝ) := by positivity
    linarith
  · intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
    have h := Tree.DS_large hreg m
    rw [hT, hU] at h
    have h' := Tree.abs_cast_le h
    rw [Tree.ell_eq Γ (m + 4) (by omega)]
    have e1 : m + 4 - 3 = m + 1 := by omega
    have e2 : m + 4 - 4 = m := by omega
    rw [e1, e2]
    push_cast at h' ⊢
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two]
    have hp : (0 : ℝ) ≤ (128 : ℝ) ^ (m + 4) := by positivity
    have hA : (0 : ℝ) ≤ (Γ.T : ℝ) * (Γ.d : ℝ) ^ (m + 1) := by positivity
    have hB : (0 : ℝ) ≤ (Γ.U : ℝ) * (Γ.d : ℝ) ^ m := by positivity
    have hC := mul_nonneg hp hA
    have hD := mul_nonneg hp hB
    nlinarith
  · intro j hj
    have h4 : (4 : ℝ) ^ j ≤ 128 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hdn : (0 : ℝ) ≤ (Γ.N : ℝ) * (Γ.d : ℝ) ^ j := by positivity
    constructor
    · have h := Tree.abs_logDerivCoeff_le (fun v => (hreg v).le) j hj
      rw [Γ.hV] at h
      have e : (4 : ℝ) ^ j * (Γ.d : ℝ) ^ j * ((2 * Γ.d * Γ.r : ℕ) : ℝ) / 2
          = 4 ^ j * ((Γ.N : ℝ) * (Γ.d : ℝ) ^ j) := by
        unfold Inst.N
        push_cast
        ring
      rw [e] at h
      nlinarith
    · have h := Tree.abs_logDerivCoeff_le
        (fun v => (Tree.card_nbr_block Γ.d Γ.r v).le) j hj
      rw [matchPoly_blockGraph, card_blockGraph_vertices] at h
      have e : (4 : ℝ) ^ j * (Γ.d : ℝ) ^ j * ((2 * Γ.d * Γ.r : ℕ) : ℝ) / 2
          = 4 ^ j * ((Γ.N : ℝ) * (Γ.d : ℝ) ^ j) := by
        unfold Inst.N
        push_cast
        ring
      rw [e] at h
      nlinarith

end UpperMatching
