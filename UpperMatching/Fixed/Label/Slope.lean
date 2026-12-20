import UpperMatching.Fixed.Label.Setup

/-!
# Section 6.3 (Lemma 6.4): most witnesses have a large slope

`proof.md` 704–709.  For `w_{ij} = (a_i - b_j)² ≤ 4` and `S(σ) = ∑_i w_{i σ(i)}`, at most half of
the permutations in `Ω` have `S(σ) < y / 2`, where `y = ∑_{ij} P_{ij} w_{ij}`, as soon as
`y > 768 (B + log 2)` (`two_mul_card_small_lt`).  Otherwise the permutations of small slope form a
subfamily of density at least one half, with gap at most `B + log 2`, and the marginal bound
(D.2) for this subfamily contradicts `∑ M'_{ij} w_{ij} < y / 2` by the Cauchy–Schwarz inequality
(`marg_cs`).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label

section Slope

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

lemma margM_nonneg (Ω : Finset (Equiv.Perm W)) (i j : W) : 0 ≤ margM Ω i j := by
  unfold margM
  positivity

lemma margP_nonneg (i j : W) : 0 ≤ margP H i j := by
  unfold margP
  split_ifs
  · positivity
  · exact le_rfl

/-- `∑_{ij} M_{ij} w_{ij}` is the average of `∑_i w_{i σ(i)}` over `Ω`. -/
lemma sum_margM_mul (Ω : Finset (Equiv.Perm W)) (w : W → W → ℝ) :
    ∑ i, ∑ j, margM Ω i j * w i j = ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, ∑ i, w i (σ i) := by
  rw [Finset.sum_comm (s := Ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold margM
  have h1 : ∀ j, ((Ω.filter fun σ => σ i = j).card : ℝ) / (Ω.card : ℝ) * w i j
      = ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, if σ i = j then w i j else 0 := by
    intro j
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sum_margP_mul (w : W → W → ℝ) :
    ∑ i, ∑ j, margP H i j * w i j
      = ∑ i, ((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, w i j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold margP
  rw [Finset.mul_sum, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Cauchy–Schwarz against the divergence of (D.2). -/
lemma marg_cs (Ω : Finset (Equiv.Perm W)) (w : W → W → ℝ) (hw0 : ∀ i j, 0 ≤ w i j)
    (hw4 : ∀ i j, w i j ≤ 4) :
    (∑ i, ∑ j, margP H i j * w i j - ∑ i, ∑ j, margM Ω i j * w i j) ^ 2
      ≤ (∑ i, ∑ j, (margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j))
        * (4 * (∑ i, ∑ j, margM Ω i j * w i j + ∑ i, ∑ j, margP H i j * w i j)) := by
  have e : ∀ F : W → W → ℝ, ∑ i, ∑ j, F i j = ∑ x : W × W, F x.1 x.2 :=
    fun F => (Fintype.sum_prod_type' F).symm
  rw [e (fun i j => margP H i j * w i j), e (fun i j => margM Ω i j * w i j),
    e (fun i j => (margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j)),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (W × W))
    (r := fun x => margP H x.1 x.2 * w x.1 x.2 - margM Ω x.1 x.2 * w x.1 x.2)
    (f := fun x => (margM Ω x.1 x.2 - margP H x.1 x.2) ^ 2
      / (margM Ω x.1 x.2 + margP H x.1 x.2))
    (g := fun x => (margM Ω x.1 x.2 + margP H x.1 x.2) * w x.1 x.2 ^ 2)
    (fun x _ => div_nonneg (sq_nonneg _)
      (add_nonneg (margM_nonneg Ω _ _) (margP_nonneg H _ _)))
    (fun x _ => mul_nonneg (add_nonneg (margM_nonneg Ω _ _) (margP_nonneg H _ _))
      (sq_nonneg _))
    (fun x _ => by
      have hm := margM_nonneg Ω x.1 x.2
      have hp := margP_nonneg H x.1 x.2
      rcases (add_nonneg hm hp).eq_or_lt with h0 | h0
      · have hm0 : margM Ω x.1 x.2 = 0 := by linarith
        have hp0 : margP H x.1 x.2 = 0 := by linarith
        simp [hm0, hp0]
      · refine le_of_eq ?_
        field_simp
        ring)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine Finset.sum_le_sum fun x _ => ?_
    have hm := margM_nonneg Ω x.1 x.2
    have hp := margP_nonneg H x.1 x.2
    have h1 : w x.1 x.2 ^ 2 ≤ 4 * w x.1 x.2 := by nlinarith [hw0 x.1 x.2, hw4 x.1 x.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg hm hp)
    linarith
  · exact Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _)
      (add_nonneg (margM_nonneg Ω _ _) (margP_nonneg H _ _))

/-- At most half of the witnesses have a slope below half of its mean under `P`. -/
theorem two_mul_card_small_lt {Ω : Finset (Equiv.Perm W)} (hne : Ω.Nonempty)
    (hΩ : Ω ⊆ suppPerms H) {B : ℝ} (hgap : gapB0 H Ω ≤ B)
    (hmb : ∀ Ω' : Finset (Equiv.Perm W), Ω'.Nonempty → Ω' ⊆ suppPerms H →
      ∑ i, ∑ j, (margM Ω' i j - margP H i j) ^ 2 / (margM Ω' i j + margP H i j)
        ≤ 32 * gapB0 H Ω')
    {a b : W → ℝ} (ha : ∀ i, |a i| ≤ 1) (hb : ∀ j, |b j| ≤ 1) {y : ℝ}
    (hy : y = ∑ i, ((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, (a i - b j) ^ 2)
    (hbig : 768 * (B + Real.log 2) < y) :
    2 * (Ω.filter fun σ => ∑ i, (a i - b (σ i)) ^ 2 < y / 2).card < Ω.card := by
  by_contra hcon
  rw [not_lt] at hcon
  set Ω' := Ω.filter fun σ => ∑ i, (a i - b (σ i)) ^ 2 < y / 2 with hΩ'
  have hsub : Ω' ⊆ Ω := Finset.filter_subset _ _
  have hcard0 : 0 < Ω.card := Finset.card_pos.2 hne
  have hcard' : 0 < Ω'.card := by omega
  have hne' : Ω'.Nonempty := Finset.card_pos.1 hcard'
  have hgap' : gapB0 H Ω' ≤ B + Real.log 2 := by
    unfold gapB0 at hgap ⊢
    have h1 : Real.log (Ω.card : ℝ) ≤ Real.log 2 + Real.log (Ω'.card : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by exact_mod_cast hcard0) (by exact_mod_cast hcon)
    linarith
  have hL := hmb Ω' hne' (hsub.trans hΩ)
  have hw0 : ∀ i j, 0 ≤ (a i - b j) ^ 2 := fun i j => sq_nonneg _
  have hw4 : ∀ i j, (a i - b j) ^ 2 ≤ 4 := by
    intro i j
    have h1 := abs_le.1 (ha i)
    have h2 := abs_le.1 (hb j)
    nlinarith
  have hcs := marg_cs H Ω' (fun i j => (a i - b j) ^ 2) hw0 hw4
  have hP : ∑ i, ∑ j, margP H i j * (a i - b j) ^ 2 = y := by
    rw [sum_margP_mul, hy]
  have hm0 : 0 ≤ ∑ i, ∑ j, margM Ω' i j * (a i - b j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (margM_nonneg Ω' i j) (hw0 i j)
  have hmlt : ∑ i, ∑ j, margM Ω' i j * (a i - b j) ^ 2 < y / 2 := by
    rw [sum_margM_mul Ω' (fun i j => (a i - b j) ^ 2)]
    have h1 : ∑ σ ∈ Ω', ∑ i, (a i - b (σ i)) ^ 2 < ∑ _σ ∈ Ω', y / 2 :=
      Finset.sum_lt_sum_of_nonempty hne' fun σ hσ => (Finset.mem_filter.1 hσ).2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    rw [inv_mul_lt_iff₀ (by positivity)]
    exact h1
  rw [hP] at hcs
  have hL0 : 0 ≤ ∑ i, ∑ j, (margM Ω' i j - margP H i j) ^ 2 / (margM Ω' i j + margP H i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _)
      (add_nonneg (margM_nonneg Ω' _ _) (margP_nonneg H _ _))
  have hG : ∑ i, ∑ j, (margM Ω' i j - margP H i j) ^ 2 / (margM Ω' i j + margP H i j)
      ≤ 32 * (B + Real.log 2) := hL.trans (by linarith)
  set m := ∑ i, ∑ j, margM Ω' i j * (a i - b j) ^ 2 with hm
  set L := ∑ i, ∑ j, (margM Ω' i j - margP H i j) ^ 2 / (margM Ω' i j + margP H i j) with hLdef
  have hy0 : 0 < y := by linarith
  have h1 : (y / 2) ^ 2 < (y - m) ^ 2 := by nlinarith
  have h2 : L * (4 * (m + y)) ≤ 32 * (B + Real.log 2) * (4 * (3 * y / 2)) :=
    mul_le_mul hG (by linarith) (by linarith) (by linarith)
  have h3 : 768 * (B + Real.log 2) * y < y * y := mul_lt_mul_of_pos_right hbig hy0
  nlinarith

end Slope

end Label

end Fixed

end UpperMatching
