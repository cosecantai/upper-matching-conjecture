import UpperMatching.Fixed.Statements

/-!
# The vacancy coefficients are strictly largest at charge zero

`proof.md`, line 835: "the bracketed leading integral `⟨T(z)(1 - Re z^q)⟩` has a strictly
positive minimum over these finitely many charges".  Here `⟨T z^{-w}⟩ = tcoef r L w` is the
number of words of length `2L` in the `2r` classes with total charge `w`, divided by `(2L)!`.

We prove `tcoef r L w + 1/(2L)! ≤ tcoef r L 0` for every `w ≠ 0` without integrals: a word of
length `2L` is a pair of words of length `L`, so with `n(u)` the number of words of length `L`
and charge `u` (symmetric under `u ↦ -u`),
`N(w) = ∑_u n(u) n(u + w)`, `N(0) = ∑_u n(u)²`, and
`2 N(0) - 2 N(w) ≥ ∑_u (n(u) - n(u + w))² ≥ 1`, the last because some `u` with `n(u) ≥ 1` has
`n(u + w) = 0` (an extreme point of the support in a coordinate where `w` is not zero).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace FirstScale

variable {r : ℕ}

/-- The total charge of a word. -/
def wsum {n : ℕ} (f : Fin n → Fin r × Bool) : Fin r → ℤ := ∑ i, charge (f i)

/-- The number of words of length `n` with total charge `w`. -/
noncomputable def wcount (r n : ℕ) (w : Fin r → ℤ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin r × Bool => wsum f = w).card

lemma tcoef_eq_wcount (r L : ℕ) (w : Fin r → ℤ) :
    tcoef r L w = (wcount r (2 * L) w : ℝ) / ((2 * L).factorial : ℝ) := rfl

lemma charge_partner (x : Fin r × Bool) : charge (partner x) = - charge x := by
  rcases x with ⟨i, b⟩
  funext j
  cases b <;> simp [charge, partner] <;> split_ifs <;> simp

lemma wsum_partner {n : ℕ} (f : Fin n → Fin r × Bool) :
    wsum (fun i => partner (f i)) = - wsum f := by
  simp [wsum, charge_partner]

/-- Exchanging the two sides of every pair reverses the charge. -/
lemma wcount_neg (n : ℕ) (w : Fin r → ℤ) : wcount r n (-w) = wcount r n w := by
  unfold wcount
  refine Finset.card_nbij' (fun f i => partner (f i)) (fun f i => partner (f i)) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    rw [wsum_partner, hf, neg_neg]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    rw [wsum_partner, hf]
  · intro f _
    funext i
    exact partner_involutive (f i)
  · intro f _
    funext i
    exact partner_involutive (f i)

lemma wsum_append {m n : ℕ} (f : Fin m → Fin r × Bool) (g : Fin n → Fin r × Bool) :
    wsum (Fin.append f g) = wsum f + wsum g := by
  simp [wsum, Fin.sum_univ_add]

/-- A word of length `m + n` is a word of length `m` followed by a word of length `n`. -/
lemma wcount_add (m n : ℕ) (w : Fin r → ℤ) :
    wcount r (m + n) w = ∑ g : Fin n → Fin r × Bool, wcount r m (w - wsum g) := by
  unfold wcount
  simp only [Finset.card_filter]
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
  rw [show (Fin.appendEquiv m n) (f, g) = Fin.append f g from rfl, wsum_append]
  simp only [eq_sub_iff_add_eq]

lemma wcount_eq_zero {n : ℕ} {w : Fin r → ℤ} (h : ∀ f : Fin n → Fin r × Bool, wsum f ≠ w) :
    wcount r n w = 0 := by
  unfold wcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun f _ => h f

lemma wcount_pos {n : ℕ} (f : Fin n → Fin r × Bool) : 0 < wcount r n (wsum f) := by
  unfold wcount
  rw [Finset.card_pos]
  exact ⟨f, by simp⟩

lemma abs_charge_le (x : Fin r × Bool) (j : Fin r) : |charge x j| ≤ 1 := by
  unfold charge
  split_ifs <;> simp

lemma abs_wsum_le {n : ℕ} (f : Fin n → Fin r × Bool) (j : Fin r) : |wsum f j| ≤ n := by
  unfold wsum
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_charge_le (f i) j).trans ?_
  simp

/-- An extreme word: no word has its charge shifted by `w ≠ 0`. -/
lemma exists_extreme (n : ℕ) {w : Fin r → ℤ} (hw : w ≠ 0) :
    ∃ f₀ : Fin n → Fin r × Bool, wcount r n (wsum f₀ + w) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    exact hw (funext fun j => not_not.mp fun hj => hcon ⟨j, hj⟩)
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · refine ⟨fun _ => (j, false), wcount_eq_zero fun f hf => ?_⟩
    have h1 := abs_wsum_le f j
    have h2 : wsum (fun _ : Fin n => ((j, false) : Fin r × Bool)) j = -(n : ℤ) := by
      simp [wsum, charge]
    have h3 := congrFun hf j
    rw [Pi.add_apply, h2] at h3
    have := neg_le_of_abs_le h1
    omega
  · refine ⟨fun _ => (j, true), wcount_eq_zero fun f hf => ?_⟩
    have h1 := abs_wsum_le f j
    have h2 : wsum (fun _ : Fin n => ((j, true) : Fin r × Bool)) j = (n : ℤ) := by
      simp [wsum, charge]
    have h3 := congrFun hf j
    rw [Pi.add_apply, h2] at h3
    have := le_of_abs_le h1
    omega

/-- `∑_u n(u) n(u + w) < ∑_u n(u)²` for `w ≠ 0`, written with sums over words. -/
lemma sum_shift_lt (n : ℕ) {w : Fin r → ℤ} (hw : w ≠ 0) :
    ∑ g : Fin n → Fin r × Bool, wcount r n (wsum g + w)
      < ∑ g : Fin n → Fin r × Bool, wcount r n (wsum g) := by
  set I : Finset (Fin r → ℤ) := (Finset.univ : Finset (Fin n → Fin r × Bool)).image wsum with hI
  have key : ∀ v : Fin r → ℤ,
      ∑ g : Fin n → Fin r × Bool, wcount r n (wsum g + v)
        = ∑ u ∈ I, wcount r n u * wcount r n (u + v) := by
    intro v
    rw [Finset.sum_comp (fun u => wcount r n (u + v)) wsum]
    exact Finset.sum_congr rfl fun u _ => by rw [smul_eq_mul]; rfl
  have hzero : ∀ u, u ∉ I → wcount r n u = 0 := by
    intro u hu
    refine wcount_eq_zero fun f hf => hu ?_
    rw [hI, Finset.mem_image]
    exact ⟨f, Finset.mem_univ _, hf⟩
  -- the shifted sum of squares is at most the sum of squares
  have hshift : ∑ u ∈ I, wcount r n (u + w) ^ 2 ≤ ∑ u ∈ I, wcount r n u ^ 2 := by
    have h1 : ∑ u ∈ I, wcount r n (u + w) ^ 2
        = ∑ v ∈ I.image (fun u => u + w), wcount r n v ^ 2 := by
      refine (Finset.sum_image (s := I) (g := fun u => u + w)
        (f := fun v => wcount r n v ^ 2) ?_).symm
      intro a _ b _ hab
      exact add_right_cancel hab
    rw [h1]
    refine Finset.sum_le_sum_of_ne_zero fun v _ hv => ?_
    by_contra hvI
    exact hv (by rw [hzero v hvI]; simp)
  -- one term of the sum of squared differences is at least one
  obtain ⟨f₀, hf₀⟩ := exists_extreme n hw
  have hpos : (1 : ℤ) ≤ ∑ u ∈ I, ((wcount r n u : ℤ) - wcount r n (u + w)) ^ 2 := by
    have hmem : wsum f₀ ∈ I := by
      rw [hI, Finset.mem_image]
      exact ⟨f₀, Finset.mem_univ _, rfl⟩
    have h1 : ((wcount r n (wsum f₀) : ℤ) - wcount r n (wsum f₀ + w)) ^ 2
        ≤ ∑ u ∈ I, ((wcount r n u : ℤ) - wcount r n (u + w)) ^ 2 :=
      Finset.single_le_sum (f := fun u => ((wcount r n u : ℤ) - wcount r n (u + w)) ^ 2)
        (fun u _ => sq_nonneg _) hmem
    refine le_trans ?_ h1
    rw [hf₀]
    have h2 : (1 : ℤ) ≤ wcount r n (wsum f₀) := by exact_mod_cast wcount_pos f₀
    simp only [Nat.cast_zero, sub_zero]
    nlinarith
  have hid : ∑ u ∈ I, (2 * ((wcount r n u : ℤ) * wcount r n (u + w))
        + ((wcount r n u : ℤ) - wcount r n (u + w)) ^ 2)
      = ∑ u ∈ I, ((wcount r n u : ℤ) ^ 2 + (wcount r n (u + w) : ℤ) ^ 2) :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hid
  have hsq : ∑ g : Fin n → Fin r × Bool, wcount r n (wsum g) = ∑ u ∈ I, wcount r n u ^ 2 := by
    have := key 0
    simp only [add_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [key w, hsq]
  have hshift' : ∑ u ∈ I, (wcount r n (u + w) : ℤ) ^ 2 ≤ ∑ u ∈ I, (wcount r n u : ℤ) ^ 2 := by
    exact_mod_cast hshift
  have hfin : ∑ u ∈ I, ((wcount r n u : ℤ) * wcount r n (u + w))
      < ∑ u ∈ I, (wcount r n u : ℤ) ^ 2 := by linarith
  exact_mod_cast hfin

/-- The number of words of even length with total charge `w ≠ 0` is smaller than the number of
words with total charge zero. -/
lemma wcount_lt (L : ℕ) {w : Fin r → ℤ} (hw : w ≠ 0) :
    wcount r (2 * L) w < wcount r (2 * L) 0 := by
  rw [two_mul, wcount_add, wcount_add]
  have h1 : ∀ g : Fin L → Fin r × Bool, wcount r L (w - wsum g) = wcount r L (wsum g + -w) := by
    intro g
    rw [← wcount_neg]
    congr 1
    abel
  have h2 : ∀ g : Fin L → Fin r × Bool, wcount r L (0 - wsum g) = wcount r L (wsum g) := by
    intro g
    rw [zero_sub, wcount_neg]
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_congr rfl fun g _ => h2 g]
  exact sum_shift_lt L (neg_ne_zero.mpr hw)

/-- `⟨T z^{-w}⟩ ≤ ⟨T⟩ - 1/(2L)!` for every nonzero charge `w`. -/
theorem tcoef_add_le (r L : ℕ) {w : Fin r → ℤ} (hw : w ≠ 0) :
    tcoef r L w + 1 / ((2 * L).factorial : ℝ) ≤ tcoef r L 0 := by
  rw [tcoef_eq_wcount, tcoef_eq_wcount, ← add_div]
  have h : (wcount r (2 * L) w : ℝ) + 1 ≤ wcount r (2 * L) 0 := by
    exact_mod_cast wcount_lt L hw
  exact div_le_div_of_nonneg_right h (by positivity)

end FirstScale

end Fixed

end UpperMatching
