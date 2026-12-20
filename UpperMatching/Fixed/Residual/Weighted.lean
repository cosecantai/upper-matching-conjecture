import UpperMatching.Fixed.Statements
import UpperMatching.Interior.NoDefect

/-!
# Residual counts (Lemma 6.6): weighted matching sums

For a real weight `x`, `wsum G S x = ∑_M x^{|M|}` over the matchings of `G` inside `S` is the value
at `x` of the matching polynomial of `G[S]`.

* `wsum_union`: multiplicativity over parts with no edges between them;
* `matchCountIn_mul_pow_le`: `m_n(G[S]) x^n ≤ wsum G S x` for `x ≥ 0`;
* `wsum_bip`: the weighted sum of a complete bipartite piece;
* `qPoly`, `matchPoly_clique`, `wsum_clique`: the matching polynomial of a clique on `a`
  vertices is `∑_j C(a, 2j) (2j-1)!! x^j`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Residual

section General

variable {V : Type*} (G : SimpleGraph V)

/-- The weighted matching sum `∑_M x^{|M|}` over the matchings of `G` inside `S`. -/
noncomputable def wsum (S : Finset V) (x : ℝ) : ℝ := ∑ M ∈ matchFam G S, x ^ M.card

lemma wsum_eq_aeval (S : Finset V) (x : ℝ) :
    wsum G S x = Polynomial.aeval x (matchPoly G S) := by
  simp [wsum, matchPoly, map_sum]

lemma wsum_nonneg (S : Finset V) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wsum G S x :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hx _

lemma one_le_wsum (S : Finset V) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ wsum G S x := by
  unfold wsum
  have h := Finset.single_le_sum (f := fun M : Finset (Sym2 V) => x ^ M.card)
    (fun M _ => pow_nonneg hx _) (empty_mem_matchFam (G := G) S)
  simpa using h

lemma wsum_empty (x : ℝ) : wsum G ∅ x = 1 := by
  rw [wsum_eq_aeval, matchPoly_empty]
  simp

/-- The weighted sum is multiplicative over parts with no edges between them. -/
lemma wsum_union {S S' : Finset V} (hdisj : Disjoint S S')
    (hno : ∀ a ∈ S, ∀ b ∈ S', ¬G.Adj a b) (x : ℝ) :
    wsum G (S ∪ S') x = wsum G S x * wsum G S' x := by
  rw [wsum_eq_aeval, wsum_eq_aeval, wsum_eq_aeval, matchPoly_union G hdisj hno, map_mul]

/-- One coefficient of a polynomial with nonnegative coefficients is at most its value. -/
lemma matchCountIn_mul_pow_le (S : Finset V) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (matchCountIn G S n : ℝ) * x ^ n ≤ wsum G S x := by
  unfold wsum matchCountIn
  have h1 : ∑ M ∈ (matchFam G S).filter (fun M => M.card = n), x ^ M.card
      ≤ ∑ M ∈ matchFam G S, x ^ M.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => pow_nonneg hx _
  have h2 : ∑ M ∈ (matchFam G S).filter (fun M => M.card = n), x ^ M.card
      = (((matchFam G S).filter fun M => M.card = n).card : ℝ) * x ^ n := by
    rw [Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [← h2]
  exact h1

/-- The weighted sum of a complete bipartite piece with independent sides. -/
lemma wsum_bip (A B : Finset V) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ¬G.Adj a a') (hB : ∀ b ∈ B, ∀ b' ∈ B, ¬G.Adj b b') (x : ℝ) :
    wsum G (A ∪ B) x
      = ∑ j ∈ Finset.range (A.card + 1),
          (A.card.choose j : ℝ) * (B.card.choose j : ℝ) * (j.factorial : ℝ) * x ^ j := by
  rw [wsum_eq_aeval, NoDefectAux.matchPoly_completeBipartite G A B hAB hA hB, kPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.aeval_C]

end General

/-! ### Cliques -/

/-- `(2j-1)!! = 1 · 3 ⋯ (2j-1)`, the number of perfect matchings of a clique on `2j` vertices. -/
def df : ℕ → ℕ
  | 0 => 1
  | (j + 1) => (2 * j + 1) * df j

@[simp] lemma df_zero : df 0 = 1 := rfl

lemma df_succ (j : ℕ) : df (j + 1) = (2 * j + 1) * df j := rfl

lemma df_pos (j : ℕ) : 0 < df j := by
  induction j with
  | zero => simp
  | succ j ih => rw [df_succ]; positivity

/-- `((2j-1)!!)^4 (2j+1) ≤ ((2j)!)^2`: the clique loses a factor `(2j+1)^{-1/4}` against
`√((2j)!)`. -/
lemma df_pow_four_le (j : ℕ) : df j ^ 4 * (2 * j + 1) ≤ (2 * j).factorial ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (2 * (j + 1)).factorial = (2 * j + 2) * ((2 * j + 1) * (2 * j).factorial) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [df_succ, h1]
    have h2 : (2 * j + 1) * (2 * (j + 1) + 1) ≤ (2 * j + 2) ^ 2 := by nlinarith
    calc ((2 * j + 1) * df j) ^ 4 * (2 * (j + 1) + 1)
        = (2 * j + 1) ^ 2 * ((2 * j + 1) * (2 * (j + 1) + 1)) * (df j ^ 4 * (2 * j + 1)) := by
          ring
      _ ≤ (2 * j + 1) ^ 2 * (2 * j + 2) ^ 2 * (2 * j).factorial ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) ih
      _ = ((2 * j + 2) * ((2 * j + 1) * (2 * j).factorial)) ^ 2 := by ring

/-- `∑_j C(a, 2j) (2j-1)!! x^j`, the matching polynomial of a clique on `a` vertices. -/
noncomputable def qPoly (a : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (a + 1), C ((a.choose (2 * j) : ℚ) * (df j : ℚ)) * X ^ j

lemma qPoly_coeff (a j : ℕ) :
    (qPoly a).coeff j = (a.choose (2 * j) : ℚ) * (df j : ℚ) := by
  rw [qPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    rw [Finset.mem_range, not_lt] at hj
    have : a.choose (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]

lemma qPoly_zero : qPoly 0 = 1 := by
  simp [qPoly]

/-- The recursion for the clique: delete one vertex. -/
lemma qPoly_succ (a : ℕ) : qPoly (a + 1) = qPoly a + a • (X * qPoly (a - 1)) := by
  ext j
  rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply]
  cases j with
  | zero =>
    simp [qPoly_coeff]
  | succ j =>
    rw [Polynomial.coeff_X_mul, qPoly_coeff, qPoly_coeff, qPoly_coeff, nsmul_eq_mul]
    have h : a * (a - 1).choose (2 * j) = a.choose (2 * j + 1) * (2 * j + 1) := by
      cases a with
      | zero => simp
      | succ a => exact Nat.add_one_mul_choose_eq a (2 * j)
    have hq : (a : ℚ) * ((a - 1).choose (2 * j) : ℚ)
        = (a.choose (2 * j + 1) : ℚ) * (2 * (j : ℚ) + 1) := by
      exact_mod_cast h
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.choose_succ_succ, df_succ]
    push_cast
    linear_combination (-(df j : ℚ)) * hq

section Clique

variable {V : Type*} (G : SimpleGraph V)

/-- The matching polynomial of a clique. -/
lemma matchPoly_clique : ∀ (n : ℕ) (A : Finset V), A.card = n →
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) → matchPoly G A = qPoly n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hcard hA
    cases n with
    | zero =>
      rw [Finset.card_eq_zero] at hcard
      rw [hcard, matchPoly_empty, qPoly_zero]
    | succ m =>
      obtain ⟨v, hv⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      have hA' : A = insert v (A.erase v) := (Finset.insert_erase hv).symm
      have hcard' : (A.erase v).card = m := by
        rw [Finset.card_erase_of_mem hv, hcard]; rfl
      have hfil : (A.erase v).filter (G.Adj v) = A.erase v := by
        rw [Finset.filter_eq_self]
        intro w hw
        exact hA v hv w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
      rw [hA', matchPoly_insert G (Finset.notMem_erase v A), hfil,
        ih m (Nat.lt_succ_self m) (A.erase v) hcard'
          (fun u hu w hw huw => hA u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
            huw),
        qPoly_succ]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => X * qPoly (m - 1)), Finset.sum_const, hcard']
      intro w hw
      have hc : ((A.erase v).erase w).card = m - 1 := by
        rw [Finset.card_erase_of_mem hw, hcard']
      cases m with
      | zero =>
        rw [Finset.card_eq_zero] at hcard'
        rw [hcard'] at hw
        exact absurd hw (Finset.notMem_empty w)
      | succ m' =>
        rw [ih m' (by omega) _ hc
          (fun u hu w' hw' huw => hA u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)) w'
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')) huw)]
        rfl

/-- The weighted sum of a clique. -/
lemma wsum_clique (A : Finset V) (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) (x : ℝ) :
    wsum G A x
      = ∑ j ∈ Finset.range (A.card + 1), (A.card.choose (2 * j) : ℝ) * (df j : ℝ) * x ^ j := by
  rw [wsum_eq_aeval, matchPoly_clique G A.card A rfl hA, qPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.aeval_C]

end Clique

end Residual

end Fixed

end UpperMatching
