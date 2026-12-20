import UpperMatching.OneBlock.Exchange

/-!
# The one-block derivative inequality (Proposition 3.5)

For a `d`-regular graph `G` on `2dr` vertices with matching polynomial `F`, and `b` the matching
polynomial of one block `K_{d,d}`, the polynomial `r b' F - b F'` has nonnegative coefficients.

The proof combines the two counts of Lemma 3.3 (`sum_free`, `sum_fdeg`), the dual polynomials of
Lemma 3.4 (`exists_dual`) and the exchange inequality (`exchange_nn`):
`2 (r b' F - b F') = ∑_{M, w free} x^{|M|} (p - c(w) C)`, and `p - i C` is rewritten by the
recurrence of the dual polynomials.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace OneBlock

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma derivative_matchPoly :
    derivative (matchPoly G Finset.univ)
      = ∑ M ∈ matchFam G Finset.univ, C (M.card : ℚ) * X ^ (M.card - 1) := by
  rw [matchPoly, derivative_sum]
  exact Finset.sum_congr rfl fun M _ => derivative_X_pow _

lemma X_mul_C_mul_X_pow (n : ℕ) : X * (C (n : ℚ) * X ^ (n - 1)) = (n : ℚ[X]) * X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ, C_eq_natCast]
    ring

/-- Lemma 3.3, first count: pairs (matching, free vertex). -/
lemma sum_free :
    ∑ M ∈ matchFam G Finset.univ, ∑ _w ∈ freeSet M, (X : ℚ[X]) ^ M.card
      = (Fintype.card V : ℚ[X]) * matchPoly G Finset.univ
        - 2 * X * derivative (matchPoly G Finset.univ) := by
  rw [derivative_matchPoly, matchPoly, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h : ((freeSet M).card : ℚ[X]) + 2 * (M.card : ℚ[X]) = (Fintype.card V : ℚ[X]) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℚ[X]) (card_freeSet hM)
  have e := X_mul_C_mul_X_pow M.card
  linear_combination X ^ M.card * h + 2 * e

/-- Lemma 3.3, second count: triples (matching, free vertex, free neighbour), i.e. matchings
with a marked oriented edge. -/
lemma sum_fdeg :
    ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M, (fdeg G M w : ℚ[X]) * X ^ M.card
      = 2 * derivative (matchPoly G Finset.univ) := by
  have h := sum_cover_eq (G := G) fun M _ => (X : ℚ[X]) ^ (M.card - 1)
  calc ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M, (fdeg G M w : ℚ[X]) * X ^ M.card
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          (X : ℚ[X]) ^ ((insert s(u, v) M).card - 1) := by
        refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_congr rfl fun v _ => by
          rw [Finset.card_insert_of_notMem (notMem_of_notMem_cover (mem_freeSet.mp hu)),
            Nat.add_sub_cancel]]
        rw [Finset.sum_const, nsmul_eq_mul, fdeg]
    _ = ∑ M ∈ matchFam G Finset.univ, ∑ _u ∈ cover M, (X : ℚ[X]) ^ (M.card - 1) := h.symm
    _ = 2 * derivative (matchPoly G Finset.univ) := by
        rw [derivative_matchPoly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M hM => ?_
        rw [Finset.sum_const, card_cover hM, nsmul_eq_mul, C_eq_natCast]
        push_cast
        ring

end OneBlock

open OneBlock in
/-- Proposition 3.5: the one-block derivative inequality, coefficient by coefficient. -/
theorem oneBlock_coeff_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) (k : ℕ) :
    0 ≤ ((r : ℚ[X]) * derivative (blockPoly d) * matchPoly G Finset.univ
          - blockPoly d * derivative (matchPoly G Finset.univ)).coeff k := by
  obtain ⟨f, hrec, hanti⟩ := exists_dual d
  have hdeg := card_nb_of_regular G hreg
  have hnn := exchange_nn hdeg f hanti
  have key : ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
      X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w)
        - X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1) * f (fdeg G M w - 1))
      = 2 * ((r : ℚ[X]) * derivative (blockPoly d) * matchPoly G Finset.univ
          - blockPoly d * derivative (matchPoly G Finset.univ)) := by
    calc ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
        X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w)
          - X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1) * f (fdeg G M w - 1))
        = ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
            X ^ M.card * (pPoly d - (fdeg G M w : ℚ[X]) * cPoly d) := by
          refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun w _ => ?_
          rw [hrec _ (fdeg_le hdeg M w)]
      _ = pPoly d * ∑ M ∈ matchFam G Finset.univ, ∑ _w ∈ freeSet M, (X : ℚ[X]) ^ M.card
          - cPoly d * ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
              (fdeg G M w : ℚ[X]) * X ^ M.card := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun w _ => ?_
          ring
      _ = 2 * ((r : ℚ[X]) * derivative (blockPoly d) * matchPoly G Finset.univ
          - blockPoly d * derivative (matchPoly G Finset.univ)) := by
          rw [sum_free, sum_fdeg, hV, ← natCast_mul_pPoly, ← X_mul_pPoly_add_cPoly]
          push_cast
          ring
  have h2 := hnn k
  rw [key, coeff_ofNat_mul] at h2
  linarith

end UpperMatching
