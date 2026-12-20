import UpperMatching.Fixed.Residual.Asymp

/-!
# Lemma 6.6, (D.11): the asymptotic form of the residual counts

`residualAsymptotic : ResidualAsymptotic` (`proof.md` 771–779, proof 785–789; article (28)): for
a paired labelling with class sizes `d ± C` and a set `T` of `2h` vertices,
`|d^h m_{k-h}(K₀ - T) / Z - tcoef r L (b - q(T))| ≤ C' / d`, with `k = dr - L`,
`Z = (d!)^r d^L`, `C' = 16 r B² (2r)^{2L}`, `B = C + 2h + 2L`, for
`d ≥ 8 r B² + 2B + L + h + 1`.

## Route

As in the source, but organised by the numbers of edges per pair instead of the choice of the
uncovered vertices.

* Exact count (`Residual.count_paired`): the complete model minus `T` is the disjoint union of
  the `K_{a_p, b_p}`, `a_p = |X_p^+ \ T|`, `b_p = |X_p^- \ T|`, so
  `m_n(K₀ - T) = ∑_j ∏_p C(a_p, j_p) C(b_p, j_p) j_p!` over the vectors `j` with `∑_p j_p = n`.
* The vector of uncovered vertices `k (p, ±) = a_p - j_p, b_p - j_p` has `∑ k = 2L` and charge
  `a - b = b - q(T)` (`Residual.sum_reindex`, `Residual.chargeSum_sub`), and
  `tcoef r L w = ∑_k ∏_X 1/k_X!` over these vectors (`Residual.tcoef_eq_sum`, the multinomial
  theorem), so `tcoef` is the sum of the weights `∏_p 1 / ((a_p - j_p)! (b_p - j_p)!)`.
* Termwise, `d^h ∏_p C(a_p, j_p) C(b_p, j_p) j_p! / Z` is that weight times
  `exp(E)`, `|E| ≤ 8 r B²/d`, by the factorial ratios `log m! - log n! = (m - n) log d + O(B²/d)`
  (`Residual.term_bound`).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Residual

/-- The charge `b - q(T)` of the surviving vertices: `a_p - b_p` in the pair `p`. -/
lemma chargeSum_sub {V : Type*} [Fintype V] {r : ℕ} (cls : V → Fin r × Bool) (T : Finset V) :
    chargeSum cls Finset.univ - chargeSum cls T
      = fun p => ((cell cls T (p, true)).card : ℤ) - ((cell cls T (p, false)).card : ℤ) := by
  have h1 : chargeSum cls Finset.univ - chargeSum cls T = chargeSum cls (Finset.univ \ T) := by
    unfold chargeSum
    rw [sub_eq_iff_eq_add, Finset.sum_sdiff (Finset.subset_univ T)]
  rw [h1]
  funext p
  unfold chargeSum
  rw [Finset.sum_apply]
  have h2 : ∀ v, charge (cls v) p
      = (if cls v = (p, true) then (1 : ℤ) else 0) - (if cls v = (p, false) then (1 : ℤ) else 0) := by
    intro v
    rcases hv : cls v with ⟨q, s⟩
    unfold charge
    by_cases hq : q = p
    · subst hq
      cases s <;> simp
    · cases s <;> simp [hq]
  rw [Finset.sum_congr rfl (fun v _ => h2 v), Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole]
  have h3 : ∀ X, (Finset.univ \ T).filter (fun v => cls v = X) = cell cls T X := by
    intro X
    ext v
    simp [mem_cell, and_comm]
  rw [h3, h3]

end Residual

open Residual in
/-- **Lemma 6.6, (D.11)**. -/
theorem residualAsymptotic : ResidualAsymptotic := by
  intro r L hr hL C h
  obtain ⟨B, hB⟩ : ∃ B, B = C + 2 * h + 2 * L := ⟨_, rfl⟩
  refine ⟨16 * (r : ℝ) * (B : ℝ) ^ 2 * ((2 * r : ℕ) : ℝ) ^ (2 * L),
    8 * r * B ^ 2 + 2 * B + L + h + 1, ?_⟩
  intro V _ d hd hV cls hcell T hT
  have hd1 : 1 ≤ d := by omega
  have hB2 : 2 * B ≤ d := by omega
  have hBd : 8 * r * B ^ 2 ≤ d := by omega
  have hLh : L + h ≤ d * r := by
    have : d ≤ d * r := Nat.le_mul_of_pos_right d hr
    omega
  obtain ⟨n, hn⟩ : ∃ n, d * r - L - h = n := ⟨_, rfl⟩
  have hdr : d * r = n + L + h := by omega
  have hs : ∑ p : Fin r, (cell cls T (p, true)).card + ∑ p : Fin r, (cell cls T (p, false)).card
      = 2 * n + 2 * L := by
    have h1 := sum_card_cell cls T
    rw [Fintype.sum_prod_type] at h1
    simp only [Fintype.sum_bool] at h1
    rw [Finset.sum_add_distrib, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ, hV, hT] at h1
    have h2 : 2 * d * r = 2 * (d * r) := by ring
    omega
  have hsize : ∀ X, d + 2 * L ≤ (cell cls T X).card + B ∧ (cell cls T X).card ≤ d + B := by
    intro X
    have h1 := hcell X
    have h2 : (classOf cls X).card - T.card ≤ (cell cls T X).card := Finset.le_card_sdiff _ _
    have h3 := card_cell_le hcell T X
    omega
  have hcore := asymp_core L h d n B (fun p => (cell cls T (p, true)).card)
    (fun p => (cell cls T (p, false)).card) hd1 hB2 hBd hdr hs (fun p => hsize (p, true))
    (fun p => ⟨by have := hsize (p, false); omega, (hsize (p, false)).2⟩)
    (fun p => by have := hsize (p, true); omega)
  rw [hn, chargeSum_sub, count_paired]
  exact hcore

end Fixed

end UpperMatching
