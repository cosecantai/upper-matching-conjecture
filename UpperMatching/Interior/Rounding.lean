import UpperMatching.Interior.Statements
import UpperMatching.Interior.Round.Count
import UpperMatching.Interior.Round.Build

/-!
# Rounding the good edges (the deterministic part of Lemma 4.8)

`proof.md`, lines 463–471.  If the number `b₀` of bad edges is at most `d / 100`, the number of
triangles at most `d³ / 100` and the number `U` of three-edge paths with nonadjacent ends at most
`d⁴ / 100`, and `d ≥ 1`, then the benchmark can be labelled on the vertices of `G` so that it
contains every good edge: `Γ.EditWithin Γ.b0`.

The proof is assembled from the files of `UpperMatching/Interior/Round/`:

* `Linear.lean`: two vertices with a common good neighbour have at least `9 d / 10` common
  neighbours;
* `Classes.lean`: "having a common good neighbour" is an equivalence relation, its classes are
  paired by an involution, and every class has at least `d` members;
* `Count.lean`: no class is paired with itself (triangles), every class has exactly `d` members
  (three-edge paths);
* `Build.lean`: completing the paired classes to a labelled copy of `blockGraph d r`.
-/

open Finset

open scoped Classical

namespace UpperMatching

namespace Round

/-- The rounding statement with explicit integer hypotheses. -/
theorem editWithin_of_le (Γ : Inst) (hd : 0 < Γ.d) (hb : 20 * Γ.b0 ≤ Γ.d)
    (hT : 100 * Γ.T ≤ Γ.d ^ 3) (hU : 100 * Γ.U ≤ Γ.d ^ 4) : Γ.EditWithin Γ.b0 := by
  have h : Hyp Γ := ⟨hd, hb⟩
  obtain ⟨H', hiso, hadj⟩ := exists_block_iso Γ.d Γ.r hd Γ.hV (mk h) (sig h) (sig_sig h)
    (sig_ne h hT) (fun q => by
      have hq := nq_eq h hT hU q
      unfold nq at hq
      convert hq)
  refine ⟨H', hiso, ?_⟩
  unfold Inst.b0
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨heG, heH⟩ := he
    rw [SimpleGraph.mem_edgeSet] at heG heH
    by_contra hnb
    exact heH (hadj u v (sig_mk_of_good h ⟨heG, hnb⟩))

end Round

/-- **Rounding the good edges** (the deterministic part of Lemma 4.8; `proof.md`,
lines 463–471), with `θ = 1/100` and `d₀ = 1`. -/
theorem rounding : Rounding := by
  refine ⟨1 / 100, by norm_num, 1, ?_⟩
  intro Γ hd hb hT hU
  have hdpos : 0 < Γ.d := hd
  have hb' : 20 * Γ.b0 ≤ Γ.d := by
    have h1 : ((20 * Γ.b0 : ℕ) : ℝ) ≤ (Γ.d : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (Γ.b0 : ℝ) := Nat.cast_nonneg _
      linarith
    exact Nat.cast_le.mp h1
  have hT' : 100 * Γ.T ≤ Γ.d ^ 3 := by
    have h1 : ((100 * Γ.T : ℕ) : ℝ) ≤ ((Γ.d ^ 3 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp h1
  have hU' : 100 * Γ.U ≤ Γ.d ^ 4 := by
    have h1 : ((100 * Γ.U : ℕ) : ℝ) ≤ ((Γ.d ^ 4 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp h1
  exact Round.editWithin_of_le Γ hdpos hb' hT' hU'

end UpperMatching
