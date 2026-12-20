import UpperMatching.Fixed.Partition.Pairing

/-!
# Lemma 6.5, combinatorial half: `PartitionOfFourthTrace` (`proof.md` 745–753)

A `d`-regular graph on `2dr` vertices with `tr A⁴ ≥ 2 r d⁴ - C d³` has, for
`d ≥ 1000 (K + 1) (r + 1)` and `K = ⌈C⌉`, a partition into `2r` classes of sizes `d ± 68 K`
paired by an involution, with at most `68 K d` edges outside the complete model.

## The deterministic chain (all in `UpperMatching/Fixed/Partition/`)

Write `c(u,v) = |N(u) ∩ N(v)|` and `D_u = ∑_v c(u,v) (d - c(u,v))` (`defect`).

1. `Codeg.lean`: `∑_v c(u,v) = d²`, `tr A⁴ = ∑_{u,v} c(u,v)²`, hence `∑_u D_u ≤ K d³`
   (`sum_defect_le`); `c(u,v) + c(v,w) ≤ d + c(u,w)`; and
   `D_u = ∑_{x,y ∈ N(u)} (d - c(x,y))` (`defect_eq_nbr`).
2. `Classes.lean`: `u` is good when `32 D_u ≤ d³`; at most `32 K` vertices are bad.  Two good
   vertices have `c ≥ 3d/4` or `c < d/4` (`dichotomy`), so `c ≥ d/2` is an equivalence relation
   on the good vertices.  A class of size `ℓ` satisfies `ℓ² ≤ (2K + ℓ) d` and
   `ℓ d ≤ ℓ² + 32 K ℓ + 2 K d`, and `ℓ ≥ 15d/16 - 32K`; hence `d - 36K ≤ ℓ ≤ d + 4K`, and there
   are exactly `2r` classes (`card_classes`).  The bad vertices get the label `0`.
3. `Pairing.lean`: for every vertex `u` and a label `j` carrying the most good neighbours of
   `u`, the good neighbours of `u` outside `j` number at most `4 D_u / d²` (`maj_defect`).  Good
   vertices of one class have the same majority label, which defines `τ`; a double count of the
   edges between two classes shows that `τ` is an involution; the incidences outside the pairing
   are at most `32 K d` (bad first end) `+ 32 K d` (bad second end) `+ 4 K d`.

## Differences from the source's route

The source works with good edges (`d (P₀³)_{uv} ≥ 0.99`) and with the relation "sharing a good
neighbour" on the vertices meeting few bad edges.  Here only the codegrees are used: the
vertices are classified by their defect `D_u`, the relation is "at least `d/2` common
neighbours", and the pairing comes from the identity `D_u = ∑_{x,y ∈ N(u)} (d - c(x,y))`.
The size bounds follow the source (`ℓ ≤ d + O(1)` from the sum of `c (d - c)` over a class); the
lower bound `ℓ ≥ d - O(1)` is obtained from `∑_v c(u,v) = d²` for the members `u` of the class
rather than from summing degrees over the partner class.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Partition

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The cell structure from the total defect, with all decidability instances classical. -/
theorem exists_cellStructure (h : Reg G d) {K r : ℕ} (hr : 0 < r)
    (hD : ∑ u, defect G d u ≤ K * d ^ 3) (hV : Fintype.card V = 2 * d * r)
    (hbig : 1000 * (K + 1) * (r + 1) ≤ d) :
    ∃ (τ : Fin (2 * r) → Fin (2 * r)) (cls : V → Fin (2 * r)),
      Function.Involutive τ ∧ IsCellStructure G d (68 * K) cls τ := by
  have hd0 : 0 < d := by
    have : 0 < 1000 * (K + 1) * (r + 1) := by positivity
    omega
  have hbigK : 1000 * K ≤ d := by nlinarith
  obtain ⟨cls, hcls, hrep, hsize⟩ := exists_labelling h hd0 hr hD hV hbig
  have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  -- (the two statements differ only in the decidability instance of `cls u = i`)
  obtain ⟨τ, hτ, hM⟩ := exists_tau h hd0 hD hbigK hcls hrep (fun i => by convert hsize i)
  have hb := card_bad_le hd0 hD
  refine ⟨τ, cls, hτ, ?_, ?_⟩
  · -- the sizes of the classes
    intro i
    obtain ⟨h1, h2⟩ := hsize i
    have h3 : (univ.filter fun u => Good G d u ∧ cls u = i).card ≤ (classOf cls i).card := by
      refine Finset.card_le_card fun u hu => ?_
      rw [Finset.mem_filter] at hu
      exact mem_classOf.mpr hu.2.2
    have h4 : (classOf cls i).card
        ≤ (univ.filter fun u => Good G d u ∧ cls u = i).card + (bad G d).card := by
      refine le_trans (Finset.card_le_card fun u hu => ?_) (Finset.card_union_le _ _)
      rw [Finset.mem_union, Finset.mem_filter, mem_bad]
      by_cases hg : Good G d u
      · exact Or.inl ⟨Finset.mem_univ _, hg, mem_classOf.mp hu⟩
      · exact Or.inr hg
    constructor <;> omega
  · -- the edges outside the complete model
    refine le_trans ?_ (le_trans hM (le_of_eq (by ring)))
    refine le_trans (Finset.card_le_card
      (t := Finset.image (fun p : V × V => s(p.1, p.2)) _) ?_) Finset.card_image_le
    intro e he
    rw [mem_addedEdges] at he
    induction e using Sym2.ind with
    | _ u x =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, modelGraph_adj hτ] at he
      rw [Finset.mem_image]
      refine ⟨(u, x), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he.1, fun hc => he.2 ⟨G.ne_of_adj he.1, hc⟩⟩

end Partition

/-- **Lemma 6.5, combinatorial half** (`proof.md` 745–753): `C' = 68 ⌈C⌉` and
`d₀ = 1000 (⌈C⌉ + 1) (r + 1)`. -/
theorem partitionOfFourthTrace : PartitionOfFourthTrace := by
  intro r hr C
  refine ⟨68 * ⌈C⌉₊, 1000 * (⌈C⌉₊ + 1) * (r + 1), ?_⟩
  intro V _ _ G _ d hd hreg hV htr
  have h : Partition.Reg G d := by
    intro v
    rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [Partition.nbr]
  rw [Partition.trace_adjMatrix_pow_four] at htr
  exact Partition.exists_cellStructure h hr (Partition.sum_defect_le h hV (Nat.le_ceil C) htr)
    hV hd

end Fixed

end UpperMatching
