import UpperMatching.Fixed.Statements
import UpperMatching.Interior.NoDefect

/-!
# The complete model on a balanced paired labelling has the matching counts of `r · K_{d,d}`

Used in `proof.md`, lines 779 and 833 ("`K_0 ≅ H`").  If every one of the `2r` classes of a
paired labelling `cls : V → Fin r × Bool` has exactly `d` vertices, the complete model
`modelGraph cls partner` has the matching counts of `blockGraph d r`.

The source says that the two graphs are isomorphic.  Here no isomorphism is built: the matching
polynomial of the model is computed directly.  The pair `j` spans a complete bipartite graph with
independent sides of `d` vertices each, whose matching polynomial is `kPoly d d = blockPoly d`
(`NoDefectAux.matchPoly_completeBipartite`); different pairs are not joined, so the matching
polynomial of the model is `blockPoly d ^ r` (`matchPoly_union`), which is the matching polynomial
of `blockGraph d r` (`matchPoly_blockGraph`); the coefficients are the matching counts
(`matchPoly_coeff`).

Main result: `modelCountBalanced : ModelCountBalanced`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Edit

section

variable {V : Type*} [Fintype V] {r : ℕ}

/-- The vertices of the pair `j`: the union of its two classes. -/
noncomputable def pairBlock (cls : V → Fin r × Bool) (j : Fin r) : Finset V :=
  classOf cls (j, true) ∪ classOf cls (j, false)

lemma mem_pairBlock {cls : V → Fin r × Bool} {j : Fin r} {v : V} :
    v ∈ pairBlock cls j ↔ (cls v).1 = j := by
  rw [pairBlock, Finset.mem_union, mem_classOf, mem_classOf]
  rcases h : cls v with ⟨i, b⟩
  cases b <;> simp

/-- One pair of classes of sizes `a`, `b` spans `K_{a,b}` in the complete model. -/
lemma matchPoly_pairBlock (cls : V → Fin r × Bool) (j : Fin r) :
    matchPoly (modelGraph cls partner) (pairBlock cls j)
      = kPoly (classOf cls (j, true)).card (classOf cls (j, false)).card := by
  refine NoDefectAux.matchPoly_completeBipartite _ _ _ ?_ ?_ ?_
  · intro a ha b hb
    rw [mem_classOf] at ha hb
    rw [modelGraph_partner_adj, ha, hb]
    rfl
  · intro a ha a' ha'
    rw [mem_classOf] at ha ha'
    rw [modelGraph_partner_adj, ha, ha']
    simp [partner]
  · intro b hb b' hb'
    rw [mem_classOf] at hb hb'
    rw [modelGraph_partner_adj, hb, hb']
    simp [partner]

/-- The matching polynomial of the complete model on a set of pairs whose classes all have `d`
vertices. -/
lemma matchPoly_pairBlocks (cls : V → Fin r × Bool) {d : ℕ}
    (hcls : ∀ x, (classOf cls x).card = d) (I : Finset (Fin r)) :
    matchPoly (modelGraph cls partner) (I.biUnion fun j => pairBlock cls j)
      = blockPoly d ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [matchPoly_empty]
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, matchPoly_union, matchPoly_pairBlock, hcls, hcls, kPoly_self, ih,
      Finset.card_insert_of_notMem hi, pow_succ, mul_comm]
    · rw [Finset.disjoint_left]
      intro v hv hv'
      rw [Finset.mem_biUnion] at hv'
      obtain ⟨j, hj, hvj⟩ := hv'
      rw [mem_pairBlock] at hv hvj
      exact hi (by rw [← hv, hvj]; exact hj)
    · intro a ha b hb hadj
      rw [Finset.mem_biUnion] at hb
      obtain ⟨j, hj, hbj⟩ := hb
      rw [mem_pairBlock] at ha hbj
      rw [modelGraph_partner_adj] at hadj
      have h1 : (cls b).1 = (cls a).1 := by rw [hadj]; rfl
      exact hi (by rw [← ha, ← h1, hbj]; exact hj)

/-- The matching polynomial of the complete model on a balanced paired labelling. -/
lemma matchPoly_modelGraph (cls : V → Fin r × Bool) {d : ℕ}
    (hcls : ∀ x, (classOf cls x).card = d) :
    matchPoly (modelGraph cls partner) Finset.univ = blockPoly d ^ r := by
  have h := matchPoly_pairBlocks cls hcls (Finset.univ : Finset (Fin r))
  have hu : (Finset.univ : Finset (Fin r)).biUnion (fun j => pairBlock cls j)
      = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨(cls v).1, mem_pairBlock.mpr rfl⟩
  rw [hu] at h
  simpa using h

end

end Edit

/-- **The complete model on a balanced paired labelling is the benchmark**
(`proof.md` 779, 833). -/
theorem modelCountBalanced : ModelCountBalanced := by
  intro r d V _ cls hcls k
  have h : (matchCount (modelGraph cls partner) k : ℚ) = (matchCount (blockGraph d r) k : ℚ) := by
    rw [← matchPoly_coeff, ← matchPoly_coeff, Edit.matchPoly_modelGraph cls hcls,
      matchPoly_blockGraph]
  exact_mod_cast h

end Fixed

end UpperMatching
