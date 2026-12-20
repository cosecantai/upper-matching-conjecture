import UpperMatching.Fixed.Statements

/-!
# (D.12): the exact degree and edge-count identities for added and missing edges

`proof.md`, lines 795–800 (article (29)).  For a `d`-regular graph `G` on `2 d r` vertices and
any paired labelling `cls : V → Fin r × Bool` with complete model `K = modelGraph cls partner`:

* at every vertex `v`, `deg_{E_-}(v) + d = deg_{E_+}(v) + |partner class of v|`
  (`Edit.vertex_balance`): the neighbours of `v` in `G` are its neighbours in `G` inside the
  partner class together with the ends of the added edges at `v`, and the partner class consists
  of those neighbours and of the ends of the missing edges at `v`;
* summing over `v` and halving, `|E_-| + r d² = |E_+| + ∑_j |X_j^+| |X_j^-|`.

Main result: `editBalance : EditBalance`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Edit

section General

variable {V : Type*} [Fintype V]

/-- The edges of `H` at `v` correspond to the neighbours of `v`. -/
lemma card_edgesIn_filter_mem (H : SimpleGraph V) (v : V) :
    ((edgesIn H Finset.univ).filter fun e => v ∈ e).card
      = (Finset.univ.filter fun u => H.Adj v u).card := by
  have h : ((edgesIn H Finset.univ).filter fun e => v ∈ e)
      = (Finset.univ.filter fun u => H.Adj v u).image fun u => s(v, u) := by
    ext e
    rw [Finset.mem_filter, mem_edgesIn, Finset.mem_image]
    constructor
    · rintro ⟨⟨he, -⟩, hv⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, he⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨(Finset.mem_filter.mp hu).2, fun w _ => Finset.mem_univ w⟩, Sym2.mem_mk_left v u⟩
  rw [h, Finset.card_image_of_injective]
  intro u u' huu
  have h' : u = u' ∨ v = u' ∧ u = v := by simpa using huu
  rcases h' with h' | ⟨h1, h2⟩
  · exact h'
  · exact h2.trans h1

/-- Double counting: every edge has two ends. -/
lemma sum_card_filter_mem (H : SimpleGraph V) :
    ∑ v : V, ((edgesIn H Finset.univ).filter fun e => v ∈ e).card
      = 2 * (edgesIn H Finset.univ).card := by
  have h1 : ∀ v : V, ((edgesIn H Finset.univ).filter fun e => v ∈ e).card
      = ∑ e ∈ edgesIn H Finset.univ, if v ∈ e then 1 else 0 := fun v => by
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  have h2 : ∀ e ∈ edgesIn H Finset.univ, (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun v => v ∈ e) = e.toFinset := by
      ext v
      simp
    rw [this]
    exact Sym2.card_toFinset_of_not_isDiag e (H.not_isDiag_of_mem_edgeSet (mem_edgesIn.mp he).1)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The degree as the cardinality of a filter, for the classical decidability instance. -/
lemma degree_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v
      = (@Finset.filter V (fun u => G.Adj v u) (fun _ => Classical.propDecidable _)
          Finset.univ).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

end General

section Paired

variable {V : Type*} [Fintype V] {r : ℕ}

/-- The missing edges at `v` go to the vertices of the partner class not adjacent to `v`. -/
lemma card_missing_at (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) :
    ((missingEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card
      = ((classOf cls (partner (cls v))).filter fun u => ¬G.Adj v u).card := by
  rw [missingEdges, card_edgesIn_filter_mem]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.sdiff_adj,
    modelGraph_partner_adj, mem_classOf]

/-- The added edges at `v` go to the neighbours of `v` outside the partner class. -/
lemma card_added_at (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) :
    ((addedEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card
      = ((Finset.univ.filter fun u => G.Adj v u).filter
          fun u => ¬cls u = partner (cls v)).card := by
  rw [addedEdges, card_edgesIn_filter_mem]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.sdiff_adj,
    modelGraph_partner_adj]

/-- **(D.12), at a vertex**: `deg_{E_-}(v) + deg_G(v) = deg_{E_+}(v) + |partner class of v|`. -/
lemma vertex_balance (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) :
    ((missingEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card
        + (Finset.univ.filter fun u => G.Adj v u).card
      = ((addedEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card
        + (classOf cls (partner (cls v))).card := by
  rw [card_missing_at, card_added_at]
  have h1 := Finset.card_filter_add_card_filter_not (s := classOf cls (partner (cls v)))
    (fun u => G.Adj v u)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun u => G.Adj v u)
    (fun u => cls u = partner (cls v))
  have h3 : ((classOf cls (partner (cls v))).filter fun u => G.Adj v u)
      = ((Finset.univ.filter fun u => G.Adj v u).filter fun u => cls u = partner (cls v)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classOf]
    exact and_comm
  rw [h3] at h1
  omega

/-- `∑_v |partner class of v| = 2 ∑_j |X_j^+| |X_j^-|`. -/
lemma sum_card_partner_class (cls : V → Fin r × Bool) :
    ∑ v : V, (classOf cls (partner (cls v))).card
      = 2 * ∑ j : Fin r, (classOf cls (j, true)).card * (classOf cls (j, false)).card := by
  have h1 : ∑ v : V, (classOf cls (partner (cls v))).card
      = ∑ x : Fin r × Bool, (classOf cls x).card * (classOf cls (partner x)).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ)
      (fun v _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => (classOf cls (partner x)).card)
      (fun v hv => by rw [(Finset.mem_filter.mp hv).2]), Finset.sum_const, smul_eq_mul]
    congr 2
    ext v
    simp [mem_classOf]
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [partner, Bool.not_true, Bool.not_false]
  ring

end Paired

end Edit

open Edit in
/-- **(D.12)** (`proof.md` 795–800): the exact degree and edge-count identities. -/
theorem editBalance : EditBalance := by
  intro r V _ G _ d hreg hV cls
  have hvert : ∀ v, ((missingEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card + d
      = ((addedEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card
        + (classOf cls (partner (cls v))).card := by
    intro v
    have h := vertex_balance G cls v
    rw [← degree_eq_card_filter, hreg v] at h
    exact h
  refine ⟨hvert, ?_⟩
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => hvert v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hV,
    smul_eq_mul, sum_card_partner_class] at hsum
  have hm := sum_card_filter_mem (modelGraph cls partner \ G)
  have ha := sum_card_filter_mem (G \ modelGraph cls partner)
  rw [missingEdges, addedEdges] at *
  rw [hm, ha] at hsum
  have hd : 2 * d * r * d = 2 * (r * d ^ 2) := by ring
  omega

end Fixed

end UpperMatching
