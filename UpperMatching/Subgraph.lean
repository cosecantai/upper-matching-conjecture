import UpperMatching.Basic

/-!
# Agreement with Mathlib's matchings

A finite set of edges is a matching of size `k` in the sense of `IsMatchingOfSize` exactly when it
has `k` elements and is the edge set of a subgraph that is a matching in the sense of
`SimpleGraph.Subgraph.IsMatching`.
-/

namespace UpperMatching

variable {V : Type*}

/-- The subgraph of `G` formed by a finite set of edges of `G`. -/
def subgraphOfEdges (G : SimpleGraph V) (M : Finset (Sym2 V)) (hM : ∀ e ∈ M, e ∈ G.edgeSet) :
    G.Subgraph where
  verts := {v | ∃ e ∈ M, v ∈ e}
  Adj u w := s(u, w) ∈ M
  adj_sub := fun {u w} h => by simpa using hM _ h
  edge_vert := fun {u w} h => ⟨s(u, w), h, Sym2.mem_mk_left u w⟩
  symm := ⟨fun u w h => by rwa [Sym2.eq_swap]⟩

theorem isMatchingOfSize_iff_subgraph (G : SimpleGraph V) (k : ℕ) (M : Finset (Sym2 V)) :
    IsMatchingOfSize G k M ↔
      M.card = k ∧ ∃ H : G.Subgraph, H.IsMatching ∧ H.edgeSet = (M : Set (Sym2 V)) := by
  constructor
  · rintro ⟨hcard, hE, hdisj⟩
    refine ⟨hcard, subgraphOfEdges G M hE, ?_, ?_⟩
    · intro v hv
      obtain ⟨e, heM, hve⟩ := hv
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      refine ⟨w, heM, ?_⟩
      intro w' hw'
      by_contra hne
      have hne' : s(v, w') ≠ s(v, w) := fun h => hne (Sym2.congr_right.mp h)
      exact hdisj _ hw' _ heM hne' v (Sym2.mem_mk_left v w') (Sym2.mem_mk_left v w)
    · ext e
      induction e using Sym2.ind with
      | _ a b => simp [SimpleGraph.Subgraph.mem_edgeSet, subgraphOfEdges]
  · rintro ⟨hcard, H, hH, hHM⟩
    refine ⟨hcard, ?_, ?_⟩
    · intro e he
      have h : e ∈ H.edgeSet := by rw [hHM]; exact he
      exact H.edgeSet_subset h
    · intro e he f hf hne v hve hvf
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hvf
      have ha : H.Adj v a := by
        rw [← SimpleGraph.Subgraph.mem_edgeSet, hHM]; exact he
      have hb : H.Adj v b := by
        rw [← SimpleGraph.Subgraph.mem_edgeSet, hHM]; exact hf
      obtain ⟨w, _, huniq⟩ := hH (H.edge_vert ha)
      have h1 := huniq a ha
      have h2 := huniq b hb
      exact hne (by rw [h1, h2])

end UpperMatching
