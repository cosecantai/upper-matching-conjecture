import UpperMatching.Fixed.Statements

/-!
# Section 6.6: the reassignment of vertices with few neighbours in their partner class

`proof.md`, line 793 (article Section 6.6, first paragraph).  Let `G` be `d`-regular on `2 d r`
vertices with a paired labelling `cls : V → Fin r × Bool` whose classes have between `d - C` and
`d + C` vertices and with at most `C d` added edges (edges of `G` that do not join partner
classes).

* The *bad* vertices are those with fewer than `d/2` neighbours in their partner class.  Each of
  them is an end of more than `d/2` added edges, and the added edges have at most `2 C d` ends,
  so there are at most `4 C` bad vertices (`card_bad_le`).
* Every vertex has at least `d/(2r)` neighbours in one of the `2r` classes (`exists_class`).
* All bad vertices are moved at once: a bad vertex goes to the partner of a class holding at
  least `d/(2r)` of its neighbours.
* For two labellings that agree outside a set `B`: class sizes differ by at most `|B|`
  (`card_classOf_le`), the number of neighbours of any vertex in any class by at most `|B|`
  (`nbrIn_le`), and the number of added edges by at most `|B| d` (`card_added_le`).

Hence, for `d ≥ 16 r C`, the new labelling is a cell structure with the constant `5 C` in which
every vertex has at least `d/(4r)` neighbours in its partner class.

Main result: `partnerDegreeReassign : PartnerDegreeReassign`, with `C' = 5 C`, `d₀ = 16 r C`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Reassign

/-! ### Neighbourhoods and edges at a vertex -/

section General

variable {V : Type*} [Fintype V]

/-- The neighbours of `v`, as a finite set (with the classical decidability instance). -/
noncomputable def nbrs (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj v u

lemma mem_nbrs {G : SimpleGraph V} {v u : V} : u ∈ nbrs G v ↔ G.Adj v u := by
  simp [nbrs]

/-- In a `d`-regular graph every vertex has `d` neighbours. -/
lemma card_nbrs (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d)
    (v : V) : (nbrs G v).card = d := by
  rw [← h v, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp [nbrs]

/-- The edges of `H` at `v` correspond to the neighbours of `v`. -/
lemma card_edgesIn_filter_mem (H : SimpleGraph V) (v : V) :
    ((edgesIn H Finset.univ).filter fun e => v ∈ e).card = (nbrs H v).card := by
  have h : ((edgesIn H Finset.univ).filter fun e => v ∈ e)
      = (nbrs H v).image fun u => s(v, u) := by
    ext e
    rw [Finset.mem_filter, mem_edgesIn, Finset.mem_image]
    constructor
    · rintro ⟨⟨he, -⟩, hv⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨u, mem_nbrs.mpr he, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨mem_nbrs.mp hu, fun w _ => Finset.mem_univ w⟩, Sym2.mem_mk_left v u⟩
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

end General

/-! ### Neighbours in a class, added edges at a vertex -/

section Paired

variable {V : Type*} [Fintype V] {r : ℕ}

/-- The number of neighbours of `v` in the class `Y`. -/
noncomputable def nbrIn (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V)
    (Y : Fin r × Bool) : ℕ :=
  ((nbrs G v).filter fun u => cls u = Y).card

/-- The number of neighbours of `v` outside the partner class of `v`: the number of added edges
at `v`. -/
noncomputable def outDeg (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) : ℕ :=
  ((nbrs G v).filter fun u => ¬ cls u = partner (cls v)).card

lemma partnerDeg_eq_nbrIn (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) :
    partnerDeg G cls v = nbrIn G cls v (partner (cls v)) := by
  rw [nbrIn, nbrs, Finset.filter_filter]
  rfl

lemma nbrIn_add_outDeg (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) :
    nbrIn G cls v (partner (cls v)) + outDeg G cls v = (nbrs G v).card :=
  Finset.card_filter_add_card_filter_not _

/-- The added edges at `v` are counted by `outDeg`. -/
lemma outDeg_eq_card (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) :
    outDeg G cls v
      = ((addedEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card := by
  rw [addedEdges, card_edgesIn_filter_mem, outDeg]
  congr 1
  ext u
  rw [Finset.mem_filter, mem_nbrs, mem_nbrs, SimpleGraph.sdiff_adj, modelGraph_partner_adj]

/-- The added edges have `2 |E_+|` ends. -/
lemma sum_outDeg (G : SimpleGraph V) (cls : V → Fin r × Bool) :
    ∑ v : V, outDeg G cls v = 2 * (addedEdges G (modelGraph cls partner)).card := by
  rw [Finset.sum_congr rfl fun v _ => outDeg_eq_card G cls v]
  exact sum_card_filter_mem _

/-- **At most `4 C` vertices have fewer than `d/2` neighbours in their partner class**, when
there are at most `C d` added edges. -/
lemma card_bad_le (G : SimpleGraph V) (cls : V → Fin r × Bool) {d C : ℕ}
    (hreg : ∀ v, (nbrs G v).card = d)
    (hE : (addedEdges G (modelGraph cls partner)).card ≤ C * d) :
    (Finset.univ.filter fun v => 2 * partnerDeg G cls v < d).card ≤ 4 * C := by
  set B : Finset V := Finset.univ.filter fun v => 2 * partnerDeg G cls v < d with hB
  have h1 : ∀ v ∈ B, d + 1 ≤ 2 * outDeg G cls v := by
    intro v hv
    have hv' : 2 * partnerDeg G cls v < d := (Finset.mem_filter.mp hv).2
    have h2 := nbrIn_add_outDeg G cls v
    rw [← partnerDeg_eq_nbrIn, hreg v] at h2
    omega
  have h2 : B.card * (d + 1) ≤ ∑ v ∈ B, 2 * outDeg G cls v := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum B _ _ h1
  have h3 : ∑ v ∈ B, 2 * outDeg G cls v ≤ ∑ v : V, 2 * outDeg G cls v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ B)
  have h4 : ∑ v : V, 2 * outDeg G cls v
      = 4 * (addedEdges G (modelGraph cls partner)).card := by
    rw [← Finset.mul_sum, sum_outDeg]
    ring
  have h5 : B.card * (d + 1) ≤ 4 * (C * d) := by
    calc B.card * (d + 1) ≤ 4 * (addedEdges G (modelGraph cls partner)).card := by
          rw [← h4]
          exact h2.trans h3
      _ ≤ 4 * (C * d) := Nat.mul_le_mul_left 4 hE
  by_contra hcon
  have h6 : 4 * C + 1 ≤ B.card := by omega
  have h7 : (4 * C + 1) * (d + 1) ≤ B.card * (d + 1) := Nat.mul_le_mul_right _ h6
  have h8 : (4 * C + 1) * (d + 1) = 4 * (C * d) + 4 * C + d + 1 := by ring
  omega

/-- **Pigeonhole**: some class contains at least `d/(2r)` of the `d` neighbours of `v`. -/
lemma exists_class (G : SimpleGraph V) (cls : V → Fin r × Bool) {d : ℕ} (hr : 0 < r) (v : V)
    (hreg : (nbrs G v).card = d) :
    ∃ Y : Fin r × Bool, d ≤ 2 * r * nbrIn G cls v Y := by
  by_contra hcon
  replace hcon : ∀ Y : Fin r × Bool, 2 * r * nbrIn G cls v Y < d :=
    fun Y => not_le.mp fun hle => hcon ⟨Y, hle⟩
  have h1 : (nbrs G v).card = ∑ Y : Fin r × Bool, nbrIn G cls v Y :=
    Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
      fun u _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  have hne : (Finset.univ : Finset (Fin r × Bool)).Nonempty :=
    ⟨(⟨0, hr⟩, true), Finset.mem_univ _⟩
  have h2 : ∑ Y : Fin r × Bool, 2 * r * nbrIn G cls v Y < ∑ _Y : Fin r × Bool, d :=
    Finset.sum_lt_sum_of_nonempty hne fun Y _ => hcon Y
  rw [← Finset.mul_sum, ← h1, hreg, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at h2
  have h3 : r * 2 * d = 2 * r * d := by ring
  omega

/-! ### Two labellings that agree outside a set `B` -/

/-- Class sizes change by at most `|B|`. -/
lemma card_classOf_le {cls cls' : V → Fin r × Bool} {B : Finset V}
    (h : ∀ v, v ∉ B → cls' v = cls v) (i : Fin r × Bool) :
    (classOf cls i).card ≤ (classOf cls' i).card + B.card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  rw [Finset.mem_union]
  by_cases hvB : v ∈ B
  · exact Or.inr hvB
  · refine Or.inl ?_
    rw [mem_classOf] at hv ⊢
    rw [h v hvB, hv]

/-- The number of neighbours of a vertex in a class changes by at most `|B|`. -/
lemma nbrIn_le (G : SimpleGraph V) {cls cls' : V → Fin r × Bool} {B : Finset V}
    (h : ∀ v, v ∉ B → cls' v = cls v) (v : V) (Y : Fin r × Bool) :
    nbrIn G cls v Y ≤ nbrIn G cls' v Y + B.card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro u hu
  rw [Finset.mem_union]
  by_cases huB : u ∈ B
  · exact Or.inr huB
  · refine Or.inl ?_
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, by rw [h u huB, hu.2]⟩

/-- The number of added edges grows by at most `|B| d`: an added edge of the new labelling with
no end in `B` is an added edge of the old one. -/
lemma card_added_le (G : SimpleGraph V) {cls cls' : V → Fin r × Bool} {B : Finset V} {d : ℕ}
    (h : ∀ v, v ∉ B → cls' v = cls v) (hreg : ∀ v, (nbrs G v).card = d) :
    (addedEdges G (modelGraph cls' partner)).card
      ≤ (addedEdges G (modelGraph cls partner)).card + B.card * d := by
  have hsub : addedEdges G (modelGraph cls' partner)
      ⊆ addedEdges G (modelGraph cls partner)
        ∪ B.biUnion fun v => (nbrs G v).image fun u => s(v, u) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_union, mem_addedEdges, mem_addedEdges, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, modelGraph_partner_adj,
        modelGraph_partner_adj, Finset.mem_biUnion]
      rintro ⟨hab, hn⟩
      by_cases ha : a ∈ B
      · exact Or.inr ⟨a, ha, Finset.mem_image.mpr ⟨b, mem_nbrs.mpr hab, rfl⟩⟩
      by_cases hb : b ∈ B
      · exact Or.inr ⟨b, hb, Finset.mem_image.mpr ⟨a, mem_nbrs.mpr hab.symm, Sym2.eq_swap⟩⟩
      · refine Or.inl ⟨hab, ?_⟩
        rw [← h a ha, ← h b hb]
        exact hn
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  refine Nat.add_le_add_left ?_ _
  refine le_trans Finset.card_biUnion_le ?_
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v _ => le_trans Finset.card_image_le (hreg v).le

/-! ### The reassignment -/

/-- **The reassignment**, for a graph all of whose vertices have `d` neighbours, `d ≥ 16 r C`:
a paired cell structure with the constant `C` can be changed on at most `4 C` vertices into one
with the constant `5 C` in which every vertex has at least `d/(4r)` neighbours in its partner
class. -/
theorem exists_reassign (G : SimpleGraph V) {d C : ℕ} (hr : 0 < r) (hd : 16 * r * C ≤ d)
    (hreg : ∀ v, (nbrs G v).card = d) (cls : V → Fin r × Bool)
    (hcell : IsCellStructure G d C cls partner) :
    ∃ cls' : V → Fin r × Bool, IsCellStructure G d (5 * C) cls' partner ∧
      ∀ v, d ≤ 4 * r * partnerDeg G cls' v := by
  set B : Finset V := Finset.univ.filter fun v => 2 * partnerDeg G cls v < d with hB
  have hBcard : B.card ≤ 4 * C := card_bad_le G cls hreg hcell.2
  have hmemB : ∀ v, v ∈ B ↔ 2 * partnerDeg G cls v < d := fun v => by
    rw [hB, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ v)
  choose Y hY using fun v => exists_class G cls hr v (hreg v)
  let cls' : V → Fin r × Bool := fun v => if v ∈ B then partner (Y v) else cls v
  have hin : ∀ v, v ∈ B → cls' v = partner (Y v) := fun v hv => by
    simp only [cls', hv, ite_true]
  have hout : ∀ v, v ∉ B → cls' v = cls v := fun v hv => by
    simp only [cls', hv, ite_false]
  have hout' : ∀ v, v ∉ B → cls v = cls' v := fun v hv => (hout v hv).symm
  have hrB : r * B.card ≤ 4 * (r * C) := by
    calc r * B.card ≤ r * (4 * C) := Nat.mul_le_mul_left r hBcard
      _ = 4 * (r * C) := by ring
  have hd' : 16 * (r * C) ≤ d := by
    calc 16 * (r * C) = 16 * r * C := by ring
      _ ≤ d := hd
  refine ⟨cls', ⟨fun i => ⟨?_, ?_⟩, ?_⟩, fun v => ?_⟩
  · have h1 := card_classOf_le hout i
    have h2 := (hcell.1 i).1
    omega
  · have h1 := card_classOf_le hout' i
    have h2 := (hcell.1 i).2
    omega
  · have h1 := card_added_le G hout hreg
    have h2 := hcell.2
    have h3 : B.card * d ≤ 4 * C * d := Nat.mul_le_mul_right d hBcard
    have h4 : 5 * C * d = C * d + 4 * C * d := by ring
    omega
  · rw [partnerDeg_eq_nbrIn]
    by_cases hv : v ∈ B
    · -- a moved vertex: its new partner class is the class `Y v`
      have h1 : partner (cls' v) = Y v := by rw [hin v hv, partner_involutive]
      rw [h1]
      have h2 := nbrIn_le G hout v (Y v)
      have h3 : r * nbrIn G cls v (Y v) ≤ r * nbrIn G cls' v (Y v) + r * B.card := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left r h2
      have h4 := hY v
      have h5 : 2 * r * nbrIn G cls v (Y v) = 2 * (r * nbrIn G cls v (Y v)) := by ring
      have h6 : 4 * r * nbrIn G cls' v (Y v) = 4 * (r * nbrIn G cls' v (Y v)) := by ring
      omega
    · -- a vertex that stays: its partner class loses at most `|B|` of its neighbours
      have h1 : partner (cls' v) = partner (cls v) := by rw [hout v hv]
      rw [h1]
      have h2 := nbrIn_le G hout v (partner (cls v))
      have h3 : r * nbrIn G cls v (partner (cls v))
          ≤ r * nbrIn G cls' v (partner (cls v)) + r * B.card := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left r h2
      have h4 : d ≤ 2 * nbrIn G cls v (partner (cls v)) := by
        rw [← partnerDeg_eq_nbrIn]
        exact not_lt.mp fun hlt => hv ((hmemB v).mpr hlt)
      have h5 : r * d ≤ 2 * (r * nbrIn G cls v (partner (cls v))) := by
        calc r * d ≤ r * (2 * nbrIn G cls v (partner (cls v))) := Nat.mul_le_mul_left r h4
          _ = 2 * (r * nbrIn G cls v (partner (cls v))) := by ring
      have h6 : d ≤ r * d := Nat.le_mul_of_pos_left d hr
      have h7 : 4 * r * nbrIn G cls' v (partner (cls v))
          = 4 * (r * nbrIn G cls' v (partner (cls v))) := by ring
      omega

end Paired

end Reassign

/-- **Section 6.6, the reassignment** (`proof.md` 793), with `C' = 5 C` and `d₀ = 16 r C`. -/
theorem partnerDegreeReassign : PartnerDegreeReassign := by
  intro r hr C
  refine ⟨5 * C, 16 * r * C, ?_⟩
  intro V _ G _ d hd hreg _ cls hcell
  exact Reassign.exists_reassign G hr hd (fun v => Reassign.card_nbrs G hreg v) cls hcell

end Fixed

end UpperMatching
