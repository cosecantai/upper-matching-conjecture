import UpperMatching.Interior.Round.Linear

/-!
# Rounding the good edges: the classes

`proof.md`, lines 465–469.  Good edges, the relation "having a common good neighbour", the proof
that it is an equivalence relation when `b₀` is small against `d`, the pairing of the classes and
the lower bound `d` for the size of every class.

Throughout, `Hyp Γ` is the pair of hypotheses `0 < d` and `20 b₀ ≤ d`.
-/

open Finset

open scoped Classical

namespace UpperMatching.Round

/-! ### Two counting helpers -/

section Helpers

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The number of pairs satisfying `P`, counted by the first coordinate. -/
lemma card_filter_prod (P : α → β → Prop) [∀ a, DecidablePred (P a)]
    [DecidablePred fun p : α × β => P p.1 p.2] :
    (univ.filter fun p : α × β => P p.1 p.2).card = ∑ a, (univ.filter fun b => P a b).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : P a b <;> simp [h]

/-- If every `a` with `P a` has at least `k / c` partners `b` with `Q a b`, then the number of
pairs is at least `#{a | P a} · k / c`. -/
lemma mul_le_card_filter_prod (P : α → Prop) (Q : α → β → Prop) [DecidablePred P]
    [∀ a, DecidablePred (Q a)] [DecidablePred fun p : α × β => P p.1 ∧ Q p.1 p.2] (c k : ℕ)
    (hk : ∀ a, P a → k ≤ c * (univ.filter fun b => Q a b).card) :
    (univ.filter P).card * k ≤ c * (univ.filter fun p : α × β => P p.1 ∧ Q p.1 p.2).card := by
  rw [card_filter_prod (fun a b => P a ∧ Q a b), Finset.mul_sum, Finset.card_filter,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : P a
  · simp only [h, ite_true, one_mul, true_and]
    exact hk a h
  · simp [h]

end Helpers

/-! ### Good edges -/

/-- `uv` is a good edge: an edge that is not bad. -/
def Good (Γ : Inst) (u v : Γ.V) : Prop := Γ.G.Adj u v ∧ s(u, v) ∉ Γ.badEdges

variable {Γ : Inst}

lemma Good.symm {u v : Γ.V} (h : Good Γ u v) : Good Γ v u :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

/-- A good edge has at least `(39/40) d⁴` walks with five edges between its ends. -/
lemma Good.walk {u v : Γ.V} (h : Good Γ u v) : 39 * Γ.d ^ 4 ≤ 40 * Γ.walk5 u v := by
  by_contra hlt
  exact h.2 ⟨u, v, rfl, h.1, not_le.mp hlt⟩

/-- Two vertices with a common good neighbour have at least `9 d / 10` common neighbours. -/
lemma cn_ge_of_good {u v w : Γ.V} (hu : Good Γ u w) (hv : Good Γ v w) :
    9 * Γ.d ≤ 10 * cn Γ u v :=
  cn_ge_of_walk hu.walk hv.walk

/-- The number of bad edges at `u`. -/
noncomputable def badDeg (Γ : Inst) (u : Γ.V) : ℕ :=
  (univ.filter fun x => Γ.G.Adj u x ∧ ¬ Good Γ u x).card

/-- The number of good edges at `u`. -/
noncomputable def goodDeg (Γ : Inst) (u : Γ.V) : ℕ := (univ.filter fun x => Good Γ u x).card

lemma goodDeg_add_badDeg (u : Γ.V) : goodDeg Γ u + badDeg Γ u = Γ.d := by
  have h := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun x => Γ.G.Adj u x) (p := fun x => Good Γ u x)
  rw [Finset.filter_filter, Finset.filter_filter, card_nbrs] at h
  have e1 : (univ.filter fun x => Good Γ u x)
      = univ.filter (fun x => Γ.G.Adj u x ∧ Good Γ u x) :=
    Finset.filter_congr fun x _ => ⟨fun hx => ⟨hx.1, hx⟩, fun hx => hx.2⟩
  unfold goodDeg badDeg
  rw [e1]
  convert h

/-- Each bad edge is counted at most twice. -/
lemma sum_badDeg_le : ∑ u, badDeg Γ u ≤ 2 * Γ.b0 := by
  unfold badDeg
  rw [← card_filter_prod (fun u x => Γ.G.Adj u x ∧ ¬ Good Γ u x)]
  set S := univ.filter fun p : Γ.V × Γ.V => Γ.G.Adj p.1 p.2 ∧ ¬ Good Γ p.1 p.2 with hS
  have h1 : S.card ≤ 2 * (S.image fun p => s(p.1, p.2)).card := by
    apply Finset.card_le_mul_card_image
    intro e he
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp he
    have hsub : (S.filter fun p => s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
      intro p hp
      have hp2 := (Finset.mem_filter.mp hp).2
      rw [Sym2.eq_iff] at hp2
      rcases hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have h2 : (S.image fun p => s(p.1, p.2)).card ≤ Γ.b0 := by
    unfold Inst.b0
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    have hab2 := (Finset.mem_filter.mp hab).2
    by_contra hnb
    exact hab2.2 ⟨hab2.1, hnb⟩
  omega

lemma badDeg_le (u : Γ.V) : badDeg Γ u ≤ 2 * Γ.b0 :=
  (Finset.single_le_sum (f := fun u => badDeg Γ u) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ u)).trans sum_badDeg_le

/-- The standing hypotheses: positive degree and few bad edges. -/
structure Hyp (Γ : Inst) : Prop where
  hd : 0 < Γ.d
  hb : 20 * Γ.b0 ≤ Γ.d

lemma le_goodDeg (u : Γ.V) : Γ.d - 2 * Γ.b0 ≤ goodDeg Γ u := by
  have h1 := goodDeg_add_badDeg u
  have h2 := badDeg_le u
  omega

/-- Every vertex has a good edge. -/
lemma exists_good (h : Hyp Γ) (u : Γ.V) : ∃ x, Good Γ u x := by
  have h1 := le_goodDeg u
  have h2 : 0 < goodDeg Γ u := by
    have := h.hd; have := h.hb; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h2
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-! ### The relation -/

/-- Two vertices are related if they have a common good neighbour. -/
def Rel (Γ : Inst) (u v : Γ.V) : Prop := ∃ w, Good Γ u w ∧ Good Γ v w

lemma Rel.symm {u v : Γ.V} (h : Rel Γ u v) : Rel Γ v u := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, h2, h1⟩

lemma rel_refl (h : Hyp Γ) (u : Γ.V) : Rel Γ u u := by
  obtain ⟨x, hx⟩ := exists_good h u
  exact ⟨x, hx, hx⟩

/-- Related vertices have at least `9 d / 10` common neighbours. -/
lemma Rel.cn_ge {u v : Γ.V} (h : Rel Γ u v) : 9 * Γ.d ≤ 10 * cn Γ u v := by
  obtain ⟨w, h1, h2⟩ := h
  exact cn_ge_of_good h1 h2

/-- Intersecting inside the middle neighbourhood. -/
lemma cn_triangle (u v w : Γ.V) : cn Γ u v + cn Γ v w ≤ Γ.d + cn Γ u w := by
  unfold cn
  set A := univ.filter fun x => Γ.G.Adj u x ∧ Γ.G.Adj v x with hA
  set B := univ.filter fun x => Γ.G.Adj v x ∧ Γ.G.Adj w x with hB
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ Γ.d := by
    rw [← card_nbrs v]
    apply Finset.card_le_card
    intro x hx
    simp only [hA, hB, mem_union, mem_filter, mem_univ, true_and] at hx ⊢
    tauto
  have h3 : (A ∩ B).card ≤ (univ.filter fun x => Γ.G.Adj u x ∧ Γ.G.Adj w x).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [hA, hB, mem_inter, mem_filter, mem_univ, true_and] at hx ⊢
    tauto
  omega

/-- More common neighbours than bad edges at the two vertices give a common good neighbour. -/
lemma rel_of_cn {u w : Γ.V} (hlt : badDeg Γ u + badDeg Γ w < cn Γ u w) : Rel Γ u w := by
  by_contra hno
  have hsub : (univ.filter fun x => Γ.G.Adj u x ∧ Γ.G.Adj w x)
      ⊆ (univ.filter fun x => Γ.G.Adj u x ∧ ¬ Good Γ u x)
        ∪ (univ.filter fun x => Γ.G.Adj w x ∧ ¬ Good Γ w x) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    by_contra hcon
    push Not at hcon
    exact hno ⟨x, hcon.1 hx.1, hcon.2 hx.2⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold cn badDeg at hlt
  omega

lemma Rel.trans (h : Hyp Γ) {u v w : Γ.V} (h1 : Rel Γ u v) (h2 : Rel Γ v w) : Rel Γ u w := by
  apply rel_of_cn
  have a := h1.cn_ge
  have b := h2.cn_ge
  have c := cn_triangle u v w
  have d1 := badDeg_le u
  have d2 := badDeg_le w
  have := h.hb
  have := h.hd
  omega

/-- The equivalence relation "having a common good neighbour". -/
def setoid (h : Hyp Γ) : Setoid Γ.V :=
  ⟨Rel Γ, ⟨rel_refl h, fun h1 => h1.symm, fun h1 h2 => h1.trans h h2⟩⟩

/-- All good neighbours of a vertex are related. -/
lemma rel_of_good_good {u x y : Γ.V} (hx : Good Γ u x) (hy : Good Γ u y) : Rel Γ x y :=
  ⟨u, hx.symm, hy.symm⟩

/-- Good neighbours of related vertices are related. -/
lemma rel_nbr (h : Hyp Γ) {u v x y : Γ.V} (huv : Rel Γ u v) (hx : Good Γ u x)
    (hy : Good Γ v y) : Rel Γ x y := by
  obtain ⟨w, hw1, hw2⟩ := huv
  exact (rel_of_good_good hx hw1).trans h (rel_of_good_good hw2 hy)

/-- A chosen good neighbour. -/
noncomputable def gn (h : Hyp Γ) (u : Γ.V) : Γ.V := (exists_good h u).choose

lemma good_gn (h : Hyp Γ) (u : Γ.V) : Good Γ u (gn h u) := (exists_good h u).choose_spec

lemma rel_gn_gn (h : Hyp Γ) (u : Γ.V) : Rel Γ (gn h (gn h u)) u :=
  rel_of_good_good (good_gn h (gn h u)) (good_gn h u).symm

lemma rel_gn_of_good (h : Hyp Γ) {u x : Γ.V} (hx : Good Γ u x) : Rel Γ (gn h u) x :=
  rel_of_good_good (good_gn h u) hx

/-- The class of `u`. -/
noncomputable def cls (Γ : Inst) (u : Γ.V) : Finset Γ.V := univ.filter fun v => Rel Γ u v

lemma mem_cls {u v : Γ.V} : v ∈ cls Γ u ↔ Rel Γ u v := by
  simp [cls]

/-- Every class has at least `d - 2 b₀` members. -/
lemma card_cls_add (h : Hyp Γ) (u : Γ.V) : Γ.d ≤ (cls Γ u).card + 2 * Γ.b0 := by
  have hsub : (univ.filter fun x => Good Γ (gn h u) x) ⊆ cls Γ u := by
    intro x hx
    exact mem_cls.mpr (rel_of_good_good (good_gn h u).symm (Finset.mem_filter.mp hx).2)
  have h1 := Finset.card_le_card hsub
  have h2 := le_goodDeg (gn h u)
  unfold goodDeg at h2
  omega

/-- Every class has at least `d` members (`proof.md`, line 469: "Thus `l ≥ d`"). -/
lemma card_cls_ge (h : Hyp Γ) (b : Γ.V) : Γ.d ≤ (cls Γ b).card := by
  by_contra hlt
  rw [not_le] at hlt
  -- every vertex of the partner class has a bad edge
  have hbad : ∀ x ∈ cls Γ (gn h b), 1 ≤ badDeg Γ x := by
    intro x hx
    have hux : Rel Γ (gn h b) x := mem_cls.mp hx
    by_contra h0
    have h0' : badDeg Γ x = 0 := by omega
    have hsub : (univ.filter fun y => Γ.G.Adj x y) ⊆ cls Γ b := by
      intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      have hgood : Good Γ x y := by
        by_contra hng
        have hmem : y ∈ univ.filter fun y => Γ.G.Adj x y ∧ ¬ Good Γ x y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hng⟩
        unfold badDeg at h0'
        rw [Finset.card_eq_zero] at h0'
        rw [h0'] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      exact mem_cls.mpr
        (((rel_gn_gn h b).symm).trans h (rel_nbr h hux (good_gn h (gn h b)) hgood))
    have h1 := Finset.card_le_card hsub
    rw [card_nbrs] at h1
    omega
  have h1 : (cls Γ (gn h b)).card ≤ ∑ x ∈ cls Γ (gn h b), badDeg Γ x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hbad
  have h2 : ∑ x ∈ cls Γ (gn h b), badDeg Γ x ≤ ∑ x, badDeg Γ x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 := sum_badDeg_le (Γ := Γ)
  have h4 := card_cls_add h (gn h b)
  have := h.hb
  have := h.hd
  omega

/-! ### The quotient and the pairing -/

/-- The class of `u` as an element of the quotient. -/
noncomputable def mk (h : Hyp Γ) (u : Γ.V) : Quotient (setoid h) := Quotient.mk _ u

lemma mk_eq (h : Hyp Γ) {u v : Γ.V} : mk h u = mk h v ↔ Rel Γ u v :=
  ⟨fun e => Quotient.exact e, fun r => Quotient.sound r⟩

lemma mk_surj (h : Hyp Γ) (q : Quotient (setoid h)) : ∃ u, mk h u = q :=
  Quotient.exists_rep q

/-- The pairing of the classes: the class of the good neighbours. -/
noncomputable def sig (h : Hyp Γ) : Quotient (setoid h) → Quotient (setoid h) :=
  Quotient.lift (fun u => mk h (gn h u))
    (fun a b hab => (mk_eq h).mpr (rel_nbr h hab (good_gn h a) (good_gn h b)))

lemma sig_mk (h : Hyp Γ) (u : Γ.V) : sig h (mk h u) = mk h (gn h u) := rfl

lemma sig_sig (h : Hyp Γ) (q : Quotient (setoid h)) : sig h (sig h q) = q := by
  obtain ⟨u, rfl⟩ := mk_surj h q
  rw [sig_mk, sig_mk, mk_eq]
  exact rel_gn_gn h u

/-- A good edge joins paired classes. -/
lemma sig_mk_of_good (h : Hyp Γ) {u v : Γ.V} (hg : Good Γ u v) : sig h (mk h u) = mk h v := by
  rw [sig_mk, mk_eq]
  exact rel_gn_of_good h hg

/-- The size of a class. -/
noncomputable def nq (h : Hyp Γ) (q : Quotient (setoid h)) : ℕ :=
  (univ.filter fun v => mk h v = q).card

lemma nq_mk (h : Hyp Γ) (u : Γ.V) : nq h (mk h u) = (cls Γ u).card := by
  unfold nq cls
  congr 1
  exact Finset.filter_congr fun v _ => by rw [mk_eq]; exact ⟨Rel.symm, Rel.symm⟩

lemma d_le_nq (h : Hyp Γ) (q : Quotient (setoid h)) : Γ.d ≤ nq h q := by
  obtain ⟨u, rfl⟩ := mk_surj h q
  rw [nq_mk]
  exact card_cls_ge h u

lemma sum_nq (h : Hyp Γ) : ∑ q, nq h q = 2 * Γ.d * Γ.r := by
  rw [← Γ.hV, ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ _)).symm

/-- Summation over the vertices of a function of the class. -/
lemma sum_comp_mk (h : Hyp Γ) (F : Quotient (setoid h) → ℕ) :
    ∑ u, F (mk h u) = ∑ q, nq h q * F q := by
  rw [← Finset.sum_fiberwise (s := univ) (g := mk h) (f := fun u => F (mk h u))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [nq, Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [(Finset.mem_filter.mp hu).2, one_mul]

end UpperMatching.Round
