import UpperMatching.Fixed.EditBalance
import UpperMatching.Fixed.EditExpansion
import UpperMatching.Fixed.FirstScale.Walks

/-!
# Lemma 6.8: the structure forced by few added edges

`proof.md`, line 833.  For a `d`-regular graph on `2dr` vertices with a paired labelling of
class sizes `d ± C` and fewer than `(d - C)/2` added edges:

* every class has a vertex incident to no added edge, so by the vertex identity of (D.12) its
  partner class has at least `d` vertices; as the sizes add up to `2dr`, every class has exactly
  `d` vertices (`classes_card_eq`);
* hence `|E_-| = |E_+|` (`card_missing_eq`) and the total charge is zero
  (`chargeSum_univ_eq_zero`);
* a missing edge has charge zero and an added edge has nonzero charge
  (`chargeSum_missing`, `chargeSum_added`).

Also: the edits with one edge (`filter_card_one`), and two elementary estimates
(`one_add_pow_le`, `sum_powerset_two_le`) for the terms of order at least two.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace FirstScale

/-! ### Two elementary estimates -/

/-- `(1 + y)^n ≤ 1 + n y + (n y)²` when `0 ≤ y` and `n y ≤ 1`. -/
lemma one_add_pow_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (h : (n : ℝ) * y ≤ 1) :
    (1 + y) ^ n ≤ 1 + n * y + (n * y) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at h ⊢
    have h' : (n : ℝ) * y ≤ 1 := by nlinarith
    have ih' := ih h'
    rw [pow_succ]
    have h1 : (1 + y) ^ n * (1 + y) ≤ (1 + n * y + (n * y) ^ 2) * (1 + y) :=
      mul_le_mul_of_nonneg_right ih' (by linarith)
    refine h1.trans ?_
    have key : 0 ≤ y ^ 2 * ((n : ℝ) * (1 - n * y) + 1) :=
      mul_nonneg (sq_nonneg y)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h')) zero_le_one)
    nlinarith [key]

/-- The sum of `y^{|S|}` over the subsets with at least two elements. -/
lemma sum_powerset_two {α : Type*} (E : Finset α) (y : ℝ) :
    ∑ S ∈ E.powerset.filter (fun S => 2 ≤ S.card), y ^ S.card
      = (1 + y) ^ E.card - 1 - E.card * y := by
  have hall : ∑ S ∈ E.powerset, y ^ S.card = (1 + y) ^ E.card := by
    have h := Finset.sum_pow_mul_eq_add_pow y 1 E
    simp only [one_pow, mul_one] at h
    rw [h, add_comm]
  have hsplit : ∀ S ∈ E.powerset, y ^ S.card
      = (if 2 ≤ S.card then y ^ S.card else 0) + (if S.card = 0 then 1 else 0)
        + (if S.card = 1 then y else 0) := by
    intro S _
    obtain h | h | h : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card := by omega
    · simp [h]
    · simp [h]
    · have h0 : S.card ≠ 0 := by omega
      have h1 : S.card ≠ 1 := by omega
      simp [h, h0, h1]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at hall
  have h0 : ∑ S ∈ E.powerset.filter (fun S => S.card = 0), (1 : ℝ) = 1 := by
    rw [← Finset.powersetCard_eq_filter, Finset.sum_const, Finset.card_powersetCard]
    simp
  have h1 : ∑ S ∈ E.powerset.filter (fun S => S.card = 1), y = E.card * y := by
    rw [← Finset.powersetCard_eq_filter, Finset.sum_const, Finset.card_powersetCard]
    simp
  rw [h0, h1] at hall
  linarith

/-- The terms of order at least two: at most `(|E| y)²` when `|E| y ≤ 1`. -/
lemma sum_powerset_two_le {α : Type*} (E : Finset α) {y : ℝ} (hy : 0 ≤ y)
    (h : (E.card : ℝ) * y ≤ 1) :
    ∑ S ∈ E.powerset.filter (fun S => 2 ≤ S.card), y ^ S.card ≤ (E.card * y) ^ 2 := by
  rw [sum_powerset_two]
  have := one_add_pow_le E.card hy h
  linarith

/-! ### Class sizes -/

section Structure

variable {V : Type} [Fintype V] {r : ℕ}

lemma card_cover_le (E : Finset (Sym2 V)) : (cover E).card ≤ 2 * E.card := by
  unfold cover
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ e ∈ E, e.toFinset.card ≤ ∑ _e ∈ E, 2 :=
        Finset.sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split_ifs <;> omega
    _ = 2 * E.card := by simp [mul_comm]

lemma sum_card_classOf (cls : V → Fin r × Bool) :
    ∑ x, (classOf cls x).card = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ)
    (t := Finset.univ) (fun v _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  ext v
  simp [mem_classOf]

/-- With fewer than `(d - C)/2` added edges all classes have exactly `d` vertices. -/
lemma classes_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] {d C : ℕ}
    (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) (cls : V → Fin r × Bool)
    (hsz : CellSizes cls d C)
    (hA : 2 * (addedEdges G (modelGraph cls partner)).card + C < d) :
    ∀ x, (classOf cls x).card = d := by
  have hbal := (editBalance r V G d hreg hV cls).1
  have hge : ∀ x, d ≤ (classOf cls x).card := by
    intro x
    have h1 : ∃ v ∈ classOf cls (partner x),
        v ∉ cover (addedEdges G (modelGraph cls partner)) := by
      by_contra hcon
      have hsub : classOf cls (partner x) ⊆ cover (addedEdges G (modelGraph cls partner)) := by
        intro v hv
        by_contra hv'
        exact hcon ⟨v, hv, hv'⟩
      have h2 := Finset.card_le_card hsub
      have h3 := card_cover_le (addedEdges G (modelGraph cls partner))
      have h4 := (hsz (partner x)).1
      omega
    obtain ⟨v, hv, hvc⟩ := h1
    have h2 := hbal v
    have h3 : ((addedEdges G (modelGraph cls partner)).filter fun e => v ∈ e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hve
      exact hvc (mem_cover.mpr ⟨e, he, hve⟩)
    rw [h3, Finset.card_empty, zero_add, mem_classOf.mp hv, partner_involutive x] at h2
    omega
  have hsum := sum_card_classOf cls
  rw [hV] at hsum
  have hconst : ∑ _x : Fin r × Bool, d = 2 * d * r := by
    simp [Fintype.card_prod]
    ring
  have h := (Finset.sum_eq_sum_iff_of_le (fun x _ => hge x)).mp (hconst.trans hsum.symm)
  exact fun x => (h x (Finset.mem_univ x)).symm

/-- With all classes of size `d` there are as many missing edges as added edges. -/
lemma card_missing_eq (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) (cls : V → Fin r × Bool)
    (hcls : ∀ x, (classOf cls x).card = d) :
    (missingEdges G (modelGraph cls partner)).card
      = (addedEdges G (modelGraph cls partner)).card := by
  have h := (editBalance r V G d hreg hV cls).2
  simp only [hcls, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h2 : r * d ^ 2 = r * (d * d) := by ring
  omega

/-- With all classes of the same size the total charge is zero. -/
lemma chargeSum_univ_eq_zero (cls : V → Fin r × Bool) {d : ℕ}
    (hcls : ∀ x, (classOf cls x).card = d) : chargeSum cls Finset.univ = 0 := by
  funext j
  unfold chargeSum
  rw [Finset.sum_apply]
  have h1 : ∀ v, charge (cls v) j
      = (if cls v = (j, true) then (1 : ℤ) else 0) - (if cls v = (j, false) then 1 else 0) := by
    intro v
    rcases cls v with ⟨i, b⟩
    unfold charge
    cases b <;> by_cases hij : i = j <;> simp [hij]
  have h2 : ∀ x : Fin r × Bool,
      ∑ v, (if cls v = x then (1 : ℤ) else 0) = ((classOf cls x).card : ℤ) := by
    intro x
    have hx : (Finset.univ.filter fun v => cls v = x) = classOf cls x := by
      ext v
      simp [mem_classOf]
    rw [Finset.sum_boole, hx]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib, h2, h2, hcls, hcls]
  simp

/-! ### Charges of the changed edges -/

lemma charge_add_eq_zero_iff (x y : Fin r × Bool) : charge x + charge y = 0 ↔ y = partner x := by
  constructor
  · intro h
    rcases x with ⟨i, b⟩
    rcases y with ⟨i', b'⟩
    have hi := congrFun h i
    simp only [Pi.add_apply, charge, Pi.zero_apply, ite_true] at hi
    by_cases hii : i' = i
    · subst hii
      cases b <;> cases b' <;> simp_all [partner]
    · exfalso
      simp only [hii, ↓reduceIte, add_zero] at hi
      cases b <;> simp at hi
  · rintro rfl
    rw [charge_partner]
    simp

lemma cover_singleton_mk (u v : V) : cover ({s(u, v)} : Finset (Sym2 V)) = {u, v} := by
  rw [cover, Finset.singleton_biUnion, Sym2.toFinset_mk_eq]

lemma chargeSum_cover_singleton (cls : V → Fin r × Bool) {u v : V} (huv : u ≠ v) :
    chargeSum cls (cover {s(u, v)}) = charge (cls u) + charge (cls v) := by
  rw [cover_singleton_mk, chargeSum, Finset.sum_pair huv]

/-- A missing edge has two ends and charge zero. -/
lemma chargeSum_missing {G : SimpleGraph V} {cls : V → Fin r × Bool} {e : Sym2 V}
    (he : e ∈ missingEdges G (modelGraph cls partner)) :
    (cover {e}).card = 2 ∧ chargeSum cls (cover {e}) = 0 := by
  rw [mem_missingEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (modelGraph cls partner).Adj u v := he.1
    have huv : u ≠ v := hadj.ne
    refine ⟨?_, ?_⟩
    · rw [cover_singleton_mk, Finset.card_pair huv]
    · rw [chargeSum_cover_singleton cls huv, charge_add_eq_zero_iff]
      exact modelGraph_partner_adj.mp hadj

/-- An added edge has two ends and nonzero charge. -/
lemma chargeSum_added {G : SimpleGraph V} {cls : V → Fin r × Bool} {e : Sym2 V}
    (he : e ∈ addedEdges G (modelGraph cls partner)) :
    (cover {e}).card = 2 ∧ chargeSum cls (cover {e}) ≠ 0 := by
  rw [mem_addedEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he.1
    have huv : u ≠ v := hadj.ne
    refine ⟨?_, ?_⟩
    · rw [cover_singleton_mk, Finset.card_pair huv]
    · rw [chargeSum_cover_singleton cls huv, Ne, charge_add_eq_zero_iff]
      intro h
      exact he.2 (modelGraph_partner_adj.mpr h)

/-! ### The changed edges and the edits with one edge -/

lemma edgesIn_symmDiff (G K : SimpleGraph V) :
    edgesIn (symmDiff G K) Finset.univ = addedEdges G K ∪ missingEdges G K := by
  ext e
  rw [mem_edgesIn, Finset.mem_union, mem_addedEdges, mem_missingEdges,
    Edit.mem_edgeSet_symmDiff]
  simp only [Finset.mem_univ, implies_true, and_true]
  tauto

lemma disjoint_added_missing (G K : SimpleGraph V) :
    Disjoint (addedEdges G K) (missingEdges G K) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact (mem_addedEdges.mp h1).2 (mem_missingEdges.mp h2).1

lemma card_changed (G K : SimpleGraph V) :
    (addedEdges G K ∪ missingEdges G K).card
      = (addedEdges G K).card + (missingEdges G K).card :=
  Finset.card_union_of_disjoint (disjoint_added_missing G K)

/-- Every edit is a set of changed edges. -/
lemma editFam_subset_powerset (G K : SimpleGraph V) :
    editFam G K ⊆ (addedEdges G K ∪ missingEdges G K).powerset := by
  rw [← edgesIn_symmDiff, editFam, matchFam]
  exact Finset.filter_subset _ _

/-- The edits with one edge are the changed edges. -/
lemma filter_card_one (G K : SimpleGraph V) :
    (editFam G K).filter (fun S => S.card = 1)
      = (addedEdges G K ∪ missingEdges G K).image fun e => ({e} : Finset (Sym2 V)) := by
  ext S
  rw [Finset.mem_filter, Finset.mem_image, editFam, ← edgesIn_symmDiff]
  constructor
  · rintro ⟨hS, hc⟩
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc
    refine ⟨e, ?_, rfl⟩
    rw [mem_edgesIn]
    exact (mem_matchFam.mp hS).1 e (Finset.mem_singleton_self e)
  · rintro ⟨e, he, rfl⟩
    refine ⟨?_, Finset.card_singleton e⟩
    rw [mem_matchFam]
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [Finset.mem_singleton] at hf
      subst hf
      exact mem_edgesIn.mp he
    · intro f hf g hg hfg
      rw [Finset.mem_singleton] at hf hg
      exact absurd (hf.trans hg.symm) hfg

lemma editSign_singleton (K : SimpleGraph V) (e : Sym2 V) :
    editSign K {e} = if e ∈ K.edgeSet then -1 else 1 := by
  unfold editSign
  rw [Finset.filter_singleton]
  split_ifs <;> simp

lemma editSign_empty (K : SimpleGraph V) : editSign K ∅ = 1 := by
  simp [editSign]

lemma editSign_cast_le_one (K : SimpleGraph V) (S : Finset (Sym2 V)) :
    ((editSign K S : ℤ) : ℝ) ≤ 1 := by
  unfold editSign
  rcases neg_one_pow_eq_or (R := ℤ) (S.filter fun e => e ∈ K.edgeSet).card with h | h <;>
    rw [h] <;> norm_num

end Structure

end FirstScale

end Fixed

end UpperMatching
