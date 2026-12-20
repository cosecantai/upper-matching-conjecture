import UpperMatching.Fixed.Results
import UpperMatching.Fixed.Loss.MatchPoly
import UpperMatching.Fixed.Loss.Fourier

/-!
# Lemma 6.7: the edit series as an average of `T z^{-b} W(z)` over the finite torus

`proof.md`, lines 795–812 ((D.12), the definition of `W`, the main term of (D.13)).

For a paired labelling `cls : V → Fin r × Bool` with complete model `K`:

* `chg G cls` is the set `ℰ = E_+ ∪ E_-` of changed edges (`mem_chg`, `card_chg`);
  `editFam G K = mfam (chg G cls)` (`editFam_eq`);
* `qe cls e` is the charge `q(e)` of an edge; it vanishes on the edges of the model
  (`qe_model`), and for an added edge it is `q(x) + q(y)` for two classes that are not partners
  (`qe_added`); the charge of the ends of a matching is the sum of the charges of its edges
  (`chargeSum_cover`);
* `wgt cls d θ e = ε_e z^{q(e)} / d` is the weight `w_e(z)` of the source, and
  `mpoly (wgt cls d θ) (chg G cls)` is `W(z)`;
* `editSeries_eq_avg`: `editSeries = M^{-r} ∑_k T(θ_k) z_k^{-b} W(z_k)` over the grid, for
  `M > 2 |V| + 2 L`;
* `editSeries_le_avg`: hence `editSeries ≤ M^{-r} ∑_k T(θ_k) |W(z_k)|`, since `T ≥ 0`;
* the consequences of (D.12) that are used: `edge_balance` (`| |E_+| - |E_-| | ≤ r C²`),
  `card_missing_at_add` (the missing edges at `v` and the partner degree of `v` add up to the
  size of the partner class), `card_added_at_le` (at most `d` added edges at a vertex).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Loss

section Edits

variable {V : Type} [Fintype V] {r : ℕ}

/-- The set `ℰ` of changed edges, for the complete model of a paired labelling. -/
noncomputable def chg (G : SimpleGraph V) (cls : V → Fin r × Bool) : Finset (Sym2 V) :=
  edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ

lemma editFam_eq (G : SimpleGraph V) (cls : V → Fin r × Bool) :
    editFam G (modelGraph cls partner) = mfam (chg G cls) := rfl

lemma mem_chg {G : SimpleGraph V} {cls : V → Fin r × Bool} {e : Sym2 V} :
    e ∈ chg G cls ↔ e ∈ addedEdges G (modelGraph cls partner)
      ∨ e ∈ missingEdges G (modelGraph cls partner) := by
  rw [chg, mem_edgesIn, mem_addedEdges, mem_missingEdges, symmDiff_def, SimpleGraph.edgeSet_sup,
    SimpleGraph.edgeSet_sdiff, SimpleGraph.edgeSet_sdiff]
  simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_univ, implies_true, and_true]

lemma chg_filter_model (G : SimpleGraph V) (cls : V → Fin r × Bool) :
    (chg G cls).filter (fun e => e ∈ (modelGraph cls partner).edgeSet)
      = missingEdges G (modelGraph cls partner) := by
  ext e
  rw [Finset.mem_filter, mem_chg, mem_addedEdges, mem_missingEdges]
  tauto

lemma chg_filter_not_model (G : SimpleGraph V) (cls : V → Fin r × Bool) :
    (chg G cls).filter (fun e => e ∉ (modelGraph cls partner).edgeSet)
      = addedEdges G (modelGraph cls partner) := by
  ext e
  rw [Finset.mem_filter, mem_chg, mem_addedEdges, mem_missingEdges]
  tauto

lemma card_chg (G : SimpleGraph V) (cls : V → Fin r × Bool) :
    (chg G cls).card = (addedEdges G (modelGraph cls partner)).card
      + (missingEdges G (modelGraph cls partner)).card := by
  rw [← chg_filter_model, ← chg_filter_not_model, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-! ### Charges -/

/-- The charge `q(e)` of a pair: the sum of the charges of its ends. -/
noncomputable def qe (cls : V → Fin r × Bool) (e : Sym2 V) : Fin r → ℤ :=
  chargeSum cls e.toFinset

lemma charge_partner (x : Fin r × Bool) : charge (partner x) = -charge x := by
  funext j
  obtain ⟨i, b⟩ := x
  cases b <;> by_cases h : i = j <;> simp [charge, partner, h]

lemma qe_mk (cls : V → Fin r × Bool) {u w : V} (h : u ≠ w) :
    qe cls s(u, w) = charge (cls u) + charge (cls w) := by
  rw [qe, chargeSum, Sym2.toFinset_mk_eq, Finset.sum_pair h]

/-- The charge of an edge of the model is zero. -/
lemma qe_model {cls : V → Fin r × Bool} {e : Sym2 V}
    (he : e ∈ (modelGraph cls partner).edgeSet) : qe cls e = 0 := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [SimpleGraph.mem_edgeSet] at he
    have hne := he.ne
    rw [modelGraph_partner_adj] at he
    rw [qe_mk cls hne, he, charge_partner, add_neg_cancel]

/-- The charge of an added edge is `q(x) + q(y)` for two classes that are not partners. -/
lemma qe_added {G : SimpleGraph V} {cls : V → Fin r × Bool} {e : Sym2 V}
    (he : e ∈ addedEdges G (modelGraph cls partner)) :
    ∃ x y : Fin r × Bool, y ≠ partner x ∧ qe cls e = charge x + charge y := by
  rw [mem_addedEdges] at he
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨h1, h2⟩ := he
    rw [SimpleGraph.mem_edgeSet] at h1 h2
    exact ⟨cls u, cls w, fun h => h2 (modelGraph_partner_adj.mpr h), qe_mk cls h1.ne⟩

/-- The charge of the ends of a matching is the sum of the charges of its edges. -/
lemma chargeSum_cover (cls : V → Fin r × Bool) {S : Finset (Sym2 V)}
    (hS : PairwiseDisjointEdges S) : chargeSum cls (cover S) = ∑ e ∈ S, qe cls e := by
  unfold qe chargeSum cover
  rw [Finset.sum_biUnion]
  intro e he f hf hef
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  rw [Sym2.mem_toFinset] at hv hv'
  exact hS e he f hf hef v hv hv'

/-! ### The weights `w_e(z)` and the function `W(z)` -/

/-- `w_e(z) = ε_e z^{q(e)} / d`. -/
noncomputable def wgt (cls : V → Fin r × Bool) (d : ℕ) (θ : Fin r → ℝ) (e : Sym2 V) : ℂ :=
  (if e ∈ (modelGraph cls partner).edgeSet then -1 else 1) * chi θ (qe cls e) * ((d : ℂ))⁻¹

lemma norm_wgt (cls : V → Fin r × Bool) (d : ℕ) (θ : Fin r → ℝ) (e : Sym2 V) :
    ‖wgt cls d θ e‖ = ((d : ℝ))⁻¹ := by
  unfold wgt
  rw [norm_mul, norm_mul, norm_chi, norm_inv, Complex.norm_natCast]
  split_ifs <;> simp

lemma prod_wgt (cls : V → Fin r × Bool) (d : ℕ) (θ : Fin r → ℝ) (S : Finset (Sym2 V)) :
    ∏ e ∈ S, wgt cls d θ e
      = (((editSign (modelGraph cls partner) S : ℝ)) : ℂ) * (((((d : ℝ))⁻¹ ^ S.card : ℝ)) : ℂ)
        * chi θ (∑ e ∈ S, qe cls e) := by
  unfold wgt
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, chi_sum, editSign]
  push_cast
  ring

/-- **The edit series as an average over the grid**: `⟨T(z) z^{-b} W(z)⟩`. -/
theorem editSeries_eq_avg (G : SimpleGraph V) (cls : V → Fin r × Bool) (d L : ℕ) {M : ℕ}
    (hM : 2 * Fintype.card V + 2 * L < M) :
    (editSeries G cls d L : ℂ)
      = ((M : ℂ) ^ r)⁻¹ * ∑ k ∈ grid r M, (Tfun L (ang M k) : ℂ)
          * (chi (ang M k) (-chargeSum cls Finset.univ)
            * mpoly (wgt cls d (ang M k)) (chg G cls)) := by
  have hM0 : 0 < M := by omega
  unfold editSeries
  rw [editFam_eq, Complex.ofReal_sum]
  have h1 : ∀ S ∈ mfam (chg G cls),
      (((editSign (modelGraph cls partner) S : ℝ) * ((d : ℝ))⁻¹ ^ S.card
          * tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S)) : ℝ) : ℂ)
        = ((M : ℂ) ^ r)⁻¹ * ∑ k ∈ grid r M, (Tfun L (ang M k) : ℂ)
            * (chi (ang M k) (-chargeSum cls Finset.univ)
              * ∏ e ∈ S, wgt cls d (ang M k) e) := by
    intro S hS
    have hP := (mem_mfam.mp hS).2
    have hw : ∀ j, |(chargeSum cls Finset.univ - chargeSum cls (cover S)) j| + 2 * L < M := by
      intro j
      have e1 : |chargeSum cls Finset.univ j| ≤ (Fintype.card V : ℤ) := by
        have := abs_sum_charge_le (Finset.univ : Finset V) cls j
        rwa [Finset.card_univ] at this
      have e2 : |chargeSum cls (cover S) j| ≤ (Fintype.card V : ℤ) :=
        (abs_sum_charge_le (cover S) cls j).trans (by exact_mod_cast Finset.card_le_univ _)
      have e4 : |(chargeSum cls Finset.univ - chargeSum cls (cover S)) j|
          ≤ |chargeSum cls Finset.univ j| + |chargeSum cls (cover S) j| := by
        rw [Pi.sub_apply]
        exact abs_sub _ _
      have e5 : (2 * Fintype.card V + 2 * L : ℤ) < M := by exact_mod_cast hM
      linarith
    rw [Complex.ofReal_mul, tcoef_eq_avg hM0 _ hw, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [prod_wgt, neg_sub, chargeSum_cover cls hP, sub_eq_add_neg, add_comm, chi_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold mpoly
  rw [Finset.mul_sum, Finset.mul_sum]

/-- Since `T ≥ 0` and `|z^{-b}| = 1`: `editSeries ≤ ⟨T |W|⟩`. -/
theorem editSeries_le_avg (G : SimpleGraph V) (cls : V → Fin r × Bool) (d L : ℕ) {M : ℕ}
    (hM : 2 * Fintype.card V + 2 * L < M) :
    editSeries G cls d L
      ≤ ((M : ℝ) ^ r)⁻¹ * ∑ k ∈ grid r M,
          Tfun L (ang M k) * ‖mpoly (wgt cls d (ang M k)) (chg G cls)‖ := by
  have h := editSeries_eq_avg G cls d L hM
  have h1 : ((M : ℂ) ^ r)⁻¹ = ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h1] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at h2
  rw [h2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  rw [Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Tfun_nonneg _ _)
  calc (chi (ang M k) (-chargeSum cls Finset.univ)
          * mpoly (wgt cls d (ang M k)) (chg G cls)).re
      ≤ ‖chi (ang M k) (-chargeSum cls Finset.univ)
          * mpoly (wgt cls d (ang M k)) (chg G cls)‖ := Complex.re_le_norm _
    _ = ‖mpoly (wgt cls d (ang M k)) (chg G cls)‖ := by rw [norm_mul, norm_chi, one_mul]

/-! ### The consequences of (D.12) -/

lemma sum_card_classOf (cls : V → Fin r × Bool) :
    ∑ j : Fin r, ((classOf cls (j, true)).card + (classOf cls (j, false)).card)
      = Fintype.card V := by
  have h := Finset.card_eq_sum_card_fiberwise (f := cls) (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin r × Bool))) (fun v _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.sum_prod_type] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  unfold classOf
  congr

/-- `| ∑_j |X_j^+| |X_j^-| - r d² | ≤ r C²` when all classes have `d ± C` vertices and the
total is `2 d r`. -/
lemma abs_sum_prod_sub_le {d C : ℕ} (cls : V → Fin r × Bool) (hV : Fintype.card V = 2 * d * r)
    (hsz : CellSizes cls d C) :
    |(∑ j : Fin r, ((classOf cls (j, true)).card : ℤ) * (classOf cls (j, false)).card)
        - r * (d : ℤ) ^ 2| ≤ r * (C : ℤ) ^ 2 := by
  have hsum : ∑ j : Fin r, (((classOf cls (j, true)).card : ℤ) + (classOf cls (j, false)).card)
      = 2 * d * r := by
    have h := sum_card_classOf cls
    rw [hV] at h
    exact_mod_cast h
  have h1 : (∑ j : Fin r, ((classOf cls (j, true)).card : ℤ) * (classOf cls (j, false)).card)
        - r * (d : ℤ) ^ 2
      = ∑ j : Fin r, (((classOf cls (j, true)).card : ℤ) - d)
          * (((classOf cls (j, false)).card : ℤ) - d) := by
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        (((classOf cls (j, true)).card : ℤ) - d) * (((classOf cls (j, false)).card : ℤ) - d)
          = ((classOf cls (j, true)).card : ℤ) * (classOf cls (j, false)).card
            - d * (((classOf cls (j, true)).card : ℤ) + (classOf cls (j, false)).card)
            + (d : ℤ) ^ 2 := fun j _ => by ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3 : ∀ x : Fin r × Bool, |((classOf cls x).card : ℤ) - d| ≤ C := by
    intro x
    obtain ⟨a, b⟩ := hsz x
    rw [abs_le]
    constructor <;> omega
  calc ∑ j : Fin r, |(((classOf cls (j, true)).card : ℤ) - d)
          * (((classOf cls (j, false)).card : ℤ) - d)|
      ≤ ∑ _j : Fin r, (C : ℤ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, sq]
        exact mul_le_mul (h3 _) (h3 _) (abs_nonneg _) (Int.natCast_nonneg _)
    _ = r * (C : ℤ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **(D.12), first part**: `| |E_+| - |E_-| | ≤ r C²`. -/
lemma edge_balance {G : SimpleGraph V} [DecidableRel G.Adj] {d C : ℕ}
    (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) (cls : V → Fin r × Bool)
    (hsz : CellSizes cls d C) :
    (missingEdges G (modelGraph cls partner)).card
        ≤ (addedEdges G (modelGraph cls partner)).card + r * C ^ 2
      ∧ (addedEdges G (modelGraph cls partner)).card
        ≤ (missingEdges G (modelGraph cls partner)).card + r * C ^ 2 := by
  have h := (editBalance r V G d hreg hV cls).2
  have h1 := abs_sum_prod_sub_le cls hV hsz
  rw [abs_le] at h1
  have h2 : ((missingEdges G (modelGraph cls partner)).card : ℤ) + r * (d : ℤ) ^ 2
      = (addedEdges G (modelGraph cls partner)).card
        + ∑ j : Fin r, ((classOf cls (j, true)).card : ℤ) * (classOf cls (j, false)).card := by
    exact_mod_cast h
  constructor
  · have : ((missingEdges G (modelGraph cls partner)).card : ℤ)
        ≤ (addedEdges G (modelGraph cls partner)).card + r * (C : ℤ) ^ 2 := by linarith [h1.2]
    exact_mod_cast this
  · have : ((addedEdges G (modelGraph cls partner)).card : ℤ)
        ≤ (missingEdges G (modelGraph cls partner)).card + r * (C : ℤ) ^ 2 := by linarith [h1.1]
    exact_mod_cast this

/-- The missing edges at `v` and the partner degree of `v` add up to the size of the partner
class of `v`. -/
lemma card_missing_at_add (G : SimpleGraph V) (cls : V → Fin r × Bool) (v : V) :
    (star (missingEdges G (modelGraph cls partner)) v).card + partnerDeg G cls v
      = (classOf cls (partner (cls v))).card := by
  have h0 : (star (missingEdges G (modelGraph cls partner)) v).card
      = ((classOf cls (partner (cls v))).filter fun u => ¬G.Adj v u).card := by
    rw [← Edit.card_missing_at]
    rfl
  have h := Finset.card_filter_add_card_filter_not (s := classOf cls (partner (cls v)))
    (fun u => G.Adj v u)
  have h' : partnerDeg G cls v
      = ((classOf cls (partner (cls v))).filter fun u => G.Adj v u).card := by
    unfold partnerDeg
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classOf]
    exact and_comm
  omega

/-- A vertex of a `d`-regular graph is in at most `d` added edges. -/
lemma card_added_at_le {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (cls : V → Fin r × Bool) (v : V) :
    (star (addedEdges G (modelGraph cls partner)) v).card ≤ d := by
  have h0 := Edit.card_added_at G cls v
  have h1 : star (addedEdges G (modelGraph cls partner)) v
      = (addedEdges G (modelGraph cls partner)).filter fun e => v ∈ e := rfl
  rw [h1, h0]
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [← Edit.degree_eq_card_filter, hreg v]

end Edits

end Loss

end Fixed

end UpperMatching
