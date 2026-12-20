import UpperMatching.Interior.Assembly

/-!
# Lemma 4.6 (bounded-deletion probabilities): partition functions under deletion

Basic facts about the partition functions `Inst.Z y S` of the graphs `G - S` and the free
probabilities `Inst.freeProb y S v` (`proof.md`, C.5, lines 406–428):

* `nbr Γ S v`: the neighbours of `v` outside `S`;
* `Z_rec`, `freeProb_rec`: the vertex recursion (C.10);
* `wsum Γ y L F`: the total weight of the matchings of `G` that contain the edges `L` and leave
  the vertices `F` free, and `wsum_eq`: it is `y^{|L|} Z(cover L ∪ F)`;
* `expect_subset`, `expect_subset_freeDeg`, `expect_freeDeg`: the expectations in the statements
  in terms of `wsum`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching.Deletion

variable (Γ : Inst) (y : ℝ)

/-- The neighbours of `v` outside `S`. -/
noncomputable def nbr (S : Finset Γ.V) (v : Γ.V) : Finset Γ.V :=
  Finset.univ.filter fun w => Γ.G.Adj v w ∧ w ∉ S

variable {Γ}

lemma mem_nbr {S : Finset Γ.V} {v w : Γ.V} : w ∈ nbr Γ S v ↔ Γ.G.Adj v w ∧ w ∉ S := by
  simp [nbr]

lemma mem_nbr_empty {v w : Γ.V} : w ∈ nbr Γ ∅ v ↔ Γ.G.Adj v w := by
  simp [nbr]

lemma nbr_subset (S : Finset Γ.V) (v : Γ.V) : nbr Γ S v ⊆ nbr Γ ∅ v := by
  intro w hw
  rw [mem_nbr] at hw
  exact mem_nbr_empty.mpr hw.1

lemma card_nbr_empty (v : Γ.V) : (nbr Γ ∅ v).card = Γ.d := by
  have h := Γ.hreg.degree_eq v
  rw [← h, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [mem_nbr_empty]

lemma card_nbr_le (S : Finset Γ.V) (v : Γ.V) : (nbr Γ S v).card ≤ Γ.d := by
  rw [← card_nbr_empty v]
  exact Finset.card_le_card (nbr_subset S v)

lemma notMem_nbr_self (S : Finset Γ.V) (v : Γ.V) : v ∉ nbr Γ S v := fun h =>
  (mem_nbr.mp h).1.ne rfl

/-! ### The vertex recursion (C.10) -/

/-- The vertex recursion for the partition function: a matching of `G - S` leaves `v` free or
contains an edge `vw`. -/
lemma Z_rec {S : Finset Γ.V} {v : Γ.V} (hv : v ∉ S) :
    Γ.Z y S = Γ.Z y (insert v S)
      + y * ∑ w ∈ nbr Γ S v, Γ.Z y (insert w (insert v S)) := by
  have hv' : v ∈ Sᶜ := Finset.mem_compl.mpr hv
  have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval y)
    (matchPoly_erase Γ.G hv')
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.map_sum, Polynomial.eval_finsetSum] at h
  have e1 : Sᶜ.erase v = (insert v S)ᶜ := (Finset.compl_insert).symm
  have e2 : ∀ inst : DecidablePred (Γ.G.Adj v),
      @Finset.filter _ (Γ.G.Adj v) inst (Sᶜ.erase v) = nbr Γ S v := by
    intro inst
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_compl, mem_nbr]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.ne', h2⟩, h1⟩
  rw [Γ.Z_eq_eval, h, e2, e1, ← Γ.Z_eq_eval]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Γ.Z_eq_eval, Finset.compl_insert, Finset.compl_insert, e1]

lemma Z_insert_le (hy : 0 ≤ y) (S : Finset Γ.V) (v : Γ.V) : Γ.Z y (insert v S) ≤ Γ.Z y S := by
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
  · rw [Z_rec y hv]
    have : 0 ≤ y * ∑ w ∈ nbr Γ S v, Γ.Z y (insert w (insert v S)) :=
      mul_nonneg hy (Finset.sum_nonneg fun w _ => (Γ.Z_pos hy _).le)
    linarith

/-- The recursion as an inequality: the matchings that cover `v`. -/
lemma Z_rec_le (hy : 0 ≤ y) {S : Finset Γ.V} {v : Γ.V} (hv : v ∉ S) :
    y * ∑ w ∈ nbr Γ S v, Γ.Z y (insert w (insert v S)) ≤ Γ.Z y S := by
  rw [Z_rec y hv]
  have := Γ.Z_pos hy (insert v S)
  linarith

lemma freeProb_pos (hy : 0 ≤ y) (S : Finset Γ.V) (v : Γ.V) : 0 < Γ.freeProb y S v :=
  div_pos (Γ.Z_pos hy _) (Γ.Z_pos hy _)

lemma freeProb_le_one (hy : 0 ≤ y) (S : Finset Γ.V) (v : Γ.V) : Γ.freeProb y S v ≤ 1 :=
  (div_le_one (Γ.Z_pos hy S)).mpr (Z_insert_le y hy S v)

/-- The vertex recursion (C.10): `p_S(v) (1 + y ∑_{w ∼ v, w ∉ S} p_{S+v}(w)) = 1`. -/
lemma freeProb_rec (hy : 0 ≤ y) {S : Finset Γ.V} {v : Γ.V} (hv : v ∉ S) :
    Γ.freeProb y S v * (1 + y * ∑ w ∈ nbr Γ S v, Γ.freeProb y (insert v S) w) = 1 := by
  unfold Inst.freeProb
  have h := Z_rec y hv
  have hS := Γ.Z_pos hy S
  have hvS := Γ.Z_pos hy (insert v S)
  rw [← Finset.sum_div]
  field_simp
  linarith

/-! ### Matchings containing given edges and missing given vertices -/

variable (Γ)

/-- The total weight of the matchings of `G` that contain the edges `L` and leave the vertices
of `F` free. -/
noncomputable def wsum (L : Finset (Sym2 Γ.V)) (F : Finset Γ.V) : ℝ :=
  ∑ M ∈ matchFam Γ.G Finset.univ,
    y ^ M.card * (if L ⊆ M ∧ Disjoint F (cover M) then 1 else 0)

variable {Γ}

lemma wsum_nonneg (hy : 0 ≤ y) (L : Finset (Sym2 Γ.V)) (F : Finset Γ.V) : 0 ≤ wsum Γ y L F :=
  Finset.sum_nonneg fun M _ => mul_nonneg (pow_nonneg hy _) (by split_ifs <;> norm_num)

lemma cover_mono {V : Type*} {L M : Finset (Sym2 V)} (h : L ⊆ M) : cover L ⊆ cover M :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Removing the edges `L` from the matchings that contain `L` and miss `F`: the weight is
`y^{|L|}` times the partition function of the graph without the ends of `L` and without `F`. -/
lemma wsum_eq {L : Finset (Sym2 Γ.V)} (hL : L ∈ matchFam Γ.G Finset.univ) {F : Finset Γ.V}
    (hF : Disjoint F (cover L)) :
    wsum Γ y L F = y ^ L.card * Γ.Z y (cover L ∪ F) := by
  unfold wsum Inst.Z
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hL' := mem_matchFam.mp hL
  refine Finset.sum_nbij' (fun M => M \ L) (fun N => N ∪ L) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hM, hLM, hFM⟩ := Finset.mem_filter.mp hM
    have hM' := mem_matchFam.mp hM
    refine mem_matchFam.mpr ⟨fun e he => ?_, fun e he f hf => ?_⟩
    · obtain ⟨heM, heL⟩ := Finset.mem_sdiff.mp he
      refine ⟨(hM'.1 e heM).1, fun v hv => ?_⟩
      rw [Finset.mem_compl, Finset.mem_union, not_or]
      refine ⟨fun hvL => ?_, fun hvF => ?_⟩
      · obtain ⟨f, hf, hvf⟩ := mem_cover.mp hvL
        exact hM'.2 e heM f (hLM hf) (fun h => heL (h ▸ hf)) v hv hvf
      · exact Finset.disjoint_left.mp hFM hvF (mem_cover.mpr ⟨e, heM, hv⟩)
    · exact hM'.2 e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1
  · intro N hN
    have hN' := mem_matchFam.mp hN
    have hNv : ∀ e ∈ N, ∀ v ∈ e, v ∉ cover L ∧ v ∉ F := fun e he v hv => by
      have := (hN'.1 e he).2 v hv
      rwa [Finset.mem_compl, Finset.mem_union, not_or] at this
    refine Finset.mem_filter.mpr ⟨mem_matchFam.mpr ⟨fun e he => ?_, fun e he f hf hef v hve hvf => ?_⟩,
      Finset.subset_union_right, ?_⟩
    · rcases Finset.mem_union.mp he with he | he
      · exact ⟨(hN'.1 e he).1, fun v _ => Finset.mem_univ v⟩
      · exact ⟨(hL'.1 e he).1, fun v _ => Finset.mem_univ v⟩
    · rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
      · exact hN'.2 e he f hf hef v hve hvf
      · exact (hNv e he v hve).1 (mem_cover.mpr ⟨f, hf, hvf⟩)
      · exact (hNv f hf v hvf).1 (mem_cover.mpr ⟨e, he, hve⟩)
      · exact hL'.2 e he f hf hef v hve hvf
    · rw [Finset.disjoint_left]
      intro v hvF hvc
      obtain ⟨e, he, hve⟩ := mem_cover.mp hvc
      rcases Finset.mem_union.mp he with he | he
      · exact (hNv e he v hve).2 hvF
      · exact Finset.disjoint_left.mp hF hvF (mem_cover.mpr ⟨e, he, hve⟩)
  · intro M hM
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hM).2.1
  · intro N hN
    have hN' := mem_matchFam.mp hN
    refine Finset.union_sdiff_cancel_right ?_
    rw [Finset.disjoint_left]
    intro e he heL
    induction e using Sym2.ind with
    | _ a b =>
      have := (hN'.1 _ he).2 a (Sym2.mem_mk_left a b)
      rw [Finset.mem_compl, Finset.mem_union, not_or] at this
      exact this.1 (mem_cover.mpr ⟨_, heL, Sym2.mem_mk_left a b⟩)
  · intro M hM
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hM).2.1]

lemma wsum_eq_zero_of_not_disjoint {L : Finset (Sym2 Γ.V)} {F : Finset Γ.V}
    (h : ¬ Disjoint F (cover L)) : wsum Γ y L F = 0 := by
  refine Finset.sum_eq_zero fun M _ => ?_
  have hn : ¬ (L ⊆ M ∧ Disjoint F (cover M)) := by
    rintro ⟨h1, h2⟩
    exact h (Finset.disjoint_of_subset_right (cover_mono h1) h2)
  simp only [hn, ↓reduceIte, mul_zero]

lemma wsum_eq_zero_of_notMem {L : Finset (Sym2 Γ.V)} {F : Finset Γ.V}
    (h : L ∉ matchFam Γ.G Finset.univ) : wsum Γ y L F = 0 := by
  refine Finset.sum_eq_zero fun M hM => ?_
  have hn : ¬ (L ⊆ M ∧ Disjoint F (cover M)) := by
    rintro ⟨h1, -⟩
    have hM' := mem_matchFam.mp hM
    exact h (mem_matchFam.mpr ⟨fun e he => hM'.1 e (h1 he),
      fun e he f hf => hM'.2 e (h1 he) f (h1 hf)⟩)
  simp only [hn, ↓reduceIte, mul_zero]

/-- The general bound: the weight is at most `y^{|L|} Z(cover L ∪ F)` whenever `L` is a
matching. -/
lemma wsum_le (hy : 0 ≤ y) {L : Finset (Sym2 Γ.V)} (hL : L ∈ matchFam Γ.G Finset.univ)
    (F : Finset Γ.V) : wsum Γ y L F ≤ y ^ L.card * Γ.Z y (cover L ∪ F) := by
  by_cases hF : Disjoint F (cover L)
  · exact (wsum_eq y hL hF).le
  · rw [wsum_eq_zero_of_not_disjoint y hF]
    exact mul_nonneg (pow_nonneg hy _) (Γ.Z_pos hy _).le

lemma singleton_mem_matchFam {u v : Γ.V} (h : Γ.G.Adj u v) :
    ({s(u, v)} : Finset (Sym2 Γ.V)) ∈ matchFam Γ.G Finset.univ := by
  refine mem_matchFam.mpr ⟨fun e he => ?_, fun e he f hf hef => ?_⟩
  · rw [Finset.mem_singleton] at he
    subst he
    exact ⟨h, fun v _ => Finset.mem_univ v⟩
  · rw [Finset.mem_singleton] at he hf
    exact absurd (he.trans hf.symm) hef

lemma cover_singleton (u v : Γ.V) : cover ({s(u, v)} : Finset (Sym2 Γ.V)) = {u, v} := by
  ext w
  simp [mem_cover]

lemma cover_empty : cover (∅ : Finset (Sym2 Γ.V)) = ∅ := by
  simp [cover]

/-! ### Expectations -/

lemma expect_eq (f : Finset (Sym2 Γ.V) → ℝ) :
    Γ.expect y f = (∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * f M) / Γ.Z y ∅ := by
  rw [Inst.expect, Inst.Z, Finset.compl_empty]

lemma expect_subset (L : Finset (Sym2 Γ.V)) :
    Γ.expect y (fun M => if L ⊆ M then 1 else 0) = wsum Γ y L ∅ / Γ.Z y ∅ := by
  rw [expect_eq, wsum]
  simp

/-- `c_v(M)` as a sum of indicators over the neighbours of `v`. -/
lemma freeDeg_cast (M : Finset (Sym2 Γ.V)) (v : Γ.V) :
    (Γ.freeDeg M v : ℝ) = ∑ w ∈ nbr Γ ∅ v, if w ∉ cover M then (1 : ℝ) else 0 := by
  have h : (Finset.univ.filter fun w => Γ.G.Adj v w ∧ w ∉ cover M)
      = (nbr Γ ∅ v).filter fun w => w ∉ cover M := by
    ext w
    simp [mem_nbr_empty]
  rw [Inst.freeDeg, h, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

lemma expect_subset_freeDeg (L : Finset (Sym2 Γ.V)) (v : Γ.V) :
    Γ.expect y (fun M => if L ⊆ M then (Γ.freeDeg M v : ℝ) else 0)
      = (∑ w ∈ nbr Γ ∅ v, wsum Γ y L {w}) / Γ.Z y ∅ := by
  rw [expect_eq]
  congr 1
  unfold wsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases h : L ⊆ M
  · simp [h, freeDeg_cast]
  · simp [h]

lemma expect_freeDeg (v : Γ.V) :
    Γ.expect y (fun M => (Γ.freeDeg M v : ℝ)) = ∑ w ∈ nbr Γ ∅ v, Γ.freeProb y ∅ w := by
  have h := expect_subset_freeDeg y (∅ : Finset (Sym2 Γ.V)) v
  simp only [Finset.empty_subset, ↓reduceIte] at h
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [wsum_eq y (empty_mem_matchFam _) (by simp [cover_empty]), cover_empty]
  simp [Inst.freeProb]

end UpperMatching.Deletion
