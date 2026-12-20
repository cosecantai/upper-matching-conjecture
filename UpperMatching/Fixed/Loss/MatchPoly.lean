import UpperMatching.Fixed.Statements

/-!
# Lemma 6.7, part (b): the matching polynomial of a weighted set of pairs

`proof.md`, lines 814–819 (the relaxation behind (D.14)), in a self-contained form.

For a finite set `E` of pairs (`Sym2 V`) and complex weights `w`, `mpoly w E` is the weighted
matching polynomial `∑_S ∏_{e ∈ S} w e` over the sets `S ⊆ E` of pairwise disjoint pairs.  With
`E` the set of changed edges and `w_e = ε_e z^{q(e)} / d` this is the function `W(z)` of the
source.

The source compares `W` with a product by expanding the product over "relaxed" edge sets.  Here
the same comparison is made by recurrences, which is shorter to check.  Notation: `star E v`
(the members of `E` containing `v`), `del E v` (those not containing `v`), `touch E U` (those
with an end in `U`), `away E U` (those with no end in `U`), `Disj e f` (no common end).

* `mpoly_edge`: `W(E) = W(E - e) + w_e W(E - V(e))`;
* `mpoly_vertex`: `W(E) = W(E - v) + ∑_{e ∋ v} w_e W(E - V(e))`;
* `norm_mpoly_le`: `|W(E)| ≤ (1 + t)^{|E|}` when all `|w_e| ≤ t`;
* `norm_mpoly_sub_sdiff_le`: removing a set `F` of pairs changes `W` by at most
  `|F| t (1 + t)^{|E|}`;
* `norm_mpoly_step`: `|W(E)| ≤ |1 + ∑_{e ∋ v} w_e| |W(E - v)| + t² (1 + t)^{|E|} c_v(E)`, where
  `c_v(E) = collide E v` counts the ordered pairs `(e, f)` of members of `E` that meet, with
  `v ∈ e`, `v ∉ f`;
* `norm_mpoly_le_of_vertices`: the vertices of a set `U` removed one after the other;
* `norm_mpoly_le_exp`: the final bound.  If, for every vertex `v` and every `E' ⊆ E`, the factor
  `|1 + ∑_{e ∈ E', e ∋ v} w_e|` is at most `exp (∑_{e ∈ E', e ∋ v} g e)` for a real edge
  function `g ≤ t`, then for every threshold `D`

  `|W(E)| ≤ exp (∑_{e ∈ E} g e) + t² ((1 + t) e^t)^{|E|} (4 D |E| + 4 |E|² / (D + 1))`.

  The vertices of degree more than `D` (the set `J` of the source) are removed first; each costs
  at most `2 |E|` colliding pairs (`collide_le`), and there are at most `2 |E| / (D + 1)` of them
  (`card_high_mul_le`).  Then all remaining vertices are removed; the colliding pairs are now at
  most `4 D |E|` (`sum_collide_le`, `card_filter_not_disj_le`): this is the source's
  `∑_{u ∉ J} deg(u)²`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Loss

section MatchPoly

variable {V : Type*}

/-- Two pairs share no vertex. -/
def Disj (e f : Sym2 V) : Prop := ∀ v ∈ e, v ∉ f

lemma Disj.symm {e f : Sym2 V} (h : Disj e f) : Disj f e := fun v hv hv' => h v hv' hv

lemma not_disj_self (e : Sym2 V) : ¬Disj e e := by
  induction e using Sym2.ind with
  | _ a b => exact fun h => h a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)

lemma not_disj_iff {e f : Sym2 V} : ¬Disj e f ↔ ∃ v, v ∈ e ∧ v ∈ f := by
  unfold Disj
  constructor
  · intro h
    by_contra h'
    exact h fun v hv hv' => h' ⟨v, hv, hv'⟩
  · rintro ⟨v, hv, hv'⟩ h
    exact h v hv hv'

/-- The members of `E` containing `v`. -/
noncomputable def star (E : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  E.filter fun e => v ∈ e

/-- The members of `E` not containing `v`. -/
noncomputable def del (E : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  E.filter fun e => v ∉ e

/-- The members of `E` with an end in `U`. -/
noncomputable def touch (E : Finset (Sym2 V)) (U : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∃ v ∈ U, v ∈ e

/-- The members of `E` with no end in `U`. -/
noncomputable def away (E : Finset (Sym2 V)) (U : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v ∈ U, v ∉ e

lemma mem_star {E : Finset (Sym2 V)} {v : V} {e : Sym2 V} : e ∈ star E v ↔ e ∈ E ∧ v ∈ e := by
  rw [star, Finset.mem_filter]

lemma mem_del {E : Finset (Sym2 V)} {v : V} {e : Sym2 V} : e ∈ del E v ↔ e ∈ E ∧ v ∉ e := by
  rw [del, Finset.mem_filter]

lemma mem_touch {E : Finset (Sym2 V)} {U : Finset V} {e : Sym2 V} :
    e ∈ touch E U ↔ e ∈ E ∧ ∃ v ∈ U, v ∈ e := by
  rw [touch, Finset.mem_filter]

lemma mem_away {E : Finset (Sym2 V)} {U : Finset V} {e : Sym2 V} :
    e ∈ away E U ↔ e ∈ E ∧ ∀ v ∈ U, v ∉ e := by
  rw [away, Finset.mem_filter]

lemma star_subset (E : Finset (Sym2 V)) (v : V) : star E v ⊆ E := Finset.filter_subset _ _

lemma del_subset (E : Finset (Sym2 V)) (v : V) : del E v ⊆ E := Finset.filter_subset _ _

lemma away_subset (E : Finset (Sym2 V)) (U : Finset V) : away E U ⊆ E := Finset.filter_subset _ _

lemma star_mono {E E' : Finset (Sym2 V)} (h : E' ⊆ E) (v : V) : star E' v ⊆ star E v :=
  Finset.filter_subset_filter _ h

lemma sdiff_star (E : Finset (Sym2 V)) (v : V) : E \ star E v = del E v := by
  ext e
  rw [Finset.mem_sdiff, mem_star, mem_del]
  tauto

lemma card_star_add_card_del (E : Finset (Sym2 V)) (v : V) :
    (star E v).card + (del E v).card = E.card := by
  rw [← sdiff_star, Finset.card_sdiff_of_subset (star_subset E v)]
  have := Finset.card_le_card (star_subset E v)
  omega

lemma card_touch_add_card_away (E : Finset (Sym2 V)) (U : Finset V) :
    (touch E U).card + (away E U).card = E.card := by
  have h : away E U = E \ touch E U := by
    ext e
    rw [Finset.mem_sdiff, mem_touch, mem_away]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, fun ⟨_, ⟨v, hv, hve⟩⟩ => b v hv hve⟩
    · rintro ⟨a, b⟩
      exact ⟨a, fun v hv hve => b ⟨a, v, hv, hve⟩⟩
  have hsub : touch E U ⊆ E := Finset.filter_subset _ _
  rw [h, Finset.card_sdiff_of_subset hsub]
  have := Finset.card_le_card hsub
  omega

lemma sum_touch_add_sum_away (E : Finset (Sym2 V)) (U : Finset V) (g : Sym2 V → ℝ) :
    ∑ e ∈ touch E U, g e + ∑ e ∈ away E U, g e = ∑ e ∈ E, g e := by
  have hd : Disjoint (touch E U) (away E U) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨v, hv, hve⟩ := (mem_touch.mp he).2
    exact (mem_away.mp he').2 v hv hve
  have hu : touch E U ∪ away E U = E := by
    ext e
    rw [Finset.mem_union, mem_touch, mem_away]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he
      by_cases h : ∃ v ∈ U, v ∈ e
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, fun v hv hve => h ⟨v, hv, hve⟩⟩
  rw [← Finset.sum_union hd, hu]

/-- The sets of pairwise disjoint pairs inside a finite set `E` of pairs. -/
noncomputable def mfam (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter PairwiseDisjointEdges

lemma mem_mfam {E S : Finset (Sym2 V)} : S ∈ mfam E ↔ S ⊆ E ∧ PairwiseDisjointEdges S := by
  rw [mfam, Finset.mem_filter, Finset.mem_powerset]

/-- The weighted matching polynomial `∑_S ∏_{e ∈ S} w e` of a finite set of pairs. -/
noncomputable def mpoly (w : Sym2 V → ℂ) (E : Finset (Sym2 V)) : ℂ :=
  ∑ S ∈ mfam E, ∏ e ∈ S, w e

lemma mpoly_empty (w : Sym2 V → ℂ) : mpoly w ∅ = 1 := by
  have h : mfam (∅ : Finset (Sym2 V)) = {∅} := by
    ext S
    rw [mem_mfam, Finset.mem_singleton, Finset.subset_empty]
    refine ⟨fun h => h.1, ?_⟩
    rintro rfl
    exact ⟨rfl, fun e he => absurd he (Finset.notMem_empty e)⟩
  rw [mpoly, h, Finset.sum_singleton, Finset.prod_empty]

lemma mfam_filter_notMem (E : Finset (Sym2 V)) (e : Sym2 V) :
    (mfam E).filter (fun S => e ∉ S) = mfam (E.erase e) := by
  ext S
  simp only [Finset.mem_filter, mem_mfam, Finset.subset_erase]
  tauto

lemma mfam_filter_mem {E : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ E) :
    (mfam E).filter (fun S => e ∈ S) = (mfam (E.filter (Disj e))).image (insert e) := by
  ext S
  simp only [Finset.mem_filter, mem_mfam, Finset.mem_image]
  constructor
  · rintro ⟨⟨hS, hP⟩, heS⟩
    refine ⟨S.erase e, ⟨?_, ?_⟩, Finset.insert_erase heS⟩
    · intro f hf
      rw [Finset.mem_erase] at hf
      rw [Finset.mem_filter]
      exact ⟨hS hf.2, hP e heS f hf.2 (Ne.symm hf.1)⟩
    · intro f hf g hg hfg
      exact hP f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg) hfg
  · rintro ⟨S', ⟨hS', hP⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self e S'⟩
    · intro f hf
      rw [Finset.mem_insert] at hf
      rcases hf with hf | hf
      · rw [hf]
        exact he
      · exact (Finset.mem_filter.mp (hS' hf)).1
    · intro f hf g hg hfg
      rw [Finset.mem_insert] at hf hg
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · exact absurd (hf.trans hg.symm) hfg
      · rw [hf]
        exact (Finset.mem_filter.mp (hS' hg)).2
      · rw [hg]
        exact (Finset.mem_filter.mp (hS' hf)).2.symm
      · exact hP f hf g hg hfg

/-- **Edge recurrence**: a matching either avoids `e`, or consists of `e` and a matching among
the pairs disjoint from `e`. -/
lemma mpoly_edge (w : Sym2 V → ℂ) {E : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ E) :
    mpoly w E = mpoly w (E.erase e) + w e * mpoly w (E.filter (Disj e)) := by
  have hne : ∀ S ∈ mfam (E.filter (Disj e)), e ∉ S := fun S hS heS =>
    not_disj_self e (Finset.mem_filter.mp ((mem_mfam.mp hS).1 heS)).2
  unfold mpoly
  rw [← Finset.sum_filter_add_sum_filter_not (mfam E) (fun S => e ∈ S), add_comm,
    mfam_filter_notMem, mfam_filter_mem he, Finset.sum_image, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_insert (hne S hS)]
  · intro S hS S' hS' h
    have h' : insert e S = insert e S' := h
    rw [← Finset.erase_insert (hne S hS), h', Finset.erase_insert (hne S' hS')]

/-- The trivial bound: `|W(E)| ≤ (1 + t)^{|E|}`. -/
lemma norm_mpoly_le {w : Sym2 V → ℂ} {t : ℝ} (ht : 0 ≤ t) {E : Finset (Sym2 V)}
    (hw : ∀ e ∈ E, ‖w e‖ ≤ t) : ‖mpoly w E‖ ≤ (1 + t) ^ E.card := by
  calc ‖mpoly w E‖ ≤ ∑ S ∈ mfam E, ‖∏ e ∈ S, w e‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ mfam E, ∏ _e ∈ S, t := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          fun e he => hw e ((mem_mfam.mp hS).1 he)
    _ ≤ ∑ S ∈ E.powerset, ∏ _e ∈ S, t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun S _ _ => Finset.prod_nonneg fun _ _ => ht
    _ = (1 + t) ^ E.card := by rw [← Finset.prod_one_add, Finset.prod_const]

/-- Removing a set `F` of pairs changes the matching polynomial by at most
`|F| t (1 + t)^{|E|}`. -/
lemma norm_mpoly_sub_sdiff_le {w : Sym2 V → ℂ} {t : ℝ} (ht : 0 ≤ t) {E : Finset (Sym2 V)}
    (hw : ∀ e ∈ E, ‖w e‖ ≤ t) (F : Finset (Sym2 V)) (hF : F ⊆ E) :
    ‖mpoly w E - mpoly w (E \ F)‖ ≤ F.card * (t * (1 + t) ^ E.card) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert f F hf ih =>
    have hfE : f ∈ E := hF (Finset.mem_insert_self _ _)
    have hFE : F ⊆ E := (Finset.subset_insert _ _).trans hF
    have h1 : f ∈ E \ F := Finset.mem_sdiff.mpr ⟨hfE, hf⟩
    have h2 : E \ insert f F = (E \ F).erase f := by
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have h3 := mpoly_edge w h1
    have h4 : ‖w f * mpoly w ((E \ F).filter (Disj f))‖ ≤ t * (1 + t) ^ E.card := by
      rw [norm_mul]
      refine mul_le_mul (hw f hfE) ?_ (norm_nonneg _) ht
      have hsub : (E \ F).filter (Disj f) ⊆ E :=
        (Finset.filter_subset _ _).trans Finset.sdiff_subset
      exact (norm_mpoly_le ht fun e he => hw e (hsub he)).trans
        (pow_le_pow_right₀ (by linarith) (Finset.card_le_card hsub))
    have h5 : mpoly w E - mpoly w (E \ insert f F)
        = (mpoly w E - mpoly w (E \ F)) + w f * mpoly w ((E \ F).filter (Disj f)) := by
      rw [h2, h3]
      ring
    rw [h5, Finset.card_insert_of_notMem hf]
    refine (norm_add_le _ _).trans ((add_le_add (ih hFE) h4).trans (le_of_eq ?_))
    push_cast
    ring

/-- **Vertex recurrence**: for a set `F ⊆ E` of pairs all containing `v`, a matching contains
at most one member of `F`. -/
lemma mpoly_vertex (w : Sym2 V → ℂ) (v : V) {E : Finset (Sym2 V)} (F : Finset (Sym2 V))
    (hF : F ⊆ E) (hv : ∀ e ∈ F, v ∈ e) :
    mpoly w E = mpoly w (E \ F) + ∑ e ∈ F, w e * mpoly w (E.filter (Disj e)) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert f F hf ih =>
    have hfE : f ∈ E := hF (Finset.mem_insert_self _ _)
    have hFE : F ⊆ E := (Finset.subset_insert _ _).trans hF
    have h1 : f ∈ E \ F := Finset.mem_sdiff.mpr ⟨hfE, hf⟩
    have h2 : E \ insert f F = (E \ F).erase f := by
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have h3 : (E \ F).filter (Disj f) = E.filter (Disj f) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨a, -⟩, b⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨a, fun hg => b v (hv f (Finset.mem_insert_self _ _))
          (hv g (Finset.mem_insert_of_mem hg))⟩, b⟩
    rw [ih hFE fun e he => hv e (Finset.mem_insert_of_mem he), mpoly_edge w h1, h2, h3,
      Finset.sum_insert hf]
    ring

/-- The number of ordered pairs `(e, f)` of members of `E` that meet, with `v ∈ e` and
`v ∉ f`. -/
noncomputable def collide (E : Finset (Sym2 V)) (v : V) : ℕ :=
  ∑ e ∈ star E v, (E.filter fun f => v ∉ f ∧ ¬Disj e f).card

lemma collide_mono {E E' : Finset (Sym2 V)} (h : E' ⊆ E) (v : V) :
    collide E' v ≤ collide E v := by
  unfold collide
  exact (Finset.sum_le_sum fun e _ => Finset.card_le_card (Finset.filter_subset_filter _ h)).trans
    (Finset.sum_le_sum_of_subset (star_mono h v))

/-- One vertex: `|W(E)| ≤ |1 + ∑_{e ∋ v} w_e| |W(E - v)| + t² (1 + t)^{|E|} c_v(E)`. -/
lemma norm_mpoly_step {w : Sym2 V → ℂ} {t : ℝ} (ht : 0 ≤ t) {E : Finset (Sym2 V)}
    (hw : ∀ e ∈ E, ‖w e‖ ≤ t) (v : V) :
    ‖mpoly w E‖ ≤ ‖1 + ∑ e ∈ star E v, w e‖ * ‖mpoly w (del E v)‖
        + t ^ 2 * (1 + t) ^ E.card * (collide E v : ℝ) := by
  have h1 := mpoly_vertex w v (E := E) (star E v) (star_subset E v)
    (fun e he => (mem_star.mp he).2)
  rw [sdiff_star] at h1
  have h2 : mpoly w E = (1 + ∑ e ∈ star E v, w e) * mpoly w (del E v)
      + ∑ e ∈ star E v, w e * (mpoly w (E.filter (Disj e)) - mpoly w (del E v)) := by
    rw [h1, add_mul, one_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  have h3 : ∀ e ∈ star E v,
      ‖w e * (mpoly w (E.filter (Disj e)) - mpoly w (del E v))‖
        ≤ t * (((E.filter fun f => v ∉ f ∧ ¬Disj e f).card : ℝ) * (t * (1 + t) ^ E.card)) := by
    intro e he
    have hve : v ∈ e := (mem_star.mp he).2
    have heE : e ∈ E := (mem_star.mp he).1
    have h4 : E.filter (Disj e) = (del E v) \ (E.filter fun f => v ∉ f ∧ ¬Disj e f) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_del]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨⟨a, b v hve⟩, fun h => h.2.2 b⟩
      · rintro ⟨⟨a, b⟩, c⟩
        refine ⟨a, ?_⟩
        by_contra hd
        exact c ⟨a, b, hd⟩
    have h5 : (E.filter fun f => v ∉ f ∧ ¬Disj e f) ⊆ del E v := by
      intro f hf
      rw [Finset.mem_filter] at hf
      exact mem_del.mpr ⟨hf.1, hf.2.1⟩
    rw [norm_mul, h4, norm_sub_rev]
    refine mul_le_mul (hw e heE) ?_ (norm_nonneg _) ht
    refine (norm_mpoly_sub_sdiff_le ht (fun e he => hw e (del_subset E v he)) _ h5).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ ht
    exact pow_le_pow_right₀ (by linarith) (Finset.card_le_card (del_subset E v))
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h3).trans (le_of_eq ?_))
  unfold collide
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- `exp (∑_{e ∈ F} g e) ≤ ((1 + t) e^t)^{|F|}` when `g ≤ t` on `F`. -/
lemma exp_sum_le_pow {g : Sym2 V → ℝ} {t : ℝ} (ht : 0 ≤ t) (F : Finset (Sym2 V))
    (hg : ∀ e ∈ F, g e ≤ t) :
    Real.exp (∑ e ∈ F, g e) ≤ ((1 + t) * Real.exp t) ^ F.card := by
  have hB2 : Real.exp t ≤ (1 + t) * Real.exp t :=
    le_mul_of_one_le_left (Real.exp_pos t).le (by linarith)
  calc Real.exp (∑ e ∈ F, g e) ≤ Real.exp ((F.card : ℝ) * t) := by
        refine Real.exp_le_exp.mpr ?_
        calc ∑ e ∈ F, g e ≤ ∑ _e ∈ F, t := Finset.sum_le_sum hg
          _ = (F.card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = Real.exp t ^ F.card := Real.exp_nat_mul _ _
    _ ≤ ((1 + t) * Real.exp t) ^ F.card := pow_le_pow_left₀ (Real.exp_pos t).le hB2 _

/-- **The vertices of `U` removed one after the other.**  If the factor at every vertex of `U`
is bounded by the exponential of the sum of an edge function `g ≤ t`, for every subset of `E`,
then `|W(E)|` is at most the exponential of the sum of `g` over the pairs meeting `U`, times
`|W|` of the set of pairs not meeting `U`, up to an error counted by colliding pairs. -/
theorem norm_mpoly_le_of_vertices {w : Sym2 V → ℂ} {g : Sym2 V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (U : Finset V) :
    ∀ E : Finset (Sym2 V), (∀ e ∈ E, ‖w e‖ ≤ t) → (∀ e ∈ E, g e ≤ t) →
      (∀ v ∈ U, ∀ E' ⊆ E, ‖1 + ∑ e ∈ star E' v, w e‖ ≤ Real.exp (∑ e ∈ star E' v, g e)) →
      ‖mpoly w E‖ ≤ Real.exp (∑ e ∈ touch E U, g e) * ‖mpoly w (away E U)‖
          + t ^ 2 * ((1 + t) * Real.exp t) ^ E.card * ∑ v ∈ U, (collide E v : ℝ) := by
  induction U using Finset.induction_on with
  | empty =>
    intro E _ _ _
    have h1 : touch E ∅ = ∅ := by
      ext e
      simp [mem_touch]
    have h2 : away E ∅ = E := by
      ext e
      simp [mem_away]
    rw [h1, h2]
    simp
  | insert v U hv ih =>
    intro E hw hg hF
    have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hB1 : 1 + t ≤ (1 + t) * Real.exp t := le_mul_of_one_le_right (by linarith) hexp1
    have hB2 : Real.exp t ≤ (1 + t) * Real.exp t :=
      le_mul_of_one_le_left (Real.exp_pos t).le (by linarith)
    have hB0 : 0 ≤ (1 + t) * Real.exp t := (Real.exp_pos t).le.trans hB2
    have hE1 : del E v ⊆ E := del_subset E v
    have hcard := card_star_add_card_del E v
    have step := norm_mpoly_step ht hw v
    have ih1 := ih (del E v) (fun e he => hw e (hE1 he)) (fun e he => hg e (hE1 he))
      (fun u hu E' hE' => hF u (Finset.mem_insert_of_mem hu) E' (hE'.trans hE1))
    have hFv := hF v (Finset.mem_insert_self v U) E subset_rfl
    have hs1 : away (del E v) U = away E (insert v U) := by
      ext e
      simp only [mem_away, mem_del, Finset.mem_insert, forall_eq_or_imp]
      tauto
    have hs2 : touch E (insert v U) = star E v ∪ touch (del E v) U := by
      ext e
      simp only [mem_touch, mem_del, mem_star, Finset.mem_union, Finset.mem_insert,
        exists_eq_or_imp]
      tauto
    have hdisj : Disjoint (star E v) (touch (del E v) U) := by
      rw [Finset.disjoint_left]
      intro e he he'
      exact (mem_del.mp (mem_touch.mp he').1).2 (mem_star.mp he).2
    have hgv := exp_sum_le_pow ht (star E v) fun e he => hg e (star_subset E v he)
    have hcol : ∑ u ∈ U, (collide (del E v) u : ℝ) ≤ ∑ u ∈ U, (collide E u : ℝ) :=
      Finset.sum_le_sum fun u _ => by exact_mod_cast collide_mono hE1 u
    rw [hs1] at ih1
    rw [hs2, Finset.sum_union hdisj, Real.exp_add, Finset.sum_insert hv]
    have e1 : Real.exp (∑ e ∈ star E v, g e)
          * (t ^ 2 * ((1 + t) * Real.exp t) ^ (del E v).card
            * ∑ u ∈ U, (collide (del E v) u : ℝ))
        ≤ t ^ 2 * ((1 + t) * Real.exp t) ^ E.card * ∑ u ∈ U, (collide E u : ℝ) := by
      calc Real.exp (∑ e ∈ star E v, g e)
            * (t ^ 2 * ((1 + t) * Real.exp t) ^ (del E v).card
              * ∑ u ∈ U, (collide (del E v) u : ℝ))
          ≤ ((1 + t) * Real.exp t) ^ (star E v).card
            * (t ^ 2 * ((1 + t) * Real.exp t) ^ (del E v).card
              * ∑ u ∈ U, (collide E u : ℝ)) := by
            refine mul_le_mul hgv (mul_le_mul_of_nonneg_left hcol ?_) ?_ (pow_nonneg hB0 _)
            · exact mul_nonneg (sq_nonneg t) (pow_nonneg hB0 _)
            · exact mul_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg hB0 _))
                (Finset.sum_nonneg fun u _ => Nat.cast_nonneg _)
        _ = t ^ 2 * ((1 + t) * Real.exp t) ^ E.card * ∑ u ∈ U, (collide E u : ℝ) := by
            rw [← hcard, pow_add]
            ring
    have e2 : t ^ 2 * (1 + t) ^ E.card * (collide E v : ℝ)
        ≤ t ^ 2 * ((1 + t) * Real.exp t) ^ E.card * (collide E v : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hB1 _) (sq_nonneg t)
    have e3 := mul_le_mul hFv ih1 (norm_nonneg _) (Real.exp_pos _).le
    calc ‖mpoly w E‖
        ≤ ‖1 + ∑ e ∈ star E v, w e‖ * ‖mpoly w (del E v)‖
          + t ^ 2 * (1 + t) ^ E.card * (collide E v : ℝ) := step
      _ ≤ Real.exp (∑ e ∈ star E v, g e)
            * (Real.exp (∑ e ∈ touch (del E v) U, g e) * ‖mpoly w (away E (insert v U))‖
              + t ^ 2 * ((1 + t) * Real.exp t) ^ (del E v).card
                * ∑ u ∈ U, (collide (del E v) u : ℝ))
          + t ^ 2 * ((1 + t) * Real.exp t) ^ E.card * (collide E v : ℝ) := add_le_add e3 e2
      _ ≤ _ := by
          rw [mul_add]
          linarith [e1]

end MatchPoly

/-! ### Counting colliding pairs -/

section Count

variable {V : Type*}

/-- A vertex is in at most `2 |E|` colliding pairs: for a pair `f` not containing `v` there are
at most two pairs containing `v` and meeting `f`. -/
lemma collide_le (E : Finset (Sym2 V)) (v : V) : collide E v ≤ 2 * E.card := by
  unfold collide
  have h1 : ∀ e ∈ star E v, (E.filter fun f => v ∉ f ∧ ¬Disj e f).card
      = ∑ f ∈ E, if (v ∉ f ∧ ¬Disj e f) then 1 else 0 := fun e _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ f ∈ E, (∑ e ∈ star E v, if (v ∉ f ∧ ¬Disj e f) then 1 else 0) ≤ 2 := by
    intro f _
    rw [← Finset.card_filter]
    induction f using Sym2.ind with
    | _ a b =>
      refine (Finset.card_le_card (t := {s(v, a), s(v, b)}) ?_).trans Finset.card_le_two
      intro e he
      rw [Finset.mem_filter, mem_star] at he
      obtain ⟨⟨-, hve⟩, hvf, hd⟩ := he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨x, hx, hx'⟩ := not_disj_iff.mp hd
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact absurd hx' hvf
      · rcases Sym2.mem_iff.mp hx' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  calc ∑ f ∈ E, ∑ e ∈ star E v, (if (v ∉ f ∧ ¬Disj e f) then 1 else 0)
      ≤ ∑ _f ∈ E, 2 := Finset.sum_le_sum h2
    _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The pairs meeting `e` are at most `2 D` when both ends of `e` are in at most `D` pairs. -/
lemma card_filter_not_disj_le {E : Finset (Sym2 V)} {e : Sym2 V} {D : ℕ}
    (h : ∀ v ∈ e, (star E v).card ≤ D) :
    (E.filter fun f => ¬Disj e f).card ≤ 2 * D := by
  induction e using Sym2.ind with
  | _ a b =>
    have hsub : (E.filter fun f => ¬Disj s(a, b) f) ⊆ star E a ∪ star E b := by
      intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.mem_union, mem_star, mem_star]
      obtain ⟨hfE, hd⟩ := hf
      obtain ⟨x, hx, hx'⟩ := not_disj_iff.mp hd
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Or.inl ⟨hfE, hx'⟩
      · exact Or.inr ⟨hfE, hx'⟩
    calc (E.filter fun f => ¬Disj s(a, b) f).card
        ≤ (star E a ∪ star E b).card := Finset.card_le_card hsub
      _ ≤ (star E a).card + (star E b).card := Finset.card_union_le _ _
      _ ≤ D + D := add_le_add (h a (Sym2.mem_mk_left a b)) (h b (Sym2.mem_mk_right a b))
      _ = 2 * D := by ring

variable [Fintype V]

lemma card_filter_mem_sym2_le (e : Sym2 V) : (Finset.univ.filter fun v => v ∈ e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    refine (Finset.card_le_card (t := {a, b}) ?_).trans Finset.card_le_two
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact Sym2.mem_iff.mp hv.2

/-- Double counting: every pair has at most two ends. -/
lemma sum_deg_le (E : Finset (Sym2 V)) : ∑ v : V, (star E v).card ≤ 2 * E.card := by
  have h1 : ∀ v : V, (star E v).card = ∑ e ∈ E, if v ∈ e then 1 else 0 :=
    fun v => Finset.card_filter _ _
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  calc ∑ e ∈ E, ∑ v : V, (if v ∈ e then 1 else 0) ≤ ∑ _e ∈ E, 2 :=
        Finset.sum_le_sum fun e _ => by
          rw [← Finset.card_filter]
          exact card_filter_mem_sym2_le e
    _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The vertices in more than `D` pairs: the set `J` of the source. -/
noncomputable def high (E : Finset (Sym2 V)) (D : ℕ) : Finset V :=
  Finset.univ.filter fun v : V => D < (star E v).card

lemma mem_high {E : Finset (Sym2 V)} {D : ℕ} {v : V} : v ∈ high E D ↔ D < (star E v).card := by
  rw [high, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ v)

/-- The vertices in more than `D` pairs number at most `2 |E| / (D + 1)`. -/
lemma card_high_mul_le (E : Finset (Sym2 V)) (D : ℕ) :
    (high E D).card * (D + 1) ≤ 2 * E.card := by
  calc (high E D).card * (D + 1) = ∑ _v ∈ high E D, (D + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ high E D, (star E v).card := Finset.sum_le_sum fun v hv => mem_high.mp hv
    _ ≤ ∑ v : V, (star E v).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ 2 * E.card := sum_deg_le E

/-- The colliding pairs at all vertices are at most twice the ordered pairs of meeting members
of `E`. -/
lemma sum_collide_le (E : Finset (Sym2 V)) :
    ∑ v : V, collide E v ≤ 2 * ∑ e ∈ E, (E.filter fun f => ¬Disj e f).card := by
  unfold collide star
  calc ∑ v : V, ∑ e ∈ E.filter (fun e => v ∈ e), (E.filter fun f => v ∉ f ∧ ¬Disj e f).card
      ≤ ∑ v : V, ∑ e ∈ E, if v ∈ e then (E.filter fun f => ¬Disj e f).card else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs
        · refine Finset.card_le_card fun f hf => ?_
          rw [Finset.mem_filter] at hf ⊢
          exact ⟨hf.1, hf.2.2⟩
        · exact le_rfl
    _ = ∑ e ∈ E, ∑ v : V, if v ∈ e then (E.filter fun f => ¬Disj e f).card else 0 :=
        Finset.sum_comm
    _ ≤ ∑ e ∈ E, 2 * (E.filter fun f => ¬Disj e f).card := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_mem_sym2_le e)
    _ = 2 * ∑ e ∈ E, (E.filter fun f => ¬Disj e f).card := by rw [Finset.mul_sum]

/-- **The bound on the matching polynomial.**  If the factor at every vertex is at most the
exponential of the sum of an edge function `g ≤ t`, for every subset of `E`, then for every
degree threshold `D`,
`|W(E)| ≤ exp (∑_{e ∈ E} g e) + t² ((1 + t) e^t)^{|E|} (4 D |E| + 4 |E|² / (D + 1))`. -/
theorem norm_mpoly_le_exp {w : Sym2 V → ℂ} {g : Sym2 V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (E : Finset (Sym2 V)) (hw : ∀ e ∈ E, ‖w e‖ ≤ t) (hg : ∀ e ∈ E, g e ≤ t)
    (hF : ∀ v : V, ∀ E' ⊆ E, ‖1 + ∑ e ∈ star E' v, w e‖ ≤ Real.exp (∑ e ∈ star E' v, g e))
    (D : ℕ) :
    ‖mpoly w E‖ ≤ Real.exp (∑ e ∈ E, g e)
      + t ^ 2 * ((1 + t) * Real.exp t) ^ E.card
        * (4 * (D : ℝ) * E.card + 4 * (E.card : ℝ) ^ 2 / ((D : ℝ) + 1)) := by
  set J : Finset V := high E D with hJ
  set E0 : Finset (Sym2 V) := away E J with hE0
  set ET : Finset (Sym2 V) := touch E J with hET
  set B : ℝ := (1 + t) * Real.exp t with hB
  have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hB2 : Real.exp t ≤ B := le_mul_of_one_le_left (Real.exp_pos t).le (by linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos t).le.trans hB2
  have hE0E : E0 ⊆ E := away_subset E J
  have hcard : ET.card + E0.card = E.card := card_touch_add_card_away E J
  -- phase 1: the vertices of high degree
  have p1 := norm_mpoly_le_of_vertices (w := w) (g := g) ht J E hw hg (fun v _ => hF v)
  -- phase 2: all vertices
  have p2 := norm_mpoly_le_of_vertices (w := w) (g := g) ht Finset.univ E0
    (fun e he => hw e (hE0E he)) (fun e he => hg e (hE0E he))
    (fun v _ E' hE' => hF v E' (hE'.trans hE0E))
  have hall : touch E0 (Finset.univ : Finset V) = E0 := by
    ext e
    rw [mem_touch]
    refine and_iff_left ?_
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Finset.mem_univ a, Sym2.mem_mk_left a b⟩
  have hnone : away E0 (Finset.univ : Finset V) = ∅ := by
    ext e
    rw [mem_away]
    refine iff_of_false ?_ (Finset.notMem_empty e)
    rintro ⟨-, h⟩
    induction e using Sym2.ind with
    | _ a b => exact h a (Finset.mem_univ a) (Sym2.mem_mk_left a b)
  rw [hall, hnone, mpoly_empty, norm_one, mul_one] at p2
  -- the counts
  have hc1 : ∑ v ∈ J, (collide E v : ℝ) ≤ 4 * (E.card : ℝ) ^ 2 / ((D : ℝ) + 1) := by
    have h1 : ∑ v ∈ J, (collide E v : ℝ) ≤ (J.card : ℝ) * (2 * E.card) := by
      calc ∑ v ∈ J, (collide E v : ℝ) ≤ ∑ _v ∈ J, (2 * (E.card : ℝ)) :=
            Finset.sum_le_sum fun v _ => by exact_mod_cast collide_le E v
        _ = (J.card : ℝ) * (2 * E.card) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (J.card : ℝ) * ((D : ℝ) + 1) ≤ 2 * E.card := by
      exact_mod_cast card_high_mul_le E D
    have hD : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hD]
    calc (∑ v ∈ J, (collide E v : ℝ)) * ((D : ℝ) + 1)
        ≤ (J.card : ℝ) * (2 * E.card) * ((D : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 hD.le
      _ = (J.card : ℝ) * ((D : ℝ) + 1) * (2 * E.card) := by ring
      _ ≤ 2 * E.card * (2 * E.card) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 4 * (E.card : ℝ) ^ 2 := by ring
  have hc2 : ∑ v : V, (collide E0 v : ℝ) ≤ 4 * (D : ℝ) * E.card := by
    have h1 : ∀ e ∈ E0, (E0.filter fun f => ¬Disj e f).card ≤ 2 * D := by
      intro e he
      refine card_filter_not_disj_le fun v hv => ?_
      have hvJ : v ∉ J := fun hvJ => (mem_away.mp he).2 v hvJ hv
      rw [hJ, mem_high] at hvJ
      have h2 : (star E0 v).card ≤ (star E v).card := Finset.card_le_card (star_mono hE0E v)
      omega
    have h2 : ∑ v : V, collide E0 v ≤ 4 * D * E.card := by
      calc ∑ v : V, collide E0 v ≤ 2 * ∑ e ∈ E0, (E0.filter fun f => ¬Disj e f).card :=
            sum_collide_le E0
        _ ≤ 2 * ∑ _e ∈ E0, 2 * D := Nat.mul_le_mul_left _ (Finset.sum_le_sum h1)
        _ = 4 * D * E0.card := by
            rw [Finset.sum_const, smul_eq_mul]
            ring
        _ ≤ 4 * D * E.card := Nat.mul_le_mul_left _ (Finset.card_le_card hE0E)
    exact_mod_cast h2
  have hgT : Real.exp (∑ e ∈ ET, g e) ≤ B ^ ET.card :=
    exp_sum_le_pow ht ET fun e he => hg e (mem_touch.mp he).1
  have hsum : ∑ e ∈ E, g e = ∑ e ∈ ET, g e + ∑ e ∈ E0, g e :=
    (sum_touch_add_sum_away E J g).symm
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have q1 : t ^ 2 * B ^ E.card * ∑ v ∈ J, (collide E v : ℝ)
      ≤ t ^ 2 * B ^ E.card * (4 * (E.card : ℝ) ^ 2 / ((D : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hc1 (mul_nonneg ht2 (pow_nonneg hB0 _))
  have q2 : Real.exp (∑ e ∈ ET, g e) * (t ^ 2 * B ^ E0.card * ∑ v : V, (collide E0 v : ℝ))
      ≤ t ^ 2 * B ^ E.card * (4 * (D : ℝ) * E.card) := by
    calc Real.exp (∑ e ∈ ET, g e) * (t ^ 2 * B ^ E0.card * ∑ v : V, (collide E0 v : ℝ))
        ≤ B ^ ET.card * (t ^ 2 * B ^ E0.card * (4 * (D : ℝ) * E.card)) := by
          refine mul_le_mul hgT (mul_le_mul_of_nonneg_left hc2 ?_) ?_ (pow_nonneg hB0 _)
          · exact mul_nonneg ht2 (pow_nonneg hB0 _)
          · exact mul_nonneg (mul_nonneg ht2 (pow_nonneg hB0 _))
              (Finset.sum_nonneg fun u _ => Nat.cast_nonneg _)
      _ = t ^ 2 * B ^ E.card * (4 * (D : ℝ) * E.card) := by
          rw [← hcard, pow_add]
          ring
  have q3 := mul_le_mul_of_nonneg_left p2 (Real.exp_pos (∑ e ∈ ET, g e)).le
  rw [hsum, Real.exp_add]
  calc ‖mpoly w E‖ ≤ Real.exp (∑ e ∈ ET, g e) * ‖mpoly w E0‖
        + t ^ 2 * B ^ E.card * ∑ v ∈ J, (collide E v : ℝ) := p1
    _ ≤ Real.exp (∑ e ∈ ET, g e) * (Real.exp (∑ e ∈ E0, g e)
          + t ^ 2 * B ^ E0.card * ∑ v : V, (collide E0 v : ℝ))
        + t ^ 2 * B ^ E.card * (4 * (E.card : ℝ) ^ 2 / ((D : ℝ) + 1)) := add_le_add q3 q1
    _ ≤ _ := by
        rw [mul_add]
        linarith [q2]

end Count

end Loss

end Fixed

end UpperMatching
