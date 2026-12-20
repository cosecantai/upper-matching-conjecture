import UpperMatching.Basic

/-!
# Real factors of the matching polynomial (Lemma 2.3)

The matching polynomial of a graph of maximum degree at most `d` on at most `2N` vertices is a
product `∏_{i<N} (1 + x_i z)` with `0 ≤ x_i ≤ d²`.  This is the theorem of Heilmann and Lieb with
the root bound `d` in place of `2√(d-1)`.

For a number `y ≠ 0` put `t = -1/y²` and `R_{S,v} = y Z_S(t) / Z_{S-v}(t)`, where `Z_S` is the
matching polynomial of the subgraph induced on `S`.  The vertex-deletion recursion
`matchPoly_erase` gives `R_{S,v} = y - ∑_{w ∼ v} 1 / R_{S-v,w}`.  For `Im y > 0` all ratios stay in
the upper half-plane (`aeval_ne_zero_of_im_pos`); for real `y > d` they stay positive
(`aeval_pos_of_lt`).  Hence every complex root `z` of `Z_S` is `-1/x` with `0 < x ≤ d²`
(`root_matchPoly`), and the factorization follows from the splitting over `ℂ`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

/-! ### The vertex-deletion recursion -/

section Erase

variable {V : Type*} {G : SimpleGraph V}

private lemma matchFam_empty : matchFam G (∅ : Finset V) = {∅} := by
  ext M
  rw [Finset.mem_singleton]
  constructor
  · intro hM
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have h := ((mem_matchFam.mp hM).1 e he).2
    induction e using Sym2.ind with
    | _ a b => exact absurd (h a (Sym2.mem_mk_left a b)) (Finset.notMem_empty a)
  · rintro rfl
    exact empty_mem_matchFam _

private lemma matchPoly_empty : matchPoly G (∅ : Finset V) = 1 := by
  rw [matchPoly, matchFam_empty]
  simp

/-- The constant coefficient of a matching polynomial is one. -/
lemma matchPoly_coeff_zero (S : Finset V) : (matchPoly G S).coeff 0 = 1 := by
  rw [matchPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (∅ : Finset (Sym2 V))]
  · simp
  · intro M _ hM
    rw [Polynomial.coeff_X_pow, ite_eq_right fun h => hM (Finset.card_eq_zero.mp h.symm)]
  · intro h
    exact absurd (empty_mem_matchFam S) h

/-- The degree of a matching polynomial is at most half the number of vertices. -/
lemma natDegree_matchPoly_le {S : Finset V} {N : ℕ} (hS : S.card ≤ 2 * N) :
    (matchPoly G S).natDegree ≤ N := by
  rw [matchPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun M hM => ?_
  have := two_mul_card_le hM
  exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

variable [DecidableEq V]

/-- The matchings inside `S - v` are the matchings inside `S` that miss `v`. -/
lemma mem_matchFam_erase {S : Finset V} {v : V} {M : Finset (Sym2 V)} :
    M ∈ matchFam G (S.erase v) ↔ M ∈ matchFam G S ∧ ∀ e ∈ M, v ∉ e := by
  simp only [mem_matchFam, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e he => ⟨(h1 e he).1, fun u hu => ((h1 e he).2 u hu).2⟩, h2⟩,
      fun e he hv => ((h1 e he).2 v hv).1 rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun e he => ⟨(h1 e he).1, fun u hu => ⟨fun huv => h3 e he (huv ▸ hu), (h1 e he).2 u hu⟩⟩,
      h2⟩

/-- Adding the edge `vw` to a matching inside `S - v - w`. -/
lemma insert_mem_matchFam {S : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∈ S) (hvw : G.Adj v w)
    {M : Finset (Sym2 V)} (hM : M ∈ matchFam G ((S.erase v).erase w)) :
    s(v, w) ∉ M ∧ insert s(v, w) M ∈ matchFam G S := by
  have hM1 := mem_matchFam_erase.mp hM
  have hM2 := mem_matchFam_erase.mp hM1.1
  have hnot : s(v, w) ∉ M := fun h => hM2.2 _ h (Sym2.mem_mk_left v w)
  refine ⟨hnot, mem_matchFam.mpr ⟨?_, ?_⟩⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · refine ⟨hvw, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hv
      · exact hw
    · exact (mem_matchFam.mp hM2.1).1 e he
  · intro e he f hf hef u hue huf
    rcases Finset.mem_insert.mp he with rfl | he' <;>
      rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact hef rfl
    · rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact hM2.2 f hf' huf
      · exact hM1.2 f hf' huf
    · rcases Sym2.mem_iff.mp huf with rfl | rfl
      · exact hM2.2 e he' hue
      · exact hM1.2 e he' hue
    · exact (mem_matchFam.mp hM2.1).2 e he' f hf' hef u hue huf

/-- Removing the edge `vw` from a matching inside `S`. -/
lemma erase_mem_matchFam {S : Finset V} {v w : V} {M : Finset (Sym2 V)}
    (hM : M ∈ matchFam G S) (he : s(v, w) ∈ M) :
    G.Adj v w ∧ w ∈ S.erase v ∧ M.erase s(v, w) ∈ matchFam G ((S.erase v).erase w) := by
  have hM' := mem_matchFam.mp hM
  have hadj : G.Adj v w := (hM'.1 _ he).1
  have hsub : M.erase s(v, w) ∈ matchFam G S :=
    mem_matchFam.mpr ⟨fun e h => hM'.1 e (Finset.mem_of_mem_erase h),
      fun e h f h' => hM'.2 e (Finset.mem_of_mem_erase h) f (Finset.mem_of_mem_erase h')⟩
  refine ⟨hadj, Finset.mem_erase.mpr ⟨hadj.ne', (hM'.1 _ he).2 w (Sym2.mem_mk_right v w)⟩, ?_⟩
  rw [mem_matchFam_erase, mem_matchFam_erase]
  refine ⟨⟨hsub, fun e h hv => ?_⟩, fun e h hw => ?_⟩
  · exact hM'.2 e (Finset.mem_of_mem_erase h) _ he (Finset.ne_of_mem_erase h) v hv
      (Sym2.mem_mk_left v w)
  · exact hM'.2 e (Finset.mem_of_mem_erase h) _ he (Finset.ne_of_mem_erase h) w hw
      (Sym2.mem_mk_right v w)

/-- Vertex-deletion recursion: a matching inside `S` either misses `v` or contains an edge `vw`. -/
theorem matchPoly_erase {V : Type*} (G : SimpleGraph V) [DecidableEq V] {S : Finset V} {v : V}
    (hv : v ∈ S) :
    matchPoly G S = matchPoly G (S.erase v)
      + X * ∑ w ∈ (S.erase v).filter (G.Adj v), matchPoly G ((S.erase v).erase w) := by
  have h1 : (matchFam G S).filter (fun M => ∀ e ∈ M, v ∉ e) = matchFam G (S.erase v) := by
    ext M
    rw [Finset.mem_filter, mem_matchFam_erase]
  have h2 : (matchFam G S).filter (fun M => ¬ ∀ e ∈ M, v ∉ e)
      = ((S.erase v).filter (G.Adj v)).biUnion fun w =>
          (matchFam G ((S.erase v).erase w)).image (insert s(v, w)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hM, hne⟩
      push Not at hne
      obtain ⟨e, he, hve⟩ := hne
      obtain ⟨w, rfl⟩ : ∃ w, e = s(v, w) := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      obtain ⟨hadj, hw, hmem⟩ := erase_mem_matchFam hM he
      exact ⟨w, ⟨hw, hadj⟩, M.erase s(v, w), hmem, Finset.insert_erase he⟩
    · rintro ⟨w, ⟨hw, hadj⟩, M', hM', rfl⟩
      have h := insert_mem_matchFam hv (Finset.mem_of_mem_erase hw) hadj hM'
      refine ⟨h.2, fun hall => ?_⟩
      exact hall s(v, w) (Finset.mem_insert_self _ _) (Sym2.mem_mk_left v w)
  have h3 : ∀ w ∈ (S.erase v).filter (G.Adj v),
      ∑ M ∈ (matchFam G ((S.erase v).erase w)).image (insert s(v, w)), (X : ℚ[X]) ^ M.card
        = X * matchPoly G ((S.erase v).erase w) := by
    intro w hw
    obtain ⟨hw, hadj⟩ := Finset.mem_filter.mp hw
    have hins := fun (M : Finset (Sym2 V)) (hM : M ∈ matchFam G ((S.erase v).erase w)) =>
      insert_mem_matchFam hv (Finset.mem_of_mem_erase hw) hadj hM
    rw [Finset.sum_image, matchPoly, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun M hM => ?_
      rw [Finset.card_insert_of_notMem (hins M hM).1, pow_succ']
    · intro M hM M' hM' heq
      have := congrArg (fun T => T.erase s(v, w)) heq
      simpa [Finset.erase_insert (hins M hM).1, Finset.erase_insert (hins M' hM').1] using this
  conv_lhs => rw [matchPoly, ← Finset.sum_filter_add_sum_filter_not (matchFam G S)
    (fun M => ∀ e ∈ M, v ∉ e), h1, h2]
  rw [Finset.sum_biUnion, ← matchPoly, Finset.mul_sum, Finset.sum_congr rfl h3]
  -- the families attached to different neighbours are disjoint
  intro w hw w' hw' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro M hM hM'
  obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨M₂, hM₂, heq⟩ := Finset.mem_image.mp hM'
  have hw₁ := Finset.mem_filter.mp hw
  have hw₂ := Finset.mem_filter.mp hw'
  have hfam := insert_mem_matchFam hv (Finset.mem_of_mem_erase hw₁.1) hw₁.2 hM₁
  have hin : s(v, w') ∈ insert s(v, w) M₁ := heq ▸ Finset.mem_insert_self _ _
  have hdiff : s(v, w') ≠ s(v, w) := fun h => hne (Sym2.congr_right.mp h).symm
  exact (mem_matchFam.mp hfam.2).2 _ hin _ (Finset.mem_insert_self _ _) hdiff v
    (Sym2.mem_mk_left v w') (Sym2.mem_mk_left v w)

end Erase

/-! ### The ratios `y Z_S / Z_{S-v}` -/

section Ratio

variable {V : Type*} (G : SimpleGraph V)

lemma aeval_matchPoly_erase {K : Type*} [Field K] [Algebra ℚ K] (t : K) {S : Finset V} {v : V}
    (hv : v ∈ S) :
    aeval t (matchPoly G S) = aeval t (matchPoly G (S.erase v))
      + t * ∑ w ∈ (S.erase v).filter (G.Adj v), aeval t (matchPoly G ((S.erase v).erase w)) := by
  conv_lhs => rw [matchPoly_erase G hv]
  simp only [map_add, map_mul, map_sum, aeval_X]

/-- The recursion `R_{S,v} = y - ∑_{w ∼ v} 1 / R_{S-v,w}` for `R_{S,v} = y Z_S(t) / Z_{S-v}(t)`,
`t = -1/y²`. -/
lemma ratio_erase {K : Type*} [Field K] [Algebra ℚ K] {y t : K} (hy : y ≠ 0)
    (ht : t * y ^ 2 = -1) {S : Finset V} {v : V} (hv : v ∈ S)
    (h0 : aeval t (matchPoly G (S.erase v)) ≠ 0) :
    y * aeval t (matchPoly G S) / aeval t (matchPoly G (S.erase v))
      = y - ∑ w ∈ (S.erase v).filter (G.Adj v),
          (y * aeval t (matchPoly G (S.erase v))
            / aeval t (matchPoly G ((S.erase v).erase w)))⁻¹ := by
  have halg : ∀ a s : K, a ≠ 0 → y * (a + t * s) / a = y - s / (y * a) := by
    intro a s ha
    have ht' : t = -1 / y ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hy)]
      exact ht
    rw [ht']
    field_simp
    ring
  rw [aeval_matchPoly_erase G t hv]
  simp only [inv_div]
  rw [← Finset.sum_div]
  exact halg _ _ h0

/-- For `Im y > 0` the matching polynomial does not vanish at `-1/y²`, and all ratios lie in the
upper half-plane. -/
lemma aeval_ne_zero_of_im_pos {y t : ℂ} (hy : 0 < y.im) (ht : t * y ^ 2 = -1) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      aeval t (matchPoly G S) ≠ 0 ∧
        ∀ v ∈ S, 0 < (y * aeval t (matchPoly G S) / aeval t (matchPoly G (S.erase v))).im := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  intro n
  induction n with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero] at hS
    subst hS
    rw [matchPoly_empty]
    simp
  | succ n ih =>
    intro S hS
    have key : ∀ v ∈ S,
        0 < (y * aeval t (matchPoly G S) / aeval t (matchPoly G (S.erase v))).im := by
      intro v hv
      have hc : (S.erase v).card = n := by
        rw [Finset.card_erase_of_mem hv, hS]
        rfl
      obtain ⟨h0, hR⟩ := ih (S.erase v) hc
      rw [ratio_erase G hy0 ht hv h0, Complex.sub_im, Complex.im_sum]
      have hsum : ∑ w ∈ (S.erase v).filter (G.Adj v),
          ((y * aeval t (matchPoly G (S.erase v))
            / aeval t (matchPoly G ((S.erase v).erase w)))⁻¹).im ≤ 0 := by
        refine Finset.sum_nonpos fun w hw => ?_
        have hpos := hR w (Finset.mem_filter.mp hw).1
        rw [Complex.inv_im]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
      linarith
    refine ⟨?_, key⟩
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    intro hZ
    have h := key v hv
    rw [hZ] at h
    simp at h

/-- For real `y > d` the matching polynomial is positive at `-1/y²`; the ratio at a vertex is
positive, and it exceeds one at a vertex of degree at most `d - 1`. -/
lemma aeval_pos_of_lt {d : ℕ} {y t : ℝ} (hy : (d : ℝ) < y) (ht : t * y ^ 2 = -1) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → (∀ v ∈ S, (S.filter (G.Adj v)).card ≤ d) →
      0 < aeval t (matchPoly G S) ∧
        ∀ v ∈ S, 0 < y * aeval t (matchPoly G S) / aeval t (matchPoly G (S.erase v)) ∧
          ((S.filter (G.Adj v)).card + 1 ≤ d →
            1 < y * aeval t (matchPoly G S) / aeval t (matchPoly G (S.erase v))) := by
  have hy0 : 0 < y := lt_of_le_of_lt (Nat.cast_nonneg d) hy
  intro n
  induction n with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero] at hS
    subst hS
    rw [matchPoly_empty]
    simp
  | succ n ih =>
    intro S hS hdeg
    have key : ∀ v ∈ S, 0 < aeval t (matchPoly G (S.erase v)) ∧
        0 < y * aeval t (matchPoly G S) / aeval t (matchPoly G (S.erase v)) ∧
          ((S.filter (G.Adj v)).card + 1 ≤ d →
            1 < y * aeval t (matchPoly G S) / aeval t (matchPoly G (S.erase v))) := by
      intro v hv
      have hc : (S.erase v).card = n := by
        rw [Finset.card_erase_of_mem hv, hS]
        rfl
      have hdeg' : ∀ u ∈ S.erase v, ((S.erase v).filter (G.Adj u)).card ≤ d := fun u hu =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))).trans
          (hdeg u (Finset.mem_of_mem_erase hu))
      obtain ⟨h0, hR⟩ := ih (S.erase v) hc hdeg'
      rw [ratio_erase G hy0.ne' ht hv h0.ne']
      have hsum : ∑ w ∈ (S.erase v).filter (G.Adj v),
          (y * aeval t (matchPoly G (S.erase v))
            / aeval t (matchPoly G ((S.erase v).erase w)))⁻¹
          ≤ ((S.filter (G.Adj v)).card : ℝ) := by
        have h1 : ∑ w ∈ (S.erase v).filter (G.Adj v),
            (y * aeval t (matchPoly G (S.erase v))
              / aeval t (matchPoly G ((S.erase v).erase w)))⁻¹
            ≤ ∑ _w ∈ (S.erase v).filter (G.Adj v), (1 : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨hw, hadj⟩ := Finset.mem_filter.mp hw
          have hlt : ((S.erase v).filter (G.Adj w)).card + 1 ≤ d := by
            have hvmem : v ∈ S.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hv, hadj.symm⟩
            have hsub : (S.erase v).filter (G.Adj w) ⊆ (S.filter (G.Adj w)).erase v := by
              intro u hu
              obtain ⟨hu, huw⟩ := Finset.mem_filter.mp hu
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,
                Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu).2, huw⟩⟩
            have h2 := Finset.card_le_card hsub
            have h3 := Finset.card_erase_add_one hvmem
            have h4 := hdeg w (Finset.mem_of_mem_erase hw)
            omega
          exact inv_le_one_of_one_le₀ ((hR w hw).2 hlt).le
        have h2 : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))
        have h3 : (((S.erase v).filter (G.Adj v)).card : ℝ) ≤ ((S.filter (G.Adj v)).card : ℝ) := by
          exact_mod_cast h2
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        exact h1.trans h3
      have hd : ((S.filter (G.Adj v)).card : ℝ) ≤ d := by exact_mod_cast hdeg v hv
      refine ⟨h0, by linarith, fun hlt => ?_⟩
      have hd' : ((S.filter (G.Adj v)).card : ℝ) + 1 ≤ d := by exact_mod_cast hlt
      linarith
    refine ⟨?_, fun v hv => (key v hv).2⟩
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨h0, hR, -⟩ := key v hv
    have h := mul_pos hR h0
    rw [div_mul_cancel₀ _ h0.ne'] at h
    exact (mul_pos_iff_of_pos_left hy0).mp h

lemma aeval_ofReal (p : ℚ[X]) (r : ℝ) : aeval (r : ℂ) p = ((aeval r p : ℝ) : ℂ) := by
  have h := Polynomial.aeval_algebraMap_apply (R := ℚ) (A := ℝ) ℂ r p
  simpa using h

/-- Every complex root of the matching polynomial of a graph of maximum degree at most `d` is
`-1/x` with `0 < x ≤ d²`. -/
lemma root_matchPoly {S : Finset V} {d : ℕ} (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ d)
    {z : ℂ} (hz : aeval z (matchPoly G S) = 0) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ (d : ℝ) ^ 2 ∧ z * (x : ℂ) = -1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [← Polynomial.coeff_zero_eq_aeval_zero', matchPoly_coeff_zero] at hz
    simp at hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-z⁻¹) (n := 2) two_pos
  have ht : z * y ^ 2 = -1 := by
    rw [hy]
    field_simp
  have him : y.im = 0 := by
    rcases lt_trichotomy y.im 0 with h | h | h
    · have ht' : z * (-y) ^ 2 = -1 := by rwa [neg_sq]
      have hpos : 0 < (-y).im := by
        rw [Complex.neg_im]
        linarith
      exact absurd hz (aeval_ne_zero_of_im_pos G hpos ht' _ S rfl).1
    · exact h
    · exact absurd hz (aeval_ne_zero_of_im_pos G h ht _ S rfl).1
  have hyr : y = (y.re : ℂ) := Complex.ext rfl (by simp [him])
  have hzy : z * ((y.re ^ 2 : ℝ) : ℂ) = -1 := by
    rw [← ht, hyr]
    push_cast
    simp
  refine ⟨y.re ^ 2, sq_nonneg _, ?_, hzy⟩
  by_contra hlt
  rw [not_le, ← sq_abs y.re] at hlt
  have habs : (d : ℝ) < |y.re| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hlt
  have hne : y.re ^ 2 ≠ 0 := by
    intro h
    rw [h] at hzy
    simp at hzy
  have htr : (-1 / y.re ^ 2) * |y.re| ^ 2 = -1 := by
    rw [sq_abs, div_mul_cancel₀ _ hne]
  have hzt : z = ((-1 / y.re ^ 2 : ℝ) : ℂ) := by
    have hne' : ((y.re ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    rw [Complex.ofReal_div, eq_div_iff hne', hzy]
    simp
  have hpos := (aeval_pos_of_lt G habs htr _ S rfl hdeg).1
  rw [hzt, aeval_ofReal, Complex.ofReal_eq_zero] at hz
  exact hpos.ne' hz

end Ratio

/-! ### From the location of the roots to the factorization -/

section Factor

/-- A multiset of at most `N` numbers of `[0, B]`, padded with zeros to a family indexed by
`Fin N`. -/
lemma exists_fin_prod {B : ℝ} (hB : 0 ≤ B) (m : Multiset ℝ) :
    ∀ N : ℕ, Multiset.card m ≤ N → (∀ a ∈ m, 0 ≤ a ∧ a ≤ B) →
      ∃ x : Fin N → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ B) ∧
        (m.map fun a => (1 + C a * X : ℝ[X])).prod = ∏ i : Fin N, (1 + C (x i) * X) := by
  induction m using Multiset.induction with
  | empty =>
    intro N _ _
    exact ⟨fun _ => 0, fun _ => ⟨le_rfl, hB⟩, by simp⟩
  | cons a m ih =>
    intro N hN hm
    rw [Multiset.card_cons] at hN
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨x, hx, hprod⟩ := ih N (by omega) fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    refine ⟨Fin.cons a x, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hm a (Multiset.mem_cons_self a m)
      · simpa using hx j
    · rw [Multiset.map_cons, Multiset.prod_cons, Fin.prod_univ_succ, hprod]
      simp

/-- A real polynomial with constant coefficient one, of degree at most `N`, all of whose complex
roots are `-1/x` with `0 ≤ x ≤ B`, is a product of `N` factors `1 + x_i X` with `0 ≤ x_i ≤ B`. -/
lemma factor_of_roots {p : ℝ[X]} {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (h0 : p.coeff 0 = 1)
    (hdeg : p.natDegree ≤ N)
    (hroots : ∀ z : ℂ, aeval z p = 0 → ∃ x : ℝ, 0 ≤ x ∧ x ≤ B ∧ z * (x : ℂ) = -1) :
    ∃ x : Fin N → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ B) ∧ p = ∏ i : Fin N, (1 + C (x i) * X) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at h0
  have hq0 : p.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp0
  have hf : ∀ a ∈ (p.map (algebraMap ℝ ℂ)).roots,
      0 ≤ (-a⁻¹).re ∧ (-a⁻¹).re ≤ B ∧ a * (((-a⁻¹).re : ℝ) : ℂ) = -1 := by
    intro a ha
    have hroot : aeval a p = 0 := by
      have h := (mem_roots hq0).mp ha
      rwa [IsRoot.def, eval_map_algebraMap] at h
    obtain ⟨x, hx0, hxB, hax⟩ := hroots a hroot
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hax
    have hx : (-a⁻¹).re = x := by
      have h : -a⁻¹ = (x : ℂ) := by
        rw [inv_eq_of_mul_eq_one_right (b := -(x : ℂ)) (by rw [mul_neg, hax, neg_neg]), neg_neg]
      rw [h, Complex.ofReal_re]
    rw [hx]
    exact ⟨hx0, hxB, hax⟩
  have hsplit := (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))).eq_prod_roots
  have hfac : (p.map (algebraMap ℝ ℂ)).roots.map (fun a => X - C a)
      = (p.map (algebraMap ℝ ℂ)).roots.map
          (fun a => C (-a) * (1 + C (((-a⁻¹).re : ℝ) : ℂ) * X)) := by
    refine Multiset.map_congr rfl fun a ha => ?_
    have h := (hf a ha).2.2
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, neg_mul, h]
    simp
    ring
  have hr0 : (((p.map (algebraMap ℝ ℂ)).roots.map fun a => (-a⁻¹).re).map
      fun a => (1 + C a * X : ℝ[X])).prod.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_multiset_prod]
    refine Multiset.prod_eq_one fun b hb => ?_
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hc
    simp
  have hrmap : ((((p.map (algebraMap ℝ ℂ)).roots.map fun a => (-a⁻¹).re).map
      fun a => (1 + C a * X : ℝ[X])).prod).map (algebraMap ℝ ℂ)
      = ((p.map (algebraMap ℝ ℂ)).roots.map
          fun a => (1 + C (((-a⁻¹).re : ℝ) : ℂ) * X : ℂ[X])).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hqr : p.map (algebraMap ℝ ℂ)
      = C ((p.map (algebraMap ℝ ℂ)).leadingCoeff
          * ((p.map (algebraMap ℝ ℂ)).roots.map fun a => -a).prod)
        * ((((p.map (algebraMap ℝ ℂ)).roots.map fun a => (-a⁻¹).re).map
            fun a => (1 + C a * X : ℝ[X])).prod).map (algebraMap ℝ ℂ) := by
    conv_lhs => rw [hsplit, hfac, Multiset.prod_map_mul]
    rw [hrmap, C_mul, mul_assoc]
    congr 2
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  have hc : (p.map (algebraMap ℝ ℂ)).leadingCoeff
      * ((p.map (algebraMap ℝ ℂ)).roots.map fun a => -a).prod = 1 := by
    have h := congrArg (fun P : ℂ[X] => P.coeff 0) hqr
    simp only [coeff_C_mul, coeff_map, h0, hr0, map_one, mul_one] at h
    exact h.symm
  have hpr : p = (((p.map (algebraMap ℝ ℂ)).roots.map fun a => (-a⁻¹).re).map
      fun a => (1 + C a * X : ℝ[X])).prod := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    conv_lhs => rw [hqr, hc, C_1, one_mul]
  have hcard : Multiset.card ((p.map (algebraMap ℝ ℂ)).roots.map fun a => (-a⁻¹).re) ≤ N := by
    rw [Multiset.card_map]
    exact (card_roots' _).trans (natDegree_map_le.trans hdeg)
  obtain ⟨x, hx, hprod⟩ := exists_fin_prod hB _ N hcard (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact ⟨(hf a ha).1, (hf a ha).2.1⟩)
  exact ⟨x, hx, hpr.trans hprod⟩

end Factor

/-! ### Lemma 2.3 -/

/-- Lemma 2.3 on an induced vertex set. -/
theorem matchPoly_factor_of_degree_le {V : Type*} (G : SimpleGraph V) (S : Finset V) (d N : ℕ)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ d) (hS : S.card ≤ 2 * N) :
    ∃ x : Fin N → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ (d : ℝ) ^ 2) ∧
      (matchPoly G S).map (algebraMap ℚ ℝ) = ∏ i : Fin N, (1 + C (x i) * X) := by
  refine factor_of_roots (sq_nonneg _) ?_ (natDegree_map_le.trans (natDegree_matchPoly_le hS))
    fun z hz => ?_
  · rw [coeff_map, matchPoly_coeff_zero, map_one]
  · rw [aeval_map_algebraMap] at hz
    exact root_matchPoly G hdeg hz

/-- Lemma 2.3 for a `d`-regular graph on `2dr` vertices, `N = d r`. -/
theorem matchPoly_factor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) :
    ∃ x : Fin (d * r) → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ (d : ℝ) ^ 2) ∧
      (matchPoly G Finset.univ).map (algebraMap ℚ ℝ) = ∏ i : Fin (d * r), (1 + C (x i) * X) := by
  refine matchPoly_factor_of_degree_le G Finset.univ d (d * r) (fun v _ => ?_) ?_
  · refine le_of_eq ?_
    rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    congr
  · rw [Finset.card_univ, hV, mul_assoc]


end UpperMatching
