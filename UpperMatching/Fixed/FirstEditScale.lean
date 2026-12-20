import UpperMatching.Fixed.ModelCountBalanced
import UpperMatching.Fixed.FirstScale.Structure

/-!
# Lemma 5.11: the first edit scale

There is `η = η(r, L, C) > 0` such that, for `d ≥ d₀`, a `d`-regular
graph `G` on `2dr` vertices with a paired labelling of class sizes `d ± C` and at most `η d`
added edges has `m_k(G) ≤ m_k(r K_{d,d})`, `k = dr - L`.

* `FirstScale.classes_card_eq`: all classes have exactly `d` vertices, so the complete model
  `K_0` has the matching counts of `r K_{d,d}` (`modelCountBalanced`), the total charge is zero
  and `|E_-| = |E_+| = a`.
* `FirstScale.core`: in the exact signed expansion (5.22) the term of the empty edit is
  `m_k(K_0)`; the `a` added edges contribute at most `(c_0 - δ + C'/d) Z/d` each and the `a`
  missing edges at most `-(c_0 - C'/d) Z/d` each, by Lemma 5.7(ii) for one edge and
  `FirstScale.tcoef_add_le` (`δ = 1/(2L)!`); the edits with at least two edges contribute at
  most `B Z ((1 + B/d)^{2a} - 1 - 2aB/d) ≤ B Z (2aB/d)²` by Lemma 5.7(i).  The total is
  `(a Z/d) (-δ + 2C'/d + 4B³ a/d) ≤ 0`.

Main result: `firstEditScale_of : ResidualBound → ResidualAsymptotic → FirstEditScale`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace FirstScale

section Core

variable {V : Type} [Fintype V]

/-- The term of the edit `S` in the signed expansion (5.22), as a real number. -/
noncomputable def term (K : SimpleGraph V) (k : ℕ) (S : Finset (Sym2 V)) : ℝ :=
  ((editSign K S : ℤ) : ℝ) * (matchCountIn K (Finset.univ \ cover S) (k - S.card) : ℝ)

/-- (5.22) in real numbers. -/
lemma expansion_real (G K : SimpleGraph V) (k : ℕ) :
    (matchCount G k : ℝ)
      = ∑ S ∈ (editFam G K).filter (fun S => S.card ≤ k), term K k S := by
  unfold term
  exact_mod_cast editExpansion V G K k

/-- A sum over a family of finite sets, split by the number of elements: none, one, at least
two. -/
lemma sum_split_card {α : Type*} (F : Finset (Finset α)) (f : Finset α → ℝ) :
    ∑ S ∈ F, f S
      = ∑ S ∈ F.filter (fun S => S.card = 0), f S
        + ∑ S ∈ F.filter (fun S => S.card = 1), f S
        + ∑ S ∈ F.filter (fun S => 2 ≤ S.card), f S := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  obtain h | h | h : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card := by omega
  · simp [h]
  · simp [h]
  · have h0 : S.card ≠ 0 := by omega
    have h1 : S.card ≠ 1 := by omega
    simp [h, h0, h1]

/-- Lemma 5.7(ii) for one edge, as a two-sided bound for the residual count. -/
lemma residual_one_bounds {d r L : ℕ} (hd : 0 < d) {m t C' : ℝ}
    (h : |(d : ℝ) ^ 1 * m / normZ d r L - t| ≤ C' / (d : ℝ)) :
    (t - C' / d) * (normZ d r L / d) ≤ m ∧ m ≤ (t + C' / d) * (normZ d r L / d) := by
  have hZ := normZ_pos hd r L
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : (d : ℝ) ^ 1 * m / normZ d r L * (normZ d r L / d) = m := by
    field_simp
  have hpos : 0 ≤ normZ d r L / d := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · calc (t - C' / d) * (normZ d r L / d)
        ≤ (d : ℝ) ^ 1 * m / normZ d r L * (normZ d r L / d) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = m := hm
  · calc m = (d : ℝ) ^ 1 * m / normZ d r L * (normZ d r L / d) := hm.symm
      _ ≤ (t + C' / d) * (normZ d r L / d) := mul_le_mul_of_nonneg_right (by linarith) hpos

/-- **The first edit scale, the estimate.**  `K` is any graph with as many missing as added
edges; the residual counts are bounded as in Lemma 5.7(i) at every order, and at order one each added
edge loses `δ` against each missing edge up to `ε`. -/
lemma core (G K : SimpleGraph V) {d k : ℕ} {Z B c₀ δ ε : ℝ} (hd : 0 < d) (hk : 1 ≤ k)
    (hZ : 0 ≤ Z) (hB : 0 ≤ B)
    (hEq : (missingEdges G K).card = (addedEdges G K).card)
    (hres : ∀ S ∈ editFam G K, S.card ≤ k →
      (matchCountIn K (Finset.univ \ cover S) (k - S.card) : ℝ)
        ≤ B ^ (S.card + 1) * ((d : ℝ)⁻¹) ^ S.card * Z)
    (hadd : ∀ e ∈ addedEdges G K,
      (matchCountIn K (Finset.univ \ cover {e}) (k - 1) : ℝ) ≤ (c₀ - δ + ε) * (Z / d))
    (hmiss : ∀ e ∈ missingEdges G K,
      (c₀ - ε) * (Z / d) ≤ (matchCountIn K (Finset.univ \ cover {e}) (k - 1) : ℝ))
    (hsmall : 2 * ((addedEdges G K).card : ℝ) * B ≤ d)
    (hneg : -δ + 2 * ε + 4 * B ^ 3 * ((addedEdges G K).card : ℝ) / d ≤ 0) :
    (matchCount G k : ℝ) ≤ matchCount K k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set a := (addedEdges G K).card with ha
  obtain ⟨F, hF⟩ : ∃ F, F = (editFam G K).filter (fun S => S.card ≤ k) := ⟨_, rfl⟩
  have hsplit := sum_split_card F (term K k)
  -- the empty edit
  have h0 : ∑ S ∈ F.filter (fun S => S.card = 0), term K k S = (matchCount K k : ℝ) := by
    have hset : F.filter (fun S => S.card = 0) = {∅} := by
      ext S
      rw [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero, hF, Finset.mem_filter]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨⟨empty_mem_matchFam _, by simp⟩, rfl⟩
    have hcov : cover (∅ : Finset (Sym2 V)) = ∅ := by simp [cover]
    rw [hset, Finset.sum_singleton, term, editSign_empty, hcov, Finset.sdiff_empty,
      Finset.card_empty, Nat.sub_zero, matchCountIn_univ, Int.cast_one, one_mul]
  -- the edits with one edge
  have h1 : ∑ S ∈ F.filter (fun S => S.card = 1), term K k S
      ≤ a * ((c₀ - δ + ε) * (Z / d)) + a * (-((c₀ - ε) * (Z / d))) := by
    have hset : F.filter (fun S => S.card = 1)
        = (addedEdges G K ∪ missingEdges G K).image fun e => ({e} : Finset (Sym2 V)) := by
      rw [← filter_card_one, hF, Finset.filter_filter]
      refine Finset.filter_congr fun S _ => ?_
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [hset, Finset.sum_image (fun e _ e' _ h => Finset.singleton_injective h),
      Finset.sum_union (disjoint_added_missing G K)]
    have hA : ∑ e ∈ addedEdges G K, term K k {e} ≤ a * ((c₀ - δ + ε) * (Z / d)) := by
      refine (Finset.sum_le_card_nsmul _ _ ((c₀ - δ + ε) * (Z / d)) fun e he => ?_).trans
        (le_of_eq (nsmul_eq_mul _ _))
      have hsign : editSign K {e} = 1 := by
        rw [editSign_singleton]
        simp [(mem_addedEdges.mp he).2]
      rw [term, hsign, Finset.card_singleton, Int.cast_one, one_mul]
      exact hadd e he
    have hM : ∑ e ∈ missingEdges G K, term K k {e} ≤ a * (-((c₀ - ε) * (Z / d))) := by
      refine (Finset.sum_le_card_nsmul _ _ (-((c₀ - ε) * (Z / d))) fun e he => ?_).trans
        (le_of_eq (by rw [nsmul_eq_mul, hEq]))
      have hsign : editSign K {e} = -1 := by
        rw [editSign_singleton]
        simp [(mem_missingEdges.mp he).1]
      rw [term, hsign, Finset.card_singleton, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact neg_le_neg (hmiss e he)
    linarith
  -- the edits with at least two edges
  have h2 : ∑ S ∈ F.filter (fun S => 2 ≤ S.card), term K k S
      ≤ B * Z * (2 * a * (B / d)) ^ 2 := by
    have hy0 : 0 ≤ B / d := by positivity
    have hterm : ∀ S ∈ F.filter (fun S => 2 ≤ S.card), term K k S ≤ B * Z * (B / d) ^ S.card := by
      intro S hS
      rw [Finset.mem_filter, hF, Finset.mem_filter] at hS
      have hm := hres S hS.1.1 hS.1.2
      have hm0 : (0 : ℝ) ≤ (matchCountIn K (Finset.univ \ cover S) (k - S.card) : ℝ) :=
        Nat.cast_nonneg _
      calc term K k S
          ≤ 1 * (matchCountIn K (Finset.univ \ cover S) (k - S.card) : ℝ) :=
            mul_le_mul_of_nonneg_right (editSign_cast_le_one K S) hm0
        _ ≤ B ^ (S.card + 1) * ((d : ℝ)⁻¹) ^ S.card * Z := by rw [one_mul]; exact hm
        _ = B * Z * (B / d) ^ S.card := by rw [div_eq_mul_inv, mul_pow, pow_succ]; ring
    have hsub : F.filter (fun S => 2 ≤ S.card)
        ⊆ (addedEdges G K ∪ missingEdges G K).powerset.filter (fun S => 2 ≤ S.card) := by
      intro S hS
      rw [Finset.mem_filter, hF, Finset.mem_filter] at hS
      rw [Finset.mem_filter]
      exact ⟨editFam_subset_powerset G K hS.1.1, hS.2⟩
    have hcard : ((addedEdges G K ∪ missingEdges G K).card : ℝ) = 2 * a := by
      rw [card_changed, hEq]
      push_cast
      ring
    have hle1 : ((addedEdges G K ∪ missingEdges G K).card : ℝ) * (B / d) ≤ 1 := by
      rw [hcard, ← mul_div_assoc, div_le_one hd']
      exact hsmall
    calc ∑ S ∈ F.filter (fun S => 2 ≤ S.card), term K k S
        ≤ ∑ S ∈ F.filter (fun S => 2 ≤ S.card), B * Z * (B / d) ^ S.card :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ S ∈ (addedEdges G K ∪ missingEdges G K).powerset.filter (fun S => 2 ≤ S.card),
            B * Z * (B / d) ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => by positivity)
      _ = B * Z * ∑ S ∈ (addedEdges G K ∪ missingEdges G K).powerset.filter
            (fun S => 2 ≤ S.card), (B / d) ^ S.card := by rw [Finset.mul_sum]
      _ ≤ B * Z * (((addedEdges G K ∪ missingEdges G K).card : ℝ) * (B / d)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_powerset_two_le _ hy0 hle1) (by positivity)
      _ = B * Z * (2 * a * (B / d)) ^ 2 := by rw [hcard]
  -- conclusion
  have halg : (a : ℝ) * ((c₀ - δ + ε) * (Z / d)) + a * (-((c₀ - ε) * (Z / d)))
        + B * Z * (2 * a * (B / d)) ^ 2
      = (a * (Z / d)) * (-δ + 2 * ε + 4 * B ^ 3 * a / d) := by
    field_simp
    ring
  have hnp : (a * (Z / d)) * (-δ + 2 * ε + 4 * B ^ 3 * a / d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  rw [expansion_real G K k, ← hF, hsplit, h0]
  linarith

end Core

end FirstScale

open FirstScale in
/-- **Lemma 5.11**: the first edit scale, from the residual bound (Lemma 5.7(i))
and the residual asymptotics (Lemma 5.7(ii)) for one edge. -/
theorem firstEditScale_of (hres : ResidualBound) (hasym : ResidualAsymptotic) :
    FirstEditScale := by
  intro r L hr hL C
  obtain ⟨C₂, d₁, h₁⟩ := hres r L hr hL C
  obtain ⟨C', d₂, h₂⟩ := hasym r L hr hL C 1
  set B : ℝ := max |C₂| 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  set δ : ℝ := 1 / ((2 * L).factorial : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  set η : ℝ := min (1 / 8) (min (1 / (2 * B)) (δ / (8 * B ^ 3))) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 / 8 := min_le_left _ _
  have hη2 : η ≤ 1 / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ δ / (8 * B ^ 3) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, max (max d₁ d₂) (max (L + 1 + 4 * C) (⌈4 * C' / δ⌉₊ + 1)), hη, ?_⟩
  intro V _ G _ d hd hreg hV cls hsz hadd
  have hd1 : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d₂ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd3 : L + 1 + 4 * C ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd4 : ⌈4 * C' / δ⌉₊ + 1 ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  set K := modelGraph cls partner with hK
  set a := (addedEdges G K).card with ha
  have haη : (a : ℝ) / d ≤ η := by rw [div_le_iff₀ hdR]; exact hadd
  have ha8 : 8 * a ≤ d := by
    have h8 : (a : ℝ) ≤ 1 / 8 * d := hadd.trans (mul_le_mul_of_nonneg_right hη1 hdR.le)
    have h8' : ((8 * a : ℕ) : ℝ) ≤ (d : ℝ) := by push_cast; linarith
    exact_mod_cast h8'
  have hcls : ∀ x, (classOf cls x).card = d :=
    classes_card_eq G hreg hV cls hsz (by rw [← hK, ← ha]; omega)
  have hEq : (missingEdges G K).card = (addedEdges G K).card :=
    card_missing_eq G hreg hV cls hcls
  have hb : chargeSum cls Finset.univ = 0 := chargeSum_univ_eq_zero cls hcls
  have hk : 1 ≤ d * r - L := by
    have : d * 1 ≤ d * r := Nat.mul_le_mul_left d hr
    omega
  have hZ := normZ_pos hdpos r L
  have hcore : (matchCount G (d * r - L) : ℝ) ≤ matchCount K (d * r - L) := by
    refine core G K (Z := normZ d r L) (B := B) (c₀ := tcoef r L 0) (δ := δ) (ε := C' / d)
      hdpos hk hZ.le hB0.le hEq ?_ ?_ ?_ ?_ ?_
    · -- Lemma 5.7(i)
      intro S hS hle
      have h := h₁ V (Fin r × Bool) d hd1 hV (by simp [Fintype.card_prod, mul_comm]) partner
        cls partner_involutive hsz S.card (cover S) (card_cover hS) hle
      refine h.trans ?_
      have hpow : C₂ ^ (S.card + 1) ≤ B ^ (S.card + 1) :=
        calc C₂ ^ (S.card + 1) ≤ |C₂ ^ (S.card + 1)| := le_abs_self _
          _ = |C₂| ^ (S.card + 1) := abs_pow _ _
          _ ≤ B ^ (S.card + 1) := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (by positivity)) hZ.le
    · -- an added edge
      intro e he
      obtain ⟨hc, hq⟩ := chargeSum_added he
      have h := h₂ V d hd2 hV cls hsz (cover {e}) (by rw [hc])
      have hb1 := (residual_one_bounds hdpos h).2
      rw [hb, zero_sub] at hb1
      have ht := tcoef_add_le r L (neg_ne_zero.mpr hq)
      refine hb1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith
    · -- a missing edge
      intro e he
      obtain ⟨hc, hq⟩ := chargeSum_missing he
      have h := h₂ V d hd2 hV cls hsz (cover {e}) (by rw [hc])
      have hb1 := (residual_one_bounds hdpos h).1
      rw [hb, hq, sub_zero] at hb1
      exact hb1
    · -- `2 a B ≤ d`
      have h1 : (a : ℝ) ≤ 1 / (2 * B) * d := hadd.trans (mul_le_mul_of_nonneg_right hη2 hdR.le)
      calc 2 * (a : ℝ) * B ≤ 2 * (1 / (2 * B) * d) * B := by gcongr
        _ = d := by field_simp
    · -- the sign of the total
      have h1 : 2 * (C' / d) ≤ δ / 2 := by
        have hc1 : 4 * C' / δ ≤ (⌈4 * C' / δ⌉₊ : ℝ) := Nat.le_ceil _
        have hc2 : ((⌈4 * C' / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        push_cast at hc2
        have hc3 : 4 * C' / δ ≤ d := by linarith
        rw [div_le_iff₀ hδ] at hc3
        rw [← mul_div_assoc, div_le_iff₀ hdR]
        linarith
      have h2 : 4 * B ^ 3 * (a : ℝ) / d ≤ δ / 2 := by
        have hB3 : (0 : ℝ) < 8 * B ^ 3 := by positivity
        have h3 : (a : ℝ) / d ≤ δ / (8 * B ^ 3) := haη.trans hη3
        rw [le_div_iff₀ hB3] at h3
        rw [mul_div_assoc]
        nlinarith
      linarith
  rw [hK, modelCountBalanced r d V cls hcls] at hcore
  exact_mod_cast hcore

end Fixed

end UpperMatching
