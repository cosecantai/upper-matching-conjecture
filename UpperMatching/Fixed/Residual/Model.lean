import UpperMatching.Fixed.Residual.Pieces

/-!
# Residual counts (Lemma 5.7): the complete model at the weight `x = d`

For a labelled partition `cls : V → ι` with an involution `τ` of the labels and a set `T` of
deleted vertices, the complete model minus `T` is a disjoint union of complete bipartite pieces
(two classes exchanged by `τ`) and cliques (a class fixed by `τ`).  Its weighted matching sum at
`x = d` is the product of those of the pieces (`wsum_region_fixed`, `wsum_region_pair`), which are
bounded in `Residual/Pieces.lean`.

* `region_bound`, `model_bound`: the fourth power of the weighted sum, times the clique factors
  `theta`, against `∏_X K (d!)² d^{2(a_X + a_{τX})} e^{2d - a_X - a_{τX}}`;
* `count_bound`: `(m_{k-h}(K₀ - T) d^h)^4 ∏_X θ_X ≤ K^{2r} e^{4h} ((d!)^r d^L)^4` for `|T| = 2h`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Residual

section Model

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

/-- The class `X` minus the deleted vertices. -/
noncomputable def cell (cls : V → ι) (T : Finset V) (X : ι) : Finset V := classOf cls X \ T

lemma mem_cell {cls : V → ι} {T : Finset V} {X : ι} {v : V} :
    v ∈ cell cls T X ↔ cls v = X ∧ v ∉ T := by
  simp [cell, mem_classOf]

/-- The surviving vertices whose class lies in `I`. -/
noncomputable def region (cls : V → ι) (T : Finset V) (I : Finset ι) : Finset V :=
  Finset.univ.filter fun v => cls v ∈ I ∧ v ∉ T

lemma mem_region {cls : V → ι} {T : Finset V} {I : Finset ι} {v : V} :
    v ∈ region cls T I ↔ cls v ∈ I ∧ v ∉ T := by
  simp [region]

lemma region_univ (cls : V → ι) (T : Finset V) :
    region cls T Finset.univ = Finset.univ \ T := by
  ext v
  simp [mem_region]

lemma region_empty (cls : V → ι) (T : Finset V) : region cls T ∅ = ∅ := by
  ext v
  simp [mem_region]

lemma region_eq_cell_union {cls : V → ι} {T : Finset V} {I : Finset ι} {X : ι} (hX : X ∈ I) :
    region cls T I = cell cls T X ∪ region cls T (I.erase X) := by
  ext v
  simp only [mem_region, mem_cell, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : cls v = X
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨⟨h, h1⟩, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨-, h1⟩, h2⟩)
    · exact ⟨h1 ▸ hX, h2⟩
    · exact ⟨h1, h2⟩

lemma card_cell_le {cls : V → ι} {d C : ℕ} (hcell : CellSizes cls d C) (T : Finset V) (X : ι) :
    (cell cls T X).card ≤ d + C :=
  (Finset.card_le_card Finset.sdiff_subset).trans (hcell X).2

lemma sum_card_cell (cls : V → ι) (T : Finset V) :
    ∑ X, (cell cls T X).card = (Finset.univ \ T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun X _ => ?_
  congr 1
  ext v
  simp [mem_cell, and_comm]

variable {cls : V → ι} {τ : ι → ι}

/-- A class fixed by `τ` splits off as a clique. -/
lemma wsum_region_fixed (hτ : Function.Involutive τ) (T : Finset V) {I : Finset ι} {X : ι}
    (hX : X ∈ I) (hfix : τ X = X) (x : ℝ) :
    wsum (modelGraph cls τ) (region cls T I) x
      = wsum (modelGraph cls τ) (cell cls T X) x
          * wsum (modelGraph cls τ) (region cls T (I.erase X)) x := by
  rw [region_eq_cell_union hX]
  refine wsum_union _ ?_ ?_ x
  · rw [Finset.disjoint_left]
    intro v hv hv'
    rw [mem_cell] at hv
    rw [mem_region, Finset.mem_erase] at hv'
    exact hv'.1.1 hv.1
  · intro a ha b hb hadj
    rw [mem_cell] at ha
    rw [mem_region, Finset.mem_erase] at hb
    rw [modelGraph_adj hτ, ha.1, hfix] at hadj
    exact hb.1.1 hadj.2

/-- Two classes exchanged by `τ` split off as a complete bipartite piece. -/
lemma wsum_region_pair (hτ : Function.Involutive τ) (T : Finset V) {I : Finset ι} {X : ι}
    (hX : X ∈ I) (hτX : τ X ∈ I) (hne : τ X ≠ X) (x : ℝ) :
    wsum (modelGraph cls τ) (region cls T I) x
      = wsum (modelGraph cls τ) (cell cls T X ∪ cell cls T (τ X)) x
          * wsum (modelGraph cls τ) (region cls T ((I.erase X).erase (τ X))) x := by
  have h1 : τ X ∈ I.erase X := Finset.mem_erase.mpr ⟨hne, hτX⟩
  rw [region_eq_cell_union hX, region_eq_cell_union h1, ← Finset.union_assoc]
  refine wsum_union _ ?_ ?_ x
  · rw [Finset.disjoint_left]
    intro v hv hv'
    rw [Finset.mem_union, mem_cell, mem_cell] at hv
    rw [mem_region, Finset.mem_erase, Finset.mem_erase] at hv'
    rcases hv with hv | hv
    · exact hv'.1.2.1 hv.1
    · exact hv'.1.1 hv.1
  · intro a ha b hb hadj
    rw [Finset.mem_union, mem_cell, mem_cell] at ha
    rw [mem_region, Finset.mem_erase, Finset.mem_erase] at hb
    rw [modelGraph_adj hτ] at hadj
    rcases ha with ha | ha
    · rw [ha.1] at hadj
      exact hb.1.1 hadj.2
    · rw [ha.1, hτ X] at hadj
      exact hb.1.2.1 hadj.2

lemma wsum_cell_pair (hτ : Function.Involutive τ) (T : Finset V) {X : ι} (hne : τ X ≠ X)
    (x : ℝ) :
    wsum (modelGraph cls τ) (cell cls T X ∪ cell cls T (τ X)) x
      = ∑ j ∈ Finset.range ((cell cls T X).card + 1),
          ((cell cls T X).card.choose j : ℝ) * ((cell cls T (τ X)).card.choose j : ℝ)
            * (j.factorial : ℝ) * x ^ j := by
  refine wsum_bip _ _ _ ?_ ?_ ?_ x
  · intro a ha b hb
    rw [mem_cell] at ha hb
    rw [modelGraph_adj hτ, ha.1, hb.1]
    refine ⟨?_, rfl⟩
    rintro rfl
    exact hne (hb.1.symm.trans ha.1)
  · intro a ha a' ha'
    rw [mem_cell] at ha ha'
    rw [modelGraph_adj hτ, ha.1, ha'.1]
    rintro ⟨-, h⟩
    exact hne h.symm
  · intro b hb b' hb'
    rw [mem_cell] at hb hb'
    rw [modelGraph_adj hτ, hb.1, hb'.1, hτ X]
    rintro ⟨-, h⟩
    exact hne h

lemma wsum_cell_fixed (hτ : Function.Involutive τ) (T : Finset V) {X : ι} (hfix : τ X = X)
    (x : ℝ) :
    wsum (modelGraph cls τ) (cell cls T X) x
      = ∑ j ∈ Finset.range ((cell cls T X).card + 1),
          ((cell cls T X).card.choose (2 * j) : ℝ) * (df j : ℝ) * x ^ j := by
  refine wsum_clique _ _ ?_ x
  intro u hu v hv huv
  rw [mem_cell] at hu hv
  rw [modelGraph_adj hτ, hu.1, hv.1, hfix]
  exact ⟨huv, rfl⟩

/-- The constant of the model bound. -/
noncomputable def KK (C : ℕ) : ℝ := K1 C ^ 2 + K2 C

lemma one_le_K1 (C : ℕ) : 1 ≤ K1 C := by
  unfold K1
  have h1 : (1 : ℝ) ≤ (2 * Real.exp 1) ^ C :=
    one_le_pow₀ (by have := Real.add_one_le_exp 1; linarith)
  have h2 : (1 : ℝ) ≤ Real.exp 8 := by
    have := Real.add_one_le_exp 8
    linarith
  nlinarith

lemma one_le_KK (C : ℕ) : 1 ≤ KK C := by
  unfold KK
  have h1 := one_le_K1 C
  have h2 := K2_pos C
  nlinarith

/-- The clique factor: `|X \ T| + 1` for a class fixed by `τ`, one otherwise. -/
noncomputable def theta (cls : V → ι) (τ : ι → ι) (T : Finset V) (X : ι) : ℝ :=
  if τ X = X then ((cell cls T X).card : ℝ) + 1 else 1

lemma one_le_theta (cls : V → ι) (τ : ι → ι) (T : Finset V) (X : ι) :
    1 ≤ theta cls τ T X := by
  unfold theta
  split_ifs
  · have : (0 : ℝ) ≤ ((cell cls T X).card : ℝ) := Nat.cast_nonneg _
    linarith
  · exact le_rfl

/-- The bound per class. -/
noncomputable def Rb (C d : ℕ) (cls : V → ι) (τ : ι → ι) (T : Finset V) (X : ι) : ℝ :=
  KK C * (d.factorial : ℝ) ^ 2
    * (d : ℝ) ^ (2 * ((cell cls T X).card + (cell cls T (τ X)).card))
    * Real.exp (2 * (d : ℝ) - ((cell cls T X).card : ℝ) - ((cell cls T (τ X)).card : ℝ))

lemma Rb_pos (C d : ℕ) (hd : 1 ≤ d) (cls : V → ι) (τ : ι → ι) (T : Finset V) (X : ι) :
    0 < Rb C d cls τ T X := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have := one_le_KK C
  unfold Rb
  positivity

/-- The model bound on a `τ`-closed set of classes. -/
theorem region_bound (C d : ℕ) (hC : C ≤ d) (hd : 1 ≤ d) (hτ : Function.Involutive τ)
    (hcell : CellSizes cls d C) (T : Finset V) :
    ∀ I : Finset ι, (∀ X ∈ I, τ X ∈ I) →
      wsum (modelGraph cls τ) (region cls T I) d ^ 4 * (∏ X ∈ I, theta cls τ T X)
          * ((d : ℝ) ^ (2 * d)) ^ I.card
        ≤ ∏ X ∈ I, Rb C d cls τ T X := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  intro I
  induction I using Finset.strongInduction with
  | H I ih =>
    intro hI
    rcases Finset.eq_empty_or_nonempty I with rfl | ⟨X, hX⟩
    · simp [region_empty, wsum_empty]
    set a : ℕ := (cell cls T X).card with ha
    have haC : a ≤ d + C := card_cell_le hcell T X
    by_cases hfix : τ X = X
    · -- a clique
      have hI' : ∀ Y ∈ I.erase X, τ Y ∈ I.erase X := by
        intro Y hY
        rw [Finset.mem_erase] at hY ⊢
        refine ⟨fun h => hY.1 ?_, hI Y hY.2⟩
        rw [← hτ Y, h, hfix]
      have h2 := ih (I.erase X) (Finset.erase_ssubset hX) hI'
      have h1 : wsum (modelGraph cls τ) (cell cls T X) d ^ 4
          * (theta cls τ T X * (d : ℝ) ^ (2 * d)) ≤ Rb C d cls τ T X := by
        have hth : theta cls τ T X = (a : ℝ) + 1 := by
          unfold theta
          simp only [hfix, ↓reduceIte, ha]
        rw [wsum_cell_fixed hτ T hfix, hth, Rb, hfix, ← ha]
        refine (clique_bound C d a hC hd haC).trans ?_
        have hK : K2 C ≤ KK C := by
          unfold KK
          nlinarith [sq_nonneg (K1 C)]
        have he : Real.exp (2 * (d : ℝ) - 2 * (a : ℝ))
            = Real.exp (2 * (d : ℝ) - (a : ℝ) - (a : ℝ)) := by
          congr 1
          ring
        rw [he, show 4 * a = 2 * (a + a) by ring]
        gcongr
      rw [wsum_region_fixed hτ T hX hfix, ← Finset.mul_prod_erase I _ hX,
        ← Finset.mul_prod_erase I (Rb C d cls τ T) hX, ← Finset.card_erase_add_one hX, pow_succ]
      calc (wsum (modelGraph cls τ) (cell cls T X) d
              * wsum (modelGraph cls τ) (region cls T (I.erase X)) d) ^ 4
            * (theta cls τ T X * ∏ Y ∈ I.erase X, theta cls τ T Y)
            * (((d : ℝ) ^ (2 * d)) ^ (I.erase X).card * (d : ℝ) ^ (2 * d))
          = (wsum (modelGraph cls τ) (cell cls T X) d ^ 4
              * (theta cls τ T X * (d : ℝ) ^ (2 * d)))
            * (wsum (modelGraph cls τ) (region cls T (I.erase X)) d ^ 4
              * (∏ Y ∈ I.erase X, theta cls τ T Y) * ((d : ℝ) ^ (2 * d)) ^ (I.erase X).card) := by
            ring
        _ ≤ Rb C d cls τ T X * ∏ Y ∈ I.erase X, Rb C d cls τ T Y :=
            mul_le_mul h1 h2
              (mul_nonneg (mul_nonneg (pow_nonneg (wsum_nonneg _ _ hd0.le) _)
                (Finset.prod_nonneg fun Y _ => (zero_le_one.trans (one_le_theta cls τ T Y))))
                (by positivity))
              (Rb_pos C d hd cls τ T X).le
    · -- a complete bipartite piece
      have hτX : τ X ∈ I := hI X hX
      have h1X : τ X ∈ I.erase X := Finset.mem_erase.mpr ⟨hfix, hτX⟩
      set b : ℕ := (cell cls T (τ X)).card with hb
      have hbC : b ≤ d + C := card_cell_le hcell T (τ X)
      have hI' : ∀ Y ∈ (I.erase X).erase (τ X), τ Y ∈ (I.erase X).erase (τ X) := by
        intro Y hY
        rw [Finset.mem_erase, Finset.mem_erase] at hY ⊢
        refine ⟨fun h => hY.2.1 (hτ.injective h), fun h => hY.1 ?_, hI Y hY.2.2⟩
        rw [← h, hτ Y]
      have hss : (I.erase X).erase (τ X) ⊂ I :=
        (Finset.erase_ssubset h1X).trans (Finset.erase_ssubset hX)
      have h2 := ih _ hss hI'
      have hthX : theta cls τ T X = 1 := by
        unfold theta
        simp only [hfix, ↓reduceIte]
      have hthτX : theta cls τ T (τ X) = 1 := by
        have hne : ¬τ (τ X) = τ X := by
          rw [hτ X]
          exact fun h => hfix h.symm
        unfold theta
        simp only [hne, ↓reduceIte]
      have h1 : wsum (modelGraph cls τ) (cell cls T X ∪ cell cls T (τ X)) d ^ 4
          * ((d : ℝ) ^ (2 * d) * (d : ℝ) ^ (2 * d))
          ≤ Rb C d cls τ T X * Rb C d cls τ T (τ X) := by
        rw [wsum_cell_pair hτ T hfix, Rb, Rb, hτ X, ← ha, ← hb]
        have h3 := bip_bound C d a b hC haC hbC
        have h4 := pow_le_pow_left₀ (by positivity) h3 4
        have hK : K1 C ^ 4 ≤ KK C ^ 2 := by
          have h5 : K1 C ^ 2 ≤ KK C := by
            unfold KK
            linarith [(K2_pos C).le]
          calc K1 C ^ 4 = (K1 C ^ 2) ^ 2 := by ring
            _ ≤ KK C ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
        have he : Real.exp ((d : ℝ) - ((a : ℝ) + (b : ℝ)) / 2) ^ 4
            = Real.exp (2 * (d : ℝ) - (a : ℝ) - (b : ℝ))
              * Real.exp (2 * (d : ℝ) - (b : ℝ) - (a : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
        calc (∑ j ∈ Finset.range (a + 1),
                (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j) ^ 4
              * ((d : ℝ) ^ (2 * d) * (d : ℝ) ^ (2 * d))
            = ((∑ j ∈ Finset.range (a + 1),
                (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j)
                * (d : ℝ) ^ d) ^ 4 := by ring
          _ ≤ (K1 C * (d.factorial : ℝ) * (d : ℝ) ^ (a + b)
                * Real.exp ((d : ℝ) - ((a : ℝ) + (b : ℝ)) / 2)) ^ 4 := h4
          _ = K1 C ^ 4 * ((d.factorial : ℝ) ^ 4 * (d : ℝ) ^ (4 * (a + b))
                * (Real.exp (2 * (d : ℝ) - (a : ℝ) - (b : ℝ))
                  * Real.exp (2 * (d : ℝ) - (b : ℝ) - (a : ℝ)))) := by
              rw [← he]
              ring
          _ ≤ KK C ^ 2 * ((d.factorial : ℝ) ^ 4 * (d : ℝ) ^ (4 * (a + b))
                * (Real.exp (2 * (d : ℝ) - (a : ℝ) - (b : ℝ))
                  * Real.exp (2 * (d : ℝ) - (b : ℝ) - (a : ℝ)))) := by
              gcongr
          _ = _ := by ring
      have hcard : I.card = ((I.erase X).erase (τ X)).card + 1 + 1 := by
        rw [Finset.card_erase_add_one h1X, Finset.card_erase_add_one hX]
      rw [wsum_region_pair hτ T hX hτX hfix, ← Finset.mul_prod_erase I _ hX,
        ← Finset.mul_prod_erase (I.erase X) _ h1X,
        ← Finset.mul_prod_erase I (Rb C d cls τ T) hX,
        ← Finset.mul_prod_erase (I.erase X) (Rb C d cls τ T) h1X, hcard, pow_succ, pow_succ,
        hthX, hthτX]
      calc (wsum (modelGraph cls τ) (cell cls T X ∪ cell cls T (τ X)) d
              * wsum (modelGraph cls τ) (region cls T ((I.erase X).erase (τ X))) d) ^ 4
            * (1 * (1 * ∏ Y ∈ (I.erase X).erase (τ X), theta cls τ T Y))
            * (((d : ℝ) ^ (2 * d)) ^ ((I.erase X).erase (τ X)).card * (d : ℝ) ^ (2 * d)
                * (d : ℝ) ^ (2 * d))
          = (wsum (modelGraph cls τ) (cell cls T X ∪ cell cls T (τ X)) d ^ 4
              * ((d : ℝ) ^ (2 * d) * (d : ℝ) ^ (2 * d)))
            * (wsum (modelGraph cls τ) (region cls T ((I.erase X).erase (τ X))) d ^ 4
              * (∏ Y ∈ (I.erase X).erase (τ X), theta cls τ T Y)
              * ((d : ℝ) ^ (2 * d)) ^ ((I.erase X).erase (τ X)).card) := by
            ring
        _ ≤ (Rb C d cls τ T X * Rb C d cls τ T (τ X))
              * ∏ Y ∈ (I.erase X).erase (τ X), Rb C d cls τ T Y :=
            mul_le_mul h1 h2
              (mul_nonneg (mul_nonneg (pow_nonneg (wsum_nonneg _ _ hd0.le) _)
                (Finset.prod_nonneg fun Y _ => (zero_le_one.trans (one_le_theta cls τ T Y))))
                (by positivity))
              (mul_pos (Rb_pos C d hd cls τ T X) (Rb_pos C d hd cls τ T (τ X))).le
        _ = _ := by ring

/-- The model bound on all classes. -/
theorem model_bound (C d : ℕ) (hC : C ≤ d) (hd : 1 ≤ d) (hτ : Function.Involutive τ)
    (hcell : CellSizes cls d C) (T : Finset V) :
    wsum (modelGraph cls τ) (Finset.univ \ T) d ^ 4 * (∏ X, theta cls τ T X)
        * (d : ℝ) ^ (2 * d * Fintype.card ι)
      ≤ KK C ^ Fintype.card ι * (d.factorial : ℝ) ^ (2 * Fintype.card ι)
          * (d : ℝ) ^ (4 * (Finset.univ \ T).card)
          * Real.exp (2 * (d : ℝ) * (Fintype.card ι : ℝ)
              - 2 * ((Finset.univ \ T).card : ℝ)) := by
  have h := region_bound C d hC hd hτ hcell T Finset.univ (fun X _ => Finset.mem_univ _)
  rw [region_univ, Finset.card_univ, ← pow_mul] at h
  refine h.trans (le_of_eq ?_)
  have hsum : ∑ X, (cell cls T (τ X)).card = ∑ X, (cell cls T X).card :=
    Fintype.sum_equiv hτ.toPerm _ _ (fun _ => rfl)
  have hs := sum_card_cell cls T
  unfold Rb
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum,
    ← Real.exp_sum, ← pow_mul]
  congr 2
  · congr 1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum, hs]
    ring
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.cast_sum, ← Nat.cast_sum, hsum, hs]
    ring

/-- The count bound: for `|T| = 2h`, `n = dr - L - h`,
`(m_n(K₀ - T) d^h)^4 ∏_X θ_X ≤ K^{2r} e^{4h} ((d!)^r d^L)^4`. -/
theorem count_bound (C d r L h : ℕ) (hC : C ≤ d) (hd : 1 ≤ d)
    (hV : Fintype.card V = 2 * d * r) (hι : Fintype.card ι = 2 * r)
    (hτ : Function.Involutive τ) (hcell : CellSizes cls d C) (T : Finset V)
    (hT : T.card = 2 * h) (hL : L ≤ d * r) (hh : h ≤ d * r - L) :
    ((matchCountIn (modelGraph cls τ) (Finset.univ \ T) (d * r - L - h) : ℝ) * (d : ℝ) ^ h) ^ 4
        * ∏ X, theta cls τ T X
      ≤ KK C ^ (2 * r) * Real.exp (4 * (h : ℝ))
          * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) ^ 4 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨n, hn⟩ : ∃ n, d * r - L - h = n := ⟨_, rfl⟩
  have hdr : d * r = n + L + h := by omega
  have hs : (Finset.univ \ T).card = 2 * n + 2 * L := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hV, hT, mul_assoc,
      hdr]
    omega
  rw [hn]
  set c : ℝ := (matchCountIn (modelGraph cls τ) (Finset.univ \ T) n : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set Θ : ℝ := ∏ X, theta cls τ T X with hΘ
  have hΘ0 : 0 ≤ Θ := Finset.prod_nonneg fun X _ => zero_le_one.trans (one_le_theta cls τ T X)
  have h1 : c * (d : ℝ) ^ n ≤ wsum (modelGraph cls τ) (Finset.univ \ T) d :=
    matchCountIn_mul_pow_le _ _ hd0.le n
  have h2 := model_bound C d hC hd hτ hcell T
  rw [hι, hs] at h2
  have hexp : Real.exp (2 * (d : ℝ) * ((2 * r : ℕ) : ℝ) - 2 * ((2 * n + 2 * L : ℕ) : ℝ))
      = Real.exp (4 * (h : ℝ)) := by
    congr 1
    have : ((d : ℝ)) * (r : ℝ) = (n : ℝ) + L + h := by exact_mod_cast hdr
    push_cast
    linear_combination 4 * this
  rw [hexp] at h2
  have h3 : (c * (d : ℝ) ^ n) ^ 4 ≤ wsum (modelGraph cls τ) (Finset.univ \ T) d ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have hpow : (d : ℝ) ^ (2 * d * (2 * r)) = (d : ℝ) ^ (4 * n + 4 * L + 4 * h) := by
    congr 1
    rw [show 2 * d * (2 * r) = 4 * (d * r) by ring, hdr]
    ring
  rw [hpow] at h2
  have key : ((c * (d : ℝ) ^ h) ^ 4 * Θ) * (d : ℝ) ^ (8 * n + 4 * L)
      ≤ (KK C ^ (2 * r) * Real.exp (4 * (h : ℝ)) * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) ^ 4)
          * (d : ℝ) ^ (8 * n + 4 * L) := by
    calc ((c * (d : ℝ) ^ h) ^ 4 * Θ) * (d : ℝ) ^ (8 * n + 4 * L)
        = (c * (d : ℝ) ^ n) ^ 4 * Θ * (d : ℝ) ^ (4 * n + 4 * L + 4 * h) := by ring
      _ ≤ wsum (modelGraph cls τ) (Finset.univ \ T) d ^ 4 * Θ
            * (d : ℝ) ^ (4 * n + 4 * L + 4 * h) := by gcongr
      _ ≤ KK C ^ (2 * r) * (d.factorial : ℝ) ^ (2 * (2 * r))
            * (d : ℝ) ^ (4 * (2 * n + 2 * L)) * Real.exp (4 * (h : ℝ)) := h2
      _ = _ := by ring
  exact le_of_mul_le_mul_right key (by positivity)

end Model

end Residual

end Fixed

end UpperMatching
