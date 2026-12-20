import UpperMatching.Interior.Deletion.Basic

/-!
# Lemma 4.6: the neighbourhood estimate (C.9)

`proof.md`, C.5, lines 408–415: for every vertex `v`,

`∑_{u ∼ v} E c_u ≤ d (1 + 1/y + 2 d / y) + 4 E W`      (`sum_expect_freeDeg_le`).

The switching arguments of the source are carried out on partition functions: the weight of the
matchings containing given edges and missing given vertices is `y^{|L|} Z(cover L ∪ F)`
(`wsum_eq`), and the "reverse move" counts are instances of the vertex recursion (`Z_rec_le`).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching.Deletion

variable {Γ : Inst} (y : ℝ)

/-! ### The pointwise inequality -/

/-- `a ≤ 1 + 2 (a b - t) + 2 W` for `t ≤ min(a, b)` (`proof.md`, line 413). -/
lemma arith_le (a b t : ℕ) (ha : t ≤ a) (hb : t ≤ b) :
    (a : ℝ) ≤ 1 + 2 * ((a : ℝ) * b - t)
      + 2 * ((((a : ℝ) - b) ^ 2 + t) / ((1 + (a : ℝ)) * (1 + b))) := by
  have ha' : (t : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (t : ℝ) ≤ b := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · subst hb0
    have ht : t = 0 := Nat.le_zero.mp hb
    subst ht
    have h1 : ((a : ℝ) - 1) / 2 ≤ (a : ℝ) ^ 2 / (1 + a) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, mul_one]
    linarith
  · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have hW : 0 ≤ (((a : ℝ) - b) ^ 2 + t) / ((1 + (a : ℝ)) * (1 + b)) :=
      div_nonneg (add_nonneg (sq_nonneg _) ht0) (mul_nonneg (by linarith) (by linarith))
    rcases Nat.eq_zero_or_pos a with ha0' | ha0'
    · subst ha0'
      have ht : t = 0 := Nat.le_zero.mp ha
      subst ht
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hW ⊢
      linarith
    · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0'
      have h2 : (a : ℝ) - 1 ≤ (a : ℝ) * b - t := by nlinarith
      linarith

lemma commonFree_le_left (M : Finset (Sym2 Γ.V)) (u v : Γ.V) :
    Γ.commonFree M u v ≤ Γ.freeDeg M u := by
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact ⟨hw.1, hw.2.2⟩

lemma commonFree_le_right (M : Finset (Sym2 Γ.V)) (u v : Γ.V) :
    Γ.commonFree M u v ≤ Γ.freeDeg M v := by
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact ⟨hw.2.1, hw.2.2⟩

/-- On the event that `u` is matched to `u'`: `c_u ≤ 1 + 2 (c_u c_{u'} - t) + 2 W_{uu'}`. -/
lemma freeDeg_le_edge (M : Finset (Sym2 Γ.V)) (u u' : Γ.V) :
    (Γ.freeDeg M u : ℝ) ≤ 1 + 2 * ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u')
      + 2 * Γ.Wedge M u u' :=
  arith_le _ _ _ (commonFree_le_left M u u') (commonFree_le_right M u u')

lemma mul_sub_commonFree_nonneg (M : Finset (Sym2 Γ.V)) (u u' : Γ.V) :
    0 ≤ (Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u' := by
  have h1 := commonFree_le_left M u u'
  have h2 := commonFree_le_right M u u'
  have h3 : Γ.commonFree M u u' ≤ Γ.freeDeg M u * Γ.freeDeg M u' := by
    rcases Nat.eq_zero_or_pos (Γ.commonFree M u u') with h | h
    · rw [h]; exact Nat.zero_le _
    · exact h1.trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le h h2))
  have h4 : (Γ.commonFree M u u' : ℝ) ≤ (Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' := by
    exact_mod_cast h3
  linarith

/-- The pointwise inequality behind (C.9): a vertex is free, or matched to some `u'`. -/
lemma freeDeg_le_split (M : Finset (Sym2 Γ.V)) (u : Γ.V) :
    (Γ.freeDeg M u : ℝ) ≤ (if u ∉ cover M then (Γ.freeDeg M u : ℝ) else 0)
      + ∑ u' : Γ.V, (if s(u, u') ∈ M then (1 : ℝ) else 0)
      + 2 * ∑ u' : Γ.V, (if s(u, u') ∈ M then
          ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u') else 0)
      + 2 * ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0) := by
  have h1 : ∀ u' : Γ.V, 0 ≤ (if s(u, u') ∈ M then (1 : ℝ) else 0) := fun u' => by
    split_ifs <;> norm_num
  have h2 : ∀ u' : Γ.V, 0 ≤ (if s(u, u') ∈ M then
      ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u') else 0) := fun u' => by
    split_ifs
    · exact mul_sub_commonFree_nonneg M u u'
    · exact le_rfl
  have h3 : ∀ u' : Γ.V, 0 ≤ (if s(u, u') ∈ M then Γ.Wedge M u u' else 0) := fun u' => by
    split_ifs
    · exact Γ.Wedge_nonneg M u u'
    · exact le_rfl
  have s1 := Finset.sum_nonneg fun u' (_ : u' ∈ (Finset.univ : Finset Γ.V)) => h1 u'
  have s2 := Finset.sum_nonneg fun u' (_ : u' ∈ (Finset.univ : Finset Γ.V)) => h2 u'
  have s3 := Finset.sum_nonneg fun u' (_ : u' ∈ (Finset.univ : Finset Γ.V)) => h3 u'
  by_cases hu : u ∈ cover M
  · obtain ⟨e, he, hue⟩ := mem_cover.mp hu
    obtain ⟨u', rfl⟩ : ∃ u', e = s(u, u') := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨b, rfl⟩
        · exact ⟨a, Sym2.eq_swap⟩
    have t1 := Finset.single_le_sum (fun x _ => h1 x) (Finset.mem_univ u')
    have t2 := Finset.single_le_sum (fun x _ => h2 x) (Finset.mem_univ u')
    have t3 := Finset.single_le_sum (fun x _ => h3 x) (Finset.mem_univ u')
    simp only [he, ↓reduceIte] at t1 t2 t3
    have t4 := freeDeg_le_edge M u u'
    simp only [hu, not_true_eq_false, ↓reduceIte, zero_add]
    linarith
  · simp only [hu, not_false_eq_true, ↓reduceIte]
    linarith

/-! ### The counting identity for `c_u c_{u'} - t` -/

lemma commonFree_cast (M : Finset (Sym2 Γ.V)) (u u' : Γ.V) :
    (Γ.commonFree M u u' : ℝ)
      = ∑ w ∈ nbr Γ ∅ u, if w ∈ nbr Γ ∅ u' ∧ w ∉ cover M then (1 : ℝ) else 0 := by
  have h : (Finset.univ.filter fun w => Γ.G.Adj u w ∧ Γ.G.Adj u' w ∧ w ∉ cover M)
      = (nbr Γ ∅ u).filter fun w => w ∈ nbr Γ ∅ u' ∧ w ∉ cover M := by
    ext w
    simp [mem_nbr_empty]
  rw [Inst.commonFree, h, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

/-- `c_u c_{u'} - t` counts the pairs of distinct free neighbours, one of `u` and one of `u'`. -/
lemma freeDeg_mul_sub (M : Finset (Sym2 Γ.V)) (u u' : Γ.V) :
    (Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u'
      = ∑ w₁ ∈ nbr Γ ∅ u, ∑ w₂ ∈ nbr Γ ∅ u',
          if w₁ ≠ w₂ then (if w₁ ∉ cover M ∧ w₂ ∉ cover M then (1 : ℝ) else 0) else 0 := by
  have hin : ∀ w₁ ∈ nbr Γ ∅ u, (∑ w₂ ∈ nbr Γ ∅ u',
      if w₁ ≠ w₂ then (if w₁ ∉ cover M ∧ w₂ ∉ cover M then (1 : ℝ) else 0) else 0)
      = (if w₁ ∉ cover M then (1 : ℝ) else 0) * (Γ.freeDeg M u' : ℝ)
        - (if w₁ ∈ nbr Γ ∅ u' ∧ w₁ ∉ cover M then (1 : ℝ) else 0) := by
    intro w₁ _
    rw [freeDeg_cast, Finset.mul_sum, eq_sub_iff_add_eq]
    have h : (if w₁ ∈ nbr Γ ∅ u' ∧ w₁ ∉ cover M then (1 : ℝ) else 0)
        = ∑ w₂ ∈ nbr Γ ∅ u', if w₁ = w₂ then (if w₁ ∉ cover M then (1 : ℝ) else 0) else 0 := by
      rw [Finset.sum_ite_eq]
      by_cases h : w₁ ∈ nbr Γ ∅ u' <;> simp [h]
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    by_cases h12 : w₁ = w₂
    · subst h12
      simp
    · by_cases h1 : w₁ ∈ cover M <;> by_cases h2 : w₂ ∈ cover M <;> simp [h12, h1, h2]
  rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, ← Finset.sum_mul, ← freeDeg_cast,
    ← commonFree_cast]

/-! ### The weighted sums -/

/-- `∑_M y^{|M|} 1[u free] c_u(M)`. -/
lemma num_free_eq (u : Γ.V) :
    ∑ M ∈ matchFam Γ.G Finset.univ,
        y ^ M.card * (if u ∉ cover M then (Γ.freeDeg M u : ℝ) else 0)
      = ∑ w ∈ nbr Γ ∅ u, wsum Γ y ∅ {u, w} := by
  unfold wsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases h : u ∈ cover M
  · simp [h]
  · simp [h, freeDeg_cast]

/-- `y E[1_{u free} c_u] ≤ 1` (`proof.md`, line 408). -/
lemma num_free_le (hy : 0 ≤ y) (u : Γ.V) :
    y * ∑ w ∈ nbr Γ ∅ u, wsum Γ y ∅ {u, w} ≤ Γ.Z y ∅ := by
  refine le_trans (le_of_eq ?_) (Z_rec_le y hy (Finset.notMem_empty u))
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [wsum_eq y (empty_mem_matchFam _) (by simp [cover_empty]), cover_empty, Finset.card_empty,
    pow_zero, one_mul]
  congr 1
  ext z
  simp only [Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- `∑_M y^{|M|} 1[u covered]`, as a sum over the possible partners. -/
lemma num_cov_eq (u : Γ.V) :
    ∑ M ∈ matchFam Γ.G Finset.univ,
        y ^ M.card * ∑ u' : Γ.V, (if s(u, u') ∈ M then (1 : ℝ) else 0)
      = ∑ u' : Γ.V, wsum Γ y {s(u, u')} ∅ := by
  unfold wsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp

lemma num_cov_le (hy : 0 ≤ y) (u : Γ.V) :
    ∑ u' : Γ.V, wsum Γ y {s(u, u')} ∅ ≤ Γ.Z y ∅ := by
  refine le_trans (le_of_eq ?_) (Z_rec_le y hy (Finset.notMem_empty u))
  have e := Finset.sum_subset (Finset.subset_univ (nbr Γ ∅ u))
    (f := fun u' => wsum Γ y {s(u, u')} ∅) (fun u' _ hu' => by
      refine wsum_eq_zero_of_notMem y fun hm => hu' ?_
      rw [mem_nbr_empty]
      exact ((mem_matchFam.mp hm).1 _ (Finset.mem_singleton_self _)).1)
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [wsum_eq y (singleton_mem_matchFam (mem_nbr_empty.mp hu')) (Finset.disjoint_empty_left _),
    Finset.card_singleton, pow_one, cover_singleton]
  congr 2
  ext z
  simp only [Finset.mem_union, Finset.notMem_empty, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

variable (Γ)

/-- The weight of the configurations "`u u'` in the matching, `w₁ ∼ u` and `w₂ ∼ u'` free and
distinct". -/
noncomputable def pairW (u u' : Γ.V) : ℝ :=
  ∑ w₁ ∈ nbr Γ ∅ u, ∑ w₂ ∈ nbr Γ ∅ u',
    if w₁ ≠ w₂ then wsum Γ y {s(u, u')} {w₁, w₂} else 0

variable {Γ}

/-- `∑_M y^{|M|} 1[u u' ∈ M] (c_u c_{u'} - t)`. -/
lemma num_pair_eq (u u' : Γ.V) :
    ∑ M ∈ matchFam Γ.G Finset.univ,
        y ^ M.card * (if s(u, u') ∈ M then
          ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u') else 0)
      = pairW Γ y u u' := by
  unfold pairW
  have hpt : ∀ M : Finset (Sym2 Γ.V), (if s(u, u') ∈ M then
      ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u') else 0)
      = ∑ w₁ ∈ nbr Γ ∅ u, ∑ w₂ ∈ nbr Γ ∅ u', if w₁ ≠ w₂ then
          (if {s(u, u')} ⊆ M ∧ Disjoint {w₁, w₂} (cover M) then (1 : ℝ) else 0) else 0 := by
    intro M
    by_cases h : s(u, u') ∈ M
    · simp only [h, ↓reduceIte, Finset.singleton_subset_iff, true_and,
        Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
      exact freeDeg_mul_sub M u u'
    · simp [h]
  simp only [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  by_cases h : w₁ = w₂
  · simp [h]
  · simp [h, wsum]

lemma pairW_eq_zero {u u' : Γ.V} (h : ¬ Γ.G.Adj u u') : pairW Γ y u u' = 0 := by
  unfold pairW
  refine Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => ?_
  split_ifs
  · refine wsum_eq_zero_of_notMem y fun hm => h ?_
    exact ((mem_matchFam.mp hm).1 _ (Finset.mem_singleton_self _)).1
  · rfl

/-- The switching bound `E[1_{u u' ∈ M} (c_u c_{u'} - t)] ≤ 1/y` for a fixed neighbour `u'`
(`proof.md`, lines 409–412: the reverse move determines both new edges). -/
lemma pairW_le (hy : 0 ≤ y) {u u' : Γ.V} (h : Γ.G.Adj u u') :
    y * pairW Γ y u u' ≤ Γ.Z y ∅ := by
  unfold pairW
  rw [Finset.sum_comm]
  have hL := singleton_mem_matchFam h
  have hinner : ∀ w₂ ∈ nbr Γ ∅ u', ∑ w₁ ∈ nbr Γ ∅ u,
      (if w₁ ≠ w₂ then wsum Γ y {s(u, u')} {w₁, w₂} else 0)
      ≤ Γ.Z y (insert w₂ (insert u' ∅)) := by
    intro w₂ _
    by_cases hw₂u : w₂ = u
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun w₁ _ => ?_)) (Γ.Z_pos hy _).le
      split_ifs
      · refine wsum_eq_zero_of_not_disjoint y ?_
        rw [cover_singleton, Finset.disjoint_left]
        intro hd
        exact hd (a := u) (by simp [hw₂u]) (by simp)
      · rfl
    · have huS : u ∉ insert w₂ (insert u' (∅ : Finset Γ.V)) := by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
        exact ⟨Ne.symm hw₂u, h.ne⟩
      refine le_trans ?_ (Z_rec_le y hy huS)
      have e := Finset.sum_subset (nbr_subset (insert w₂ (insert u' ∅)) u)
        (f := fun w₁ => if w₁ ≠ w₂ then wsum Γ y {s(u, u')} {w₁, w₂} else 0)
        (fun w₁ hw₁ hw₁' => by
          have hmem : w₁ ∈ insert w₂ (insert u' (∅ : Finset Γ.V)) := by
            by_contra hc
            exact hw₁' (mem_nbr.mpr ⟨mem_nbr_empty.mp hw₁, hc⟩)
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
          rcases hmem with rfl | rfl
          · simp
          · split_ifs
            · refine wsum_eq_zero_of_not_disjoint y ?_
              rw [cover_singleton, Finset.disjoint_left]
              intro hd
              exact hd (a := w₁) (by simp) (by simp)
            · rfl)
      rw [← e, Finset.mul_sum]
      refine Finset.sum_le_sum fun w₁ _ => ?_
      split_ifs
      · refine le_trans (wsum_le y hy hL _) (le_of_eq ?_)
        rw [Finset.card_singleton, pow_one, cover_singleton]
        congr 2
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, or_false]
        tauto
      · exact mul_nonneg hy (Γ.Z_pos hy _).le
  calc y * ∑ w₂ ∈ nbr Γ ∅ u', ∑ w₁ ∈ nbr Γ ∅ u,
        (if w₁ ≠ w₂ then wsum Γ y {s(u, u')} {w₁, w₂} else 0)
      ≤ y * ∑ w₂ ∈ nbr Γ ∅ u', Γ.Z y (insert w₂ (insert u' ∅)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hy
    _ ≤ Γ.Z y ∅ := Z_rec_le y hy (Finset.notMem_empty u')

/-- `E[1_{u matched}(c_u c_{u'} - t)] ≤ d / y` (`proof.md`, line 411). -/
lemma sum_pairW_le (hy : 0 ≤ y) (u : Γ.V) :
    y * ∑ u' : Γ.V, pairW Γ y u u' ≤ Γ.d * Γ.Z y ∅ := by
  have e := Finset.sum_subset (Finset.subset_univ (nbr Γ ∅ u))
    (f := fun u' => pairW Γ y u u') (fun u' _ hu' =>
      pairW_eq_zero y fun hadj => hu' (mem_nbr_empty.mpr hadj))
  rw [← e, Finset.mul_sum, ← card_nbr_empty u, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun u' hu' => pairW_le y hy (mem_nbr_empty.mp hu')

/-- The numerator form of the estimate for one vertex `u`. -/
lemma num_freeDeg_le (hy : 0 < y) (u : Γ.V) :
    ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * (Γ.freeDeg M u : ℝ)
      ≤ (1 / y + 1 + 2 * Γ.d / y) * Γ.Z y ∅
        + 2 * ∑ M ∈ matchFam Γ.G Finset.univ,
            y ^ M.card * ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0) := by
  have h1 : ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * (Γ.freeDeg M u : ℝ)
      ≤ ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card *
          ((if u ∉ cover M then (Γ.freeDeg M u : ℝ) else 0)
            + ∑ u' : Γ.V, (if s(u, u') ∈ M then (1 : ℝ) else 0)
            + 2 * ∑ u' : Γ.V, (if s(u, u') ∈ M then
                ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u') else 0)
            + 2 * ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0)) :=
    Finset.sum_le_sum fun M _ =>
      mul_le_mul_of_nonneg_left (freeDeg_le_split M u) (pow_nonneg hy.le _)
  have h2 : ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card *
          ((if u ∉ cover M then (Γ.freeDeg M u : ℝ) else 0)
            + ∑ u' : Γ.V, (if s(u, u') ∈ M then (1 : ℝ) else 0)
            + 2 * ∑ u' : Γ.V, (if s(u, u') ∈ M then
                ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u') else 0)
            + 2 * ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0))
      = ∑ w ∈ nbr Γ ∅ u, wsum Γ y ∅ {u, w} + ∑ u' : Γ.V, wsum Γ y {s(u, u')} ∅
        + 2 * ∑ u' : Γ.V, pairW Γ y u u'
        + 2 * ∑ M ∈ matchFam Γ.G Finset.univ,
            y ^ M.card * ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0) := by
    have hC : ∑ u' : Γ.V, pairW Γ y u u' = ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card *
        ∑ u' : Γ.V, (if s(u, u') ∈ M then
          ((Γ.freeDeg M u : ℝ) * Γ.freeDeg M u' - Γ.commonFree M u u') else 0) := by
      simp_rw [← num_pair_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.mul_sum]
    rw [← num_free_eq, ← num_cov_eq, hC]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum (a := (2 : ℝ)),
      mul_left_comm (2 : ℝ)]
  have h3 := num_free_le y hy.le u
  have h4 := num_cov_le y hy.le u
  have h5 := sum_pairW_le y hy.le u
  have h3' : ∑ w ∈ nbr Γ ∅ u, wsum Γ y ∅ {u, w} ≤ 1 / y * Γ.Z y ∅ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hy]
    linarith
  have h5' : ∑ u' : Γ.V, pairW Γ y u u' ≤ Γ.d / y * Γ.Z y ∅ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]
    linarith
  rw [h2] at h1
  have e : (1 / y + 1 + 2 * (Γ.d : ℝ) / y) * Γ.Z y ∅
      = 1 / y * Γ.Z y ∅ + Γ.Z y ∅ + 2 * ((Γ.d : ℝ) / y * Γ.Z y ∅) := by ring
  rw [e]
  linarith

/-- Each matched edge is counted at most twice. -/
lemma sum_Wedge_le (M : Finset (Sym2 Γ.V)) (v : Γ.V) :
    ∑ u ∈ nbr Γ ∅ v, ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0)
      ≤ 2 * Γ.W M := by
  rw [Inst.W, mul_div_cancel₀ _ (two_ne_zero)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
    Finset.sum_nonneg fun u' _ => ?_
  split_ifs
  · exact Γ.Wedge_nonneg M u u'
  · exact le_rfl

/-- **Inequality (C.9)** (`proof.md`, line 414): for every vertex `v`,
`∑_{u ∼ v} E c_u ≤ d (1 + 1/y + 2 d / y) + 4 E W`. -/
theorem sum_expect_freeDeg_le (hy : 0 < y) (v : Γ.V) :
    ∑ u ∈ nbr Γ ∅ v, Γ.expect y (fun M => (Γ.freeDeg M u : ℝ))
      ≤ Γ.d * (1 + 1 / y + 2 * Γ.d / y) + 4 * Γ.expect y Γ.W := by
  have hZ := Γ.Z_pos hy.le ∅
  simp only [expect_eq]
  rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ hZ, add_mul, div_mul_cancel₀ _ hZ.ne']
  have h1 : ∑ u ∈ nbr Γ ∅ v, ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * (Γ.freeDeg M u : ℝ)
      ≤ ∑ u ∈ nbr Γ ∅ v, ((1 / y + 1 + 2 * Γ.d / y) * Γ.Z y ∅
        + 2 * ∑ M ∈ matchFam Γ.G Finset.univ,
            y ^ M.card * ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0)) :=
    Finset.sum_le_sum fun u _ => num_freeDeg_le y hy u
  have h2 : ∑ u ∈ nbr Γ ∅ v, ∑ M ∈ matchFam Γ.G Finset.univ,
        y ^ M.card * ∑ u' : Γ.V, (if s(u, u') ∈ M then Γ.Wedge M u u' else 0)
      ≤ 2 * ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * Γ.W M := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun M _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sum_Wedge_le M v) (pow_nonneg hy.le _)
  rw [Finset.sum_add_distrib, Finset.sum_const, card_nbr_empty, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have e : (Γ.d : ℝ) * (1 + 1 / y + 2 * Γ.d / y) * Γ.Z y ∅
      = Γ.d * ((1 / y + 1 + 2 * Γ.d / y) * Γ.Z y ∅) := by ring
  rw [e]
  linarith

end UpperMatching.Deletion
