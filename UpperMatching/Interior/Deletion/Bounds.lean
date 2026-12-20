import UpperMatching.Interior.Deletion.Coupling
import UpperMatching.Interior.Deletion.Neighbourhood

/-!
# Lemma 4.6: the bounds for one instance

The deterministic part of `proof.md`, C.5, lines 419–428, for one instance `Γ` and one activity
`0 < y ≤ d`.  Put `g(u) = E c_u = ∑_{w ∼ u} p_∅(w)` (`gdeg`).

* `good_of_c9`: if the right side of (C.9) is at most `d K / 2`, every vertex has at least `d/2`
  neighbours `u` with `g(u) ≤ K`;
* `freeProb_ge_of_gdeg_le`: such a vertex has `p_A(u) ≥ 1 / (d (K + l + 2))` for `|A| ≤ l`;
* `freeProb_le_of_good`: then `p_A(v) ≤ 3 (K + l + 3) / y` for every vertex, if `6 l ≤ d`;
* `freeProb_ge_of_good`: then `p_A(v) ≥ 1 / (d (1 + 3 (K + l + 4)))` for every vertex, if
  `6 (l + 1) ≤ d`;
* `freeProb_bounds`: the two bounds with the common factor `P = 1 + 3 (K + l + 4) d / y`;
* `subset_expect_bounds`, `subset_freeDeg_le`: the statements about given disjoint edges.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching.Deletion

variable (Γ : Inst) (y : ℝ)

/-- `g(u) = E c_u`: the expected number of free neighbours of `u` in `G`. -/
noncomputable def gdeg (u : Γ.V) : ℝ := ∑ w ∈ nbr Γ ∅ u, Γ.freeProb y ∅ w

variable {Γ}

lemma gdeg_eq_expect (u : Γ.V) : gdeg Γ y u = Γ.expect y (fun M => (Γ.freeDeg M u : ℝ)) :=
  (expect_freeDeg y u).symm

lemma one_le_d (hy : 0 < y) (hyd : y ≤ Γ.d) : (1 : ℝ) ≤ Γ.d := by
  have h : (0 : ℝ) < Γ.d := hy.trans_le hyd
  have h' : 0 < Γ.d := by exact_mod_cast h
  exact_mod_cast h'

/-- (C.9) and Markov's inequality: at least half of the neighbours of every vertex have
`E c_u ≤ K` (`proof.md`, line 415). -/
lemma good_of_c9 (hy : 0 < y) {K : ℝ} (hK : 0 < K)
    (hc9 : Γ.d * (1 + 1 / y + 2 * Γ.d / y) + 4 * Γ.expect y Γ.W ≤ Γ.d * (K / 2)) (v : Γ.V) :
    Γ.d ≤ 2 * ((nbr Γ ∅ v).filter fun u => gdeg Γ y u ≤ K).card := by
  have h := (sum_expect_freeDeg_le y hy v).trans hc9
  simp only [← gdeg_eq_expect] at h
  have hcard := Finset.card_filter_add_card_filter_not (s := nbr Γ ∅ v)
    (fun u => gdeg Γ y u ≤ K)
  rw [card_nbr_empty] at hcard
  have hg0 : ∀ u, 0 ≤ gdeg Γ y u := fun u =>
    Finset.sum_nonneg fun w _ => (freeProb_pos y hy.le ∅ w).le
  have hb : (((nbr Γ ∅ v).filter fun u => ¬ gdeg Γ y u ≤ K).card : ℝ) * K
      ≤ Γ.d * (K / 2) := by
    calc (((nbr Γ ∅ v).filter fun u => ¬ gdeg Γ y u ≤ K).card : ℝ) * K
        = ∑ u ∈ (nbr Γ ∅ v).filter fun u => ¬ gdeg Γ y u ≤ K, K := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ (nbr Γ ∅ v).filter fun u => ¬ gdeg Γ y u ≤ K, gdeg Γ y u :=
          Finset.sum_le_sum fun u hu => (not_le.mp (Finset.mem_filter.mp hu).2).le
      _ ≤ ∑ u ∈ nbr Γ ∅ v, gdeg Γ y u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => hg0 u
      _ ≤ Γ.d * (K / 2) := h
  have hb' : 2 * (((nbr Γ ∅ v).filter fun u => ¬ gdeg Γ y u ≤ K).card : ℝ) ≤ Γ.d := by
    exact le_of_mul_le_mul_right (by linarith) hK
  have hb'' : 2 * ((nbr Γ ∅ v).filter fun u => ¬ gdeg Γ y u ≤ K).card ≤ Γ.d := by
    exact_mod_cast hb'
  omega

/-- A vertex with `E c_u ≤ K` is free with probability at least `1 / (d (K + l + 2))` after
the deletion of at most `l` other vertices (`proof.md`, line 423). -/
lemma freeProb_ge_of_gdeg_le (hy : 0 < y) (hyd : y ≤ Γ.d) {K : ℝ} {u : Γ.V}
    (hK : gdeg Γ y u ≤ K) {A : Finset Γ.V} {l : ℕ} (hA : A.card ≤ l) (hu : u ∉ A) :
    1 / (Γ.d * (K + l + 2)) ≤ Γ.freeProb y A u := by
  have hrec := freeProb_rec y hy.le hu
  have hd1 := one_le_d y hy hyd
  have hs0 : 0 ≤ ∑ w ∈ nbr Γ A u, Γ.freeProb y (insert u A) w :=
    Finset.sum_nonneg fun w _ => (freeProb_pos y hy.le _ w).le
  have hs : ∑ w ∈ nbr Γ A u, Γ.freeProb y (insert u A) w ≤ K + l + 1 := by
    have hdisj : Disjoint (nbr Γ A u) (insert u A) := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      rcases Finset.mem_insert.mp hw' with rfl | h
      · exact notMem_nbr_self A w hw
      · exact (mem_nbr.mp hw).2 h
    have h1 := abs_le.mp (sum_freeProb_deleted y hy.le (insert u A) (nbr Γ A u) hdisj)
    have h2 : ∑ x ∈ nbr Γ A u, Γ.freeProb y ∅ x ≤ gdeg Γ y u :=
      Finset.sum_le_sum_of_subset_of_nonneg (nbr_subset A u) fun w _ _ =>
        (freeProb_pos y hy.le ∅ w).le
    have h3 : ((insert u A).card : ℝ) ≤ l + 1 := by
      rw [Finset.card_insert_of_notMem hu]
      push_cast
      have : (A.card : ℝ) ≤ l := by exact_mod_cast hA
      linarith
    linarith [h1.1]
  have hp := freeProb_pos y hy.le A u
  have hK0 : 0 ≤ K + l + 1 := hs0.trans hs
  have hle : 1 + y * ∑ w ∈ nbr Γ A u, Γ.freeProb y (insert u A) w ≤ Γ.d * (K + l + 2) := by
    have := mul_le_mul hyd hs hs0 (by linarith : (0 : ℝ) ≤ Γ.d)
    nlinarith
  rw [div_le_iff₀ (by nlinarith)]
  calc (1 : ℝ) = Γ.freeProb y A u
        * (1 + y * ∑ w ∈ nbr Γ A u, Γ.freeProb y (insert u A) w) := hrec.symm
    _ ≤ Γ.freeProb y A u * (Γ.d * (K + l + 2)) := mul_le_mul_of_nonneg_left hle hp.le

/-- If every vertex has `d/2` neighbours with `E c_u ≤ K`, every vertex is free with
probability at most `3 (K + l + 3) / y` after at most `l` deletions (`proof.md`, line 423). -/
lemma freeProb_le_of_good (hy : 0 < y) (hyd : y ≤ Γ.d) {K : ℝ} (hK : 0 ≤ K) {l : ℕ}
    (hd : 6 * l ≤ Γ.d)
    (hgood : ∀ v : Γ.V, Γ.d ≤ 2 * ((nbr Γ ∅ v).filter fun u => gdeg Γ y u ≤ K).card)
    {A : Finset Γ.V} (hA : A.card ≤ l) {v : Γ.V} (hv : v ∉ A) :
    Γ.freeProb y A v ≤ 3 * (K + l + 3) / y := by
  have hrec := freeProb_rec y hy.le hv
  have hd1 := one_le_d y hy hyd
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hc : 0 < K + l + 3 := by linarith
  have hcard : (Γ.d : ℝ) / 3 ≤ ((nbr Γ A v).filter fun u => gdeg Γ y u ≤ K).card := by
    have h1 : ((nbr Γ ∅ v).filter fun u => gdeg Γ y u ≤ K)
        ⊆ ((nbr Γ A v).filter fun u => gdeg Γ y u ≤ K) ∪ A := by
      intro u hu
      rw [Finset.mem_filter] at hu
      by_cases huA : u ∈ A
      · exact Finset.mem_union_right _ huA
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨mem_nbr.mpr ⟨mem_nbr_empty.mp hu.1, huA⟩, hu.2⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := hgood v
    have h4 : Γ.d ≤ 3 * ((nbr Γ A v).filter fun u => gdeg Γ y u ≤ K).card := by omega
    rw [div_le_iff₀ (by norm_num)]
    have h5 : (Γ.d : ℝ) ≤ 3 * (((nbr Γ A v).filter fun u => gdeg Γ y u ≤ K).card : ℝ) := by
      exact_mod_cast h4
    linarith
  have hsum : (((nbr Γ A v).filter fun u => gdeg Γ y u ≤ K).card : ℝ)
      * (1 / (Γ.d * (K + l + 3))) ≤ ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u := by
    calc (((nbr Γ A v).filter fun u => gdeg Γ y u ≤ K).card : ℝ) * (1 / (Γ.d * (K + l + 3)))
        = ∑ u ∈ (nbr Γ A v).filter fun u => gdeg Γ y u ≤ K, 1 / (Γ.d * (K + l + 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ (nbr Γ A v).filter fun u => gdeg Γ y u ≤ K, Γ.freeProb y (insert v A) u := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
          have huA : u ∉ insert v A := by
            rw [Finset.mem_insert, not_or]
            exact ⟨fun h => notMem_nbr_self A v (h ▸ hu1), (mem_nbr.mp hu1).2⟩
          have hcardA : (insert v A).card ≤ l + 1 := by
            rw [Finset.card_insert_of_notMem hv]
            omega
          have := freeProb_ge_of_gdeg_le y hy hyd hu2 hcardA huA
          have e : K + ((l + 1 : ℕ) : ℝ) + 2 = K + l + 3 := by push_cast; ring
          rwa [e] at this
      _ ≤ ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
            (freeProb_pos y hy.le _ u).le
  have hs : 1 / (3 * (K + l + 3)) ≤ ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u := by
    refine le_trans ?_ hsum
    calc 1 / (3 * (K + l + 3)) = (Γ.d : ℝ) / 3 * (1 / (Γ.d * (K + l + 3))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hp := freeProb_pos y hy.le A v
  rw [le_div_iff₀ hy]
  have h1 : Γ.freeProb y A v * y * (1 / (3 * (K + l + 3))) ≤ 1 := by
    calc Γ.freeProb y A v * y * (1 / (3 * (K + l + 3)))
        ≤ Γ.freeProb y A v * y * ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ Γ.freeProb y A v * (1 + y * ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u) := by
          nlinarith
      _ = 1 := hrec
  rwa [mul_one_div, div_le_one (by positivity)] at h1

/-- The universal lower bound (`proof.md`, line 423, "(C.10) once more"). -/
lemma freeProb_ge_of_good (hy : 0 < y) (hyd : y ≤ Γ.d) {K : ℝ} (hK : 0 ≤ K) {l : ℕ}
    (hd : 6 * (l + 1) ≤ Γ.d)
    (hgood : ∀ v : Γ.V, Γ.d ≤ 2 * ((nbr Γ ∅ v).filter fun u => gdeg Γ y u ≤ K).card)
    {A : Finset Γ.V} (hA : A.card ≤ l) {v : Γ.V} (hv : v ∉ A) :
    1 / (Γ.d * (1 + 3 * (K + l + 4))) ≤ Γ.freeProb y A v := by
  have hrec := freeProb_rec y hy.le hv
  have hd1 := one_le_d y hy hyd
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs : ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u
      ≤ Γ.d * (3 * (K + l + 4) / y) := by
    calc ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u
        ≤ ∑ u ∈ nbr Γ A v, 3 * (K + l + 4) / y := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huA : u ∉ insert v A := by
            rw [Finset.mem_insert, not_or]
            exact ⟨fun h => notMem_nbr_self A v (h ▸ hu), (mem_nbr.mp hu).2⟩
          have hcardA : (insert v A).card ≤ l + 1 := by
            rw [Finset.card_insert_of_notMem hv]
            omega
          have := freeProb_le_of_good y hy hyd hK hd hgood hcardA huA
          have e : K + ((l + 1 : ℕ) : ℝ) + 3 = K + l + 4 := by push_cast; ring
          rwa [e] at this
      _ = (nbr Γ A v).card * (3 * (K + l + 4) / y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Γ.d * (3 * (K + l + 4) / y) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_nbr_le A v
  have hp := freeProb_pos y hy.le A v
  have hle : 1 + y * ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u
      ≤ Γ.d * (1 + 3 * (K + l + 4)) := by
    have h1 := mul_le_mul_of_nonneg_left hs hy.le
    have e : y * (Γ.d * (3 * (K + l + 4) / y)) = Γ.d * (3 * (K + l + 4)) := by
      field_simp
    rw [e] at h1
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = Γ.freeProb y A v
        * (1 + y * ∑ u ∈ nbr Γ A v, Γ.freeProb y (insert v A) u) := hrec.symm
    _ ≤ Γ.freeProb y A v * (Γ.d * (1 + 3 * (K + l + 4))) :=
        mul_le_mul_of_nonneg_left hle hp.le

/-- **Lemma 4.6 for one instance**: if the right side of (C.9) is at most `d K / 2` and
`6 (l + 1) ≤ d`, then with `P = 1 + 3 (K + l + 4) d / y` every free probability after at most `l`
deletions lies between `1 / (P d)` and `P / d`. -/
theorem freeProb_bounds (hy : 0 < y) (hyd : y ≤ Γ.d) {K : ℝ} (hK : 0 < K)
    (hc9 : Γ.d * (1 + 1 / y + 2 * Γ.d / y) + 4 * Γ.expect y Γ.W ≤ Γ.d * (K / 2)) {l : ℕ}
    (hd : 6 * (l + 1) ≤ Γ.d) {A : Finset Γ.V} (hA : A.card ≤ l) {v : Γ.V} (hv : v ∉ A) :
    1 / ((1 + 3 * (K + l + 4) * (Γ.d / y)) * Γ.d) ≤ Γ.freeProb y A v ∧
      Γ.freeProb y A v ≤ (1 + 3 * (K + l + 4) * (Γ.d / y)) / Γ.d := by
  have hgood := good_of_c9 y hy hK hc9
  have hd1 := one_le_d y hy hyd
  have hd0 : (0 : ℝ) < Γ.d := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hR : 1 ≤ (Γ.d : ℝ) / y := (one_le_div hy).mpr hyd
  have hc : 0 < 3 * (K + l + 4) := by linarith
  constructor
  · refine le_trans ?_ (freeProb_ge_of_good y hy hyd hK.le hd hgood hA hv)
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hd0.le
    nlinarith
  · refine le_trans (freeProb_le_of_good y hy hyd hK.le (by omega) hgood hA hv) ?_
    rw [le_div_iff₀ hd0, div_mul_eq_mul_div, div_le_iff₀ hy]
    have e : (1 + 3 * (K + l + 4) * ((Γ.d : ℝ) / y)) * y = y + 3 * (K + l + 4) * Γ.d := by
      field_simp
    rw [e]
    nlinarith

/-! ### Given disjoint edges (`proof.md`, line 428) -/

/-- The probability that the vertices of `A` are all free, as a product of successive free
probabilities. -/
lemma Z_ratio_bounds (hy : 0 ≤ y) {P : ℝ} {b : ℕ} (hP0 : 0 ≤ 1 / (P * Γ.d))
    (hP : ∀ A : Finset Γ.V, A.card ≤ b → ∀ v : Γ.V, v ∉ A →
      1 / (P * Γ.d) ≤ Γ.freeProb y A v ∧ Γ.freeProb y A v ≤ P / Γ.d) :
    ∀ A : Finset Γ.V, A.card ≤ b →
      (1 / (P * Γ.d)) ^ A.card ≤ Γ.Z y A / Γ.Z y ∅ ∧
        Γ.Z y A / Γ.Z y ∅ ≤ (P / Γ.d) ^ A.card := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    simp [div_self (Γ.Z_pos hy ∅).ne']
  | insert a A ha ih =>
    intro hc
    rw [Finset.card_insert_of_notMem ha] at hc ⊢
    have hA := ih (by omega)
    have hp := hP A (by omega) a ha
    have hZA := Γ.Z_pos hy A
    have hZ0 := Γ.Z_pos hy ∅
    have e : Γ.Z y (insert a A) / Γ.Z y ∅ = (Γ.Z y A / Γ.Z y ∅) * Γ.freeProb y A a := by
      unfold Inst.freeProb
      field_simp
    rw [e, pow_succ, pow_succ]
    exact ⟨mul_le_mul hA.1 hp.1 hP0 (div_nonneg hZA.le hZ0.le),
      mul_le_mul hA.2 hp.2 (freeProb_pos y hy A a).le (pow_nonneg (hP0.trans (hp.1.trans hp.2)) _)⟩

/-- The probability of containing the edges of a matching `L`. -/
lemma expect_subset_eq {L : Finset (Sym2 Γ.V)} (hL : L ∈ matchFam Γ.G Finset.univ) :
    Γ.expect y (fun M => if L ⊆ M then 1 else 0)
      = y ^ L.card * (Γ.Z y (cover L) / Γ.Z y ∅) := by
  rw [expect_subset, wsum_eq y hL (Finset.disjoint_empty_left _), Finset.union_empty,
    mul_div_assoc]

/-- The probability that the random matching contains `|L| ≤ l` given disjoint edges lies
between `1 / (P' d^{|L|})` and `P' / d^{|L|}` with `P' = P (d/y)^l P^{2l}`. -/
theorem subset_expect_bounds (hy : 0 < y) (hyd : y ≤ Γ.d) {P : ℝ} (hP1 : 1 ≤ P) {l : ℕ}
    (hP : ∀ A : Finset Γ.V, A.card ≤ 2 * l → ∀ v : Γ.V, v ∉ A →
      1 / (P * Γ.d) ≤ Γ.freeProb y A v ∧ Γ.freeProb y A v ≤ P / Γ.d)
    {L : Finset (Sym2 Γ.V)} (hL : L ∈ matchFam Γ.G Finset.univ) (hLl : L.card ≤ l) :
    1 / (P * (((Γ.d : ℝ) / y) ^ l * P ^ (2 * l)) * (Γ.d : ℝ) ^ L.card)
        ≤ Γ.expect y (fun M => if L ⊆ M then 1 else 0) ∧
      Γ.expect y (fun M => if L ⊆ M then 1 else 0)
        ≤ P * (((Γ.d : ℝ) / y) ^ l * P ^ (2 * l)) / (Γ.d : ℝ) ^ L.card := by
  have hd1 := one_le_d y hy hyd
  have hd0 : (0 : ℝ) < Γ.d := by linarith
  have hP0 : (0 : ℝ) < P := by linarith
  have hR : 1 ≤ (Γ.d : ℝ) / y := (one_le_div hy).mpr hyd
  have hcov : (cover L).card = 2 * L.card := card_cover hL
  have hρ := Z_ratio_bounds y hy.le (by positivity) hP (cover L) (by rw [hcov]; omega)
  rw [hcov] at hρ
  rw [expect_subset_eq y hL]
  have hyk : 0 ≤ y ^ L.card := pow_nonneg hy.le _
  have hP'ge : ((Γ.d : ℝ) / y) ^ L.card * P ^ (2 * L.card)
      ≤ P * (((Γ.d : ℝ) / y) ^ l * P ^ (2 * l)) := by
    have h1 : ((Γ.d : ℝ) / y) ^ L.card ≤ ((Γ.d : ℝ) / y) ^ l := pow_le_pow_right₀ hR hLl
    have h2 : P ^ (2 * L.card) ≤ P ^ (2 * l) := pow_le_pow_right₀ hP1 (by omega)
    have h3 : ((Γ.d : ℝ) / y) ^ L.card * P ^ (2 * L.card)
        ≤ ((Γ.d : ℝ) / y) ^ l * P ^ (2 * l) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (0 : ℝ) ≤ ((Γ.d : ℝ) / y) ^ l * P ^ (2 * l) := by positivity
    nlinarith
  constructor
  · calc 1 / (P * (((Γ.d : ℝ) / y) ^ l * P ^ (2 * l)) * (Γ.d : ℝ) ^ L.card)
        ≤ 1 / (((Γ.d : ℝ) / y) ^ L.card * P ^ (2 * L.card) * (Γ.d : ℝ) ^ L.card) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_right hP'ge (by positivity))
      _ = y ^ L.card * (1 / (P * Γ.d)) ^ (2 * L.card) := by
          rw [div_pow, div_pow, one_pow, mul_pow, pow_mul (Γ.d : ℝ) 2, sq, mul_pow]
          field_simp
      _ ≤ y ^ L.card * (Γ.Z y (cover L) / Γ.Z y ∅) := mul_le_mul_of_nonneg_left hρ.1 hyk
  · calc y ^ L.card * (Γ.Z y (cover L) / Γ.Z y ∅)
        ≤ y ^ L.card * (P / Γ.d) ^ (2 * L.card) := mul_le_mul_of_nonneg_left hρ.2 hyk
      _ = (y / Γ.d) ^ L.card * (P ^ (2 * L.card) / (Γ.d : ℝ) ^ L.card) := by
          rw [div_pow, div_pow, pow_mul (Γ.d : ℝ) 2, sq, mul_pow]
          field_simp
      _ ≤ 1 * (P ^ (2 * L.card) / (Γ.d : ℝ) ^ L.card) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_one₀ (by positivity) ((div_le_one hd0).mpr hyd)
      _ ≤ P * (((Γ.d : ℝ) / y) ^ l * P ^ (2 * l)) / (Γ.d : ℝ) ^ L.card := by
          rw [one_mul]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine le_trans ?_ hP'ge
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR)

/-- Conditionally on the presence of the edges of `L`, each vertex has at most `P` free
neighbours in expectation. -/
theorem subset_freeDeg_le (hy : 0 < y) (hyd : y ≤ Γ.d) {P : ℝ} (hP1 : 1 ≤ P) {l : ℕ}
    (hP : ∀ A : Finset Γ.V, A.card ≤ 2 * l → ∀ v : Γ.V, v ∉ A →
      1 / (P * Γ.d) ≤ Γ.freeProb y A v ∧ Γ.freeProb y A v ≤ P / Γ.d)
    {L : Finset (Sym2 Γ.V)} (hL : L ∈ matchFam Γ.G Finset.univ) (hLl : L.card ≤ l) (v : Γ.V) :
    Γ.expect y (fun M => if L ⊆ M then (Γ.freeDeg M v : ℝ) else 0)
      ≤ P * Γ.expect y (fun M => if L ⊆ M then 1 else 0) := by
  have hd1 := one_le_d y hy hyd
  have hd0 : (0 : ℝ) < Γ.d := by linarith
  have hP0 : (0 : ℝ) < P := by linarith
  have hZ0 := Γ.Z_pos hy.le ∅
  have hZc := Γ.Z_pos hy.le (cover L)
  have hcov : (cover L).card ≤ 2 * l := by rw [card_cover hL]; omega
  have hyk : 0 ≤ y ^ L.card := pow_nonneg hy.le _
  rw [expect_subset_freeDeg, expect_subset_eq y hL, div_le_iff₀ hZ0]
  have hterm : ∀ w ∈ nbr Γ ∅ v,
      wsum Γ y L {w} ≤ y ^ L.card * Γ.Z y (cover L) * (P / Γ.d) := by
    intro w _
    by_cases hw : w ∈ cover L
    · rw [wsum_eq_zero_of_not_disjoint y (by simpa using hw)]
      positivity
    · rw [wsum_eq y hL (by simpa using hw), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hyk
      have h := (hP (cover L) hcov w hw).2
      rw [Inst.freeProb, div_le_iff₀ hZc] at h
      have e : cover L ∪ {w} = insert w (cover L) := by
        rw [Finset.union_comm, Finset.insert_eq]
      rw [e, mul_comm]
      exact h
  calc ∑ w ∈ nbr Γ ∅ v, wsum Γ y L {w}
      ≤ ∑ w ∈ nbr Γ ∅ v, y ^ L.card * Γ.Z y (cover L) * (P / Γ.d) := Finset.sum_le_sum hterm
    _ = P * (y ^ L.card * (Γ.Z y (cover L) / Γ.Z y ∅)) * Γ.Z y ∅ := by
        rw [Finset.sum_const, card_nbr_empty, nsmul_eq_mul]
        field_simp

end UpperMatching.Deletion
