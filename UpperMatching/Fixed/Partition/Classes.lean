import UpperMatching.Fixed.Partition.Codeg

/-!
# Lemma 6.5, combinatorial half: the classes (`proof.md` 747–753)

`G` has all degrees `d` (`Reg G d`) and total defect `∑_u defect G d u ≤ K d³`.

* `Good G d u`: the defect of `u` is at most `d³/32`.  At most `32 K` vertices are not good
  (`card_bad_le`).
* `dichotomy`: two good vertices have at least `3d/4` or fewer than `d/4` common neighbours.
* Hence "at least `d/2` common neighbours" is an equivalence relation on the good vertices
  (`rel_trans`); `cl G d u` is the class of `u`.
* `cl_card_bounds`: every class has between `d - 36 K` and `d + 4 K` vertices (for `d ≥ 100 K`).
* `card_classes`: there are exactly `2r` classes when `|V| = 2dr` and `d` is large.
* `exists_labelling`: a labelling `V → Fin (2r)` whose restriction to the good vertices is the
  partition into classes.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Partition

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A vertex is good when its defect is at most `d³/32`. -/
def Good (d : ℕ) (u : V) : Prop := 32 * defect G d u ≤ d ^ 3

/-- The vertices that are not good. -/
noncomputable def bad (d : ℕ) : Finset V := univ.filter fun u => ¬ Good G d u

/-- The class of `u`: the good vertices with at least `d/2` common neighbours with `u`. -/
noncomputable def cl (d : ℕ) (u : V) : Finset V :=
  univ.filter fun v => Good G d v ∧ d ≤ 2 * codeg G u v

/-- The set of classes of good vertices. -/
noncomputable def classes (d : ℕ) : Finset (Finset V) :=
  (univ.filter fun u => Good G d u).image (cl G d)

variable {G} {d : ℕ}

lemma mem_bad {u : V} : u ∈ bad G d ↔ ¬ Good G d u := by simp [bad]

lemma mem_cl {u v : V} : v ∈ cl G d u ↔ Good G d v ∧ d ≤ 2 * codeg G u v := by simp [cl]

/-- A sum of terms each bounded by `k` times the corresponding term of the defect. -/
lemma sum_le_defect (u : V) (S : Finset V) (f : V → ℕ) (k : ℕ)
    (hf : ∀ v ∈ S, f v ≤ k * (codeg G u v * (d - codeg G u v))) :
    ∑ v ∈ S, f v ≤ k * defect G d u := by
  unfold defect
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hf).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S))

/-- If `c < d/2` then `d c ≤ 2 c (d - c)`. -/
lemma low_term {c : ℕ} (hc : ¬ d ≤ 2 * c) : d * c ≤ 2 * (c * (d - c)) := by
  have h1 : d ≤ 2 * (d - c) := by omega
  calc d * c ≤ 2 * (d - c) * c := Nat.mul_le_mul_right _ h1
    _ = 2 * (c * (d - c)) := by ring

/-- If `c ≥ d/2` then `d (d - c) ≤ 2 c (d - c)`. -/
lemma high_term {c : ℕ} (hc : d ≤ 2 * c) : d * (d - c) ≤ 2 * (c * (d - c)) := by
  calc d * (d - c) ≤ 2 * c * (d - c) := Nat.mul_le_mul_right _ hc
    _ = 2 * (c * (d - c)) := by ring

lemma card_bad_le {K : ℕ} (hd : 0 < d) (hD : ∑ u, defect G d u ≤ K * d ^ 3) :
    (bad G d).card ≤ 32 * K := by
  have h1 : (bad G d).card * d ^ 3 ≤ ∑ u ∈ bad G d, 32 * defect G d u := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu => ?_
    have h2 : ¬ Good G d u := mem_bad.mp hu
    unfold Good at h2
    omega
  have h2 : ∑ u ∈ bad G d, 32 * defect G d u ≤ 32 * ∑ u, defect G d u := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have h3 : (bad G d).card * d ^ 3 ≤ (32 * K) * d ^ 3 := by
    calc (bad G d).card * d ^ 3 ≤ 32 * ∑ u, defect G d u := h1.trans h2
      _ ≤ 32 * (K * d ^ 3) := Nat.mul_le_mul_left _ hD
      _ = (32 * K) * d ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- For good `u`, `v` there is `w` with at least `7d/8` common neighbours with `u` and either at
least `7d/8` or fewer than `d/8` common neighbours with `v`. -/
lemma exists_witness (h : Reg G d) (hd : 0 < d) {u v : V} (hu : Good G d u) (hv : Good G d v) :
    ∃ w, 7 * d ≤ 8 * codeg G u w ∧ ¬ (d ≤ 8 * codeg G v w ∧ 8 * codeg G v w < 7 * d) := by
  by_contra hcon
  push Not at hcon
  set A : Finset V := univ.filter fun w => d ≤ 8 * codeg G v w ∧ 8 * codeg G v w < 7 * d with hA
  -- the ambiguous partners of `v` are few
  have h1 : A.card * (7 * d ^ 2) ≤ 64 * defect G d v := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine sum_le_defect v A _ 64 fun w hw => ?_
    rw [hA, Finset.mem_filter] at hw
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (codeg_le h v w)
    have hw1 := hw.2.1
    have hw2 := hw.2.2
    rw [he, Nat.add_sub_cancel_left]
    rw [he] at hw1 hw2
    have hz : (7 * ((codeg G v w : ℤ) + e) ^ 2) ≤ 64 * ((codeg G v w : ℤ) * e) := by
      have a1 : (0 : ℤ) ≤ 7 * (codeg G v w : ℤ) - e := by
        have : (e : ℤ) ≤ 7 * (codeg G v w : ℤ) := by exact_mod_cast (by omega : e ≤ 7 * codeg G v w)
        linarith
      have a2 : (0 : ℤ) ≤ 7 * (e : ℤ) - codeg G v w := by
        have : (codeg G v w : ℤ) ≤ 7 * (e : ℤ) := by exact_mod_cast (by omega : codeg G v w ≤ 7 * e)
        linarith
      nlinarith [mul_nonneg a1 a2]
    exact_mod_cast hz
  -- every vertex is low for `u` or ambiguous for `v`
  have h2 : ∀ w, d * codeg G u w
      ≤ 8 * (codeg G u w * (d - codeg G u w)) + (if w ∈ A then d * d else 0) := by
    intro w
    by_cases hw : 7 * d ≤ 8 * codeg G u w
    · have hwA : w ∈ A := by
        rw [hA, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hcon w hw⟩
      rw [ite_eq_left hwA]
      have := Nat.mul_le_mul_left d (codeg_le h u w)
      omega
    · have h3 : d ≤ 8 * (d - codeg G u w) := by omega
      calc d * codeg G u w ≤ 8 * (d - codeg G u w) * codeg G u w := Nat.mul_le_mul_right _ h3
        _ = 8 * (codeg G u w * (d - codeg G u w)) := by ring
        _ ≤ _ := Nat.le_add_right _ _
  have h3 : d * (d * d) ≤ 8 * defect G d u + A.card * (d * d) := by
    have h4 := Finset.sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => h2 w
    rw [← Finset.mul_sum, sum_codeg h u, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul] at h4
    exact h4
  unfold Good at hu hv
  have h5 : 7 * A.card ≤ 2 * d := by
    have h6 : (7 * A.card) * d ^ 2 ≤ (2 * d) * d ^ 2 := by nlinarith
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  have h7 : 0 < d ^ 3 := by positivity
  nlinarith [Nat.mul_le_mul_right (d * d) h5]

/-- Two good vertices have at least `3d/4` or fewer than `d/4` common neighbours. -/
lemma dichotomy (h : Reg G d) (hd : 0 < d) {u v : V} (hu : Good G d u) (hv : Good G d v) :
    3 * d ≤ 4 * codeg G u v ∨ 4 * codeg G u v < d := by
  obtain ⟨w, hw1, hw2⟩ := exists_witness h hd hu hv
  have t1 := codeg_triangle h u w v
  have t2 := codeg_triangle h v u w
  rw [codeg_comm w v] at t1
  rw [codeg_comm v u] at t2
  omega

/-- "At least `d/2` common neighbours" is transitive on the good vertices. -/
lemma rel_trans (h : Reg G d) (hd : 0 < d) {u v w : V} (hu : Good G d u) (hv : Good G d v)
    (hw : Good G d w) (h1 : d ≤ 2 * codeg G u v) (h2 : d ≤ 2 * codeg G v w) :
    d ≤ 2 * codeg G u w := by
  have d1 := dichotomy h hd hu hv
  have d2 := dichotomy h hd hv hw
  have t := codeg_triangle h u v w
  omega

lemma mem_cl_self (h : Reg G d) {u : V} (hu : Good G d u) : u ∈ cl G d u :=
  mem_cl.mpr ⟨hu, by rw [codeg_self h]; omega⟩

lemma cl_eq_of_rel (h : Reg G d) (hd : 0 < d) {u v : V} (hu : Good G d u) (hv : Good G d v)
    (huv : d ≤ 2 * codeg G u v) : cl G d u = cl G d v := by
  ext w
  rw [mem_cl, mem_cl]
  constructor
  · rintro ⟨hw, h1⟩
    exact ⟨hw, rel_trans h hd hv hu hw (by rwa [codeg_comm]) h1⟩
  · rintro ⟨hw, h1⟩
    exact ⟨hw, rel_trans h hd hu hv hw huv h1⟩

lemma rel_of_cl_eq (h : Reg G d) {u v : V} (hv : Good G d v) (huv : cl G d u = cl G d v) :
    d ≤ 2 * codeg G u v := by
  have h1 := mem_cl_self h hv
  rw [← huv] at h1
  exact (mem_cl.mp h1).2

/-- Two members of a class have at least `d/2` common neighbours. -/
lemma rel_of_mem_cl (h : Reg G d) (hd : 0 < d) {u₀ u v : V} (hu₀ : Good G d u₀)
    (hu : u ∈ cl G d u₀) (hv : v ∈ cl G d u₀) : d ≤ 2 * codeg G u v := by
  rw [mem_cl] at hu hv
  exact rel_trans h hd hu.1 hu₀ hv.1 (by rw [codeg_comm]; exact hu.2) hv.2

/-! ### The size of a class -/

/-- A class and the bad vertices together have at least `15d/16` members. -/
lemma cl_card_lower₀ (h : Reg G d) (hd : 0 < d) {u₀ : V} (hu₀ : Good G d u₀) :
    15 * d ≤ 16 * ((cl G d u₀).card + (bad G d).card) := by
  set H : Finset V := univ.filter fun v => d ≤ 2 * codeg G u₀ v with hH
  have h1 : H.card ≤ (cl G d u₀).card + (bad G d).card := by
    refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_union_le _ _)
    rw [hH, Finset.mem_filter] at hv
    rw [Finset.mem_union, mem_cl, mem_bad]
    by_cases hg : Good G d v
    · exact Or.inl ⟨hg, hv.2⟩
    · exact Or.inr hg
  have h2 : ∀ v, d * codeg G u₀ v
      ≤ 2 * (codeg G u₀ v * (d - codeg G u₀ v)) + (if v ∈ H then d * d else 0) := by
    intro v
    by_cases hv : d ≤ 2 * codeg G u₀ v
    · have hvH : v ∈ H := by
        rw [hH, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hv⟩
      rw [ite_eq_left hvH]
      have := Nat.mul_le_mul_left d (codeg_le h u₀ v)
      omega
    · exact (low_term hv).trans (Nat.le_add_right _ _)
  have h3 : d * (d * d) ≤ 2 * defect G d u₀ + H.card * (d * d) := by
    have h4 := Finset.sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => h2 w
    rw [← Finset.mul_sum, sum_codeg h u₀, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul] at h4
    exact h4
  unfold Good at hu₀
  have h5 : 15 * d ≤ 16 * H.card := by
    have h6 : (15 * d) * d ^ 2 ≤ (16 * H.card) * d ^ 2 := by nlinarith
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  omega

/-- `ℓ² ≤ (2K + ℓ) d` for the size `ℓ` of a class. -/
lemma cl_card_sq_le (h : Reg G d) (hd : 0 < d) {K : ℕ} (hD : ∑ u, defect G d u ≤ K * d ^ 3)
    {u₀ : V} (hu₀ : Good G d u₀) :
    (cl G d u₀).card ^ 2 ≤ (2 * K + (cl G d u₀).card) * d := by
  set X := cl G d u₀ with hX
  have h1 : ∀ u ∈ X, d * (X.card * d) ≤ 2 * defect G d u + d * (d * d) := by
    intro u hu
    have h2 : ∑ v ∈ X, d * (d - codeg G u v) ≤ 2 * defect G d u :=
      sum_le_defect u X _ 2 fun v hv => high_term (rel_of_mem_cl h hd hu₀ hu hv)
    have h3 : ∑ v ∈ X, (d - codeg G u v) + ∑ v ∈ X, codeg G u v = X.card * d := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ =>
        Nat.sub_add_cancel (codeg_le h u v), Finset.sum_const, smul_eq_mul]
    have h4 : ∑ v ∈ X, codeg G u v ≤ d * d := by
      rw [← sum_codeg h u]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [← Finset.mul_sum] at h2
    have h5 : d * (X.card * d) = d * ∑ v ∈ X, (d - codeg G u v) + d * ∑ v ∈ X, codeg G u v := by
      rw [← Nat.mul_add, h3]
    have h6 := Nat.mul_le_mul_left d h4
    omega
  have h2 : X.card * (d * (X.card * d)) ≤ 2 * ∑ u, defect G d u + X.card * (d * (d * d)) := by
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← Finset.mul_sum] at h3
    have h4 : ∑ u ∈ X, defect G d u ≤ ∑ u, defect G d u :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have h3 : X.card ^ 2 * d ^ 2 ≤ ((2 * K + X.card) * d) * d ^ 2 := by nlinarith
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- `ℓ d ≤ ℓ² + ℓ b + 2 K d` for the size `ℓ` of a class and the number `b` of bad vertices. -/
lemma cl_card_mul_le (h : Reg G d) (hd : 0 < d) {K : ℕ} (hD : ∑ u, defect G d u ≤ K * d ^ 3)
    {u₀ : V} (hu₀ : Good G d u₀) :
    (cl G d u₀).card * d
      ≤ (cl G d u₀).card ^ 2 + (cl G d u₀).card * (bad G d).card + 2 * K * d := by
  set X := cl G d u₀ with hX
  have h1 : ∀ u ∈ X, d * (d * d)
      ≤ 2 * defect G d u + X.card * (d * d) + (bad G d).card * (d * d) := by
    intro u hu
    have h2 : ∀ v, d * codeg G u v
        ≤ 2 * (codeg G u v * (d - codeg G u v)) + (if v ∈ X then d * d else 0)
          + (if v ∈ bad G d then d * d else 0) := by
      intro v
      have hle := Nat.mul_le_mul_left d (codeg_le h u v)
      by_cases hvX : v ∈ X
      · rw [ite_eq_left hvX]
        omega
      · by_cases hvb : v ∈ bad G d
        · rw [ite_eq_left hvb]
          omega
        · have hvg : Good G d v := by
            rw [mem_bad] at hvb
            exact not_not.mp hvb
          have hlow : ¬ d ≤ 2 * codeg G u v := by
            intro hc
            apply hvX
            rw [hX, mem_cl] at hu ⊢
            exact ⟨hvg, rel_trans h hd hu₀ hu.1 hvg hu.2 hc⟩
          have := low_term hlow
          omega
    have h4 := Finset.sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => h2 w
    rw [← Finset.mul_sum, sum_codeg h u, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h4
    exact h4
  have h2 : X.card * (d * (d * d)) ≤ 2 * ∑ u, defect G d u
      + X.card * (X.card * (d * d)) + X.card * ((bad G d).card * (d * d)) := by
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, ← Finset.mul_sum] at h3
    have h4 : ∑ u ∈ X, defect G d u ≤ ∑ u, defect G d u :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have h3 : (X.card * d) * d ^ 2
      ≤ (X.card ^ 2 + X.card * (bad G d).card + 2 * K * d) * d ^ 2 := by nlinarith
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- Every class has between `d - 36 K` and `d + 4 K` vertices. -/
lemma cl_card_bounds (h : Reg G d) (hd : 0 < d) {K : ℕ} (hD : ∑ u, defect G d u ≤ K * d ^ 3)
    (hbig : 100 * K ≤ d) {u₀ : V} (hu₀ : Good G d u₀) :
    d ≤ (cl G d u₀).card + 36 * K ∧ (cl G d u₀).card ≤ d + 4 * K := by
  have hb := card_bad_le hd hD
  have h0 := cl_card_lower₀ h hd hu₀
  have h1 := cl_card_sq_le h hd hD hu₀
  have h2 := cl_card_mul_le h hd hD hu₀
  set ℓ := (cl G d u₀).card with hℓ
  set b := (bad G d).card with hb'
  have h3 : d ≤ 2 * ℓ := by omega
  have e2 : K * d ≤ K * (2 * ℓ) := Nat.mul_le_mul_left _ h3
  have e3 : ℓ * b ≤ ℓ * (32 * K) := Nat.mul_le_mul_left _ hb
  constructor
  · by_contra hcon
    have e1 : ℓ * (ℓ + 36 * K + 1) ≤ ℓ * d := Nat.mul_le_mul_left _ (by omega)
    have : ℓ = 0 := by nlinarith
    omega
  · by_contra hcon
    have e1 : ℓ * (d + 4 * K + 1) ≤ ℓ * ℓ := Nat.mul_le_mul_left _ (by omega)
    have : ℓ = 0 := by nlinarith
    omega

/-! ### The number of classes -/

lemma mem_classes {X : Finset V} : X ∈ classes G d ↔ ∃ u, Good G d u ∧ cl G d u = X := by
  simp [classes]

lemma card_classes (h : Reg G d) (hd : 0 < d) {K r : ℕ} (hD : ∑ u, defect G d u ≤ K * d ^ 3)
    (hV : Fintype.card V = 2 * d * r) (hbig : 1000 * (K + 1) * (r + 1) ≤ d) :
    (classes G d).card = 2 * r := by
  have hK : 100 * K ≤ d := by nlinarith
  have hb := card_bad_le hd hD
  set S : Finset V := univ.filter fun u => Good G d u with hS
  have hfib : ∀ X ∈ classes G d, (S.filter fun a => cl G d a = X) = X := by
    intro X hX
    obtain ⟨u₀, hu₀, rfl⟩ := mem_classes.mp hX
    ext a
    rw [Finset.mem_filter, hS, Finset.mem_filter, mem_cl]
    constructor
    · rintro ⟨⟨-, ha⟩, hc⟩
      exact ⟨ha, rel_of_cl_eq h ha hc.symm⟩
    · rintro ⟨ha, hc⟩
      exact ⟨⟨Finset.mem_univ _, ha⟩, (cl_eq_of_rel h hd hu₀ ha hc).symm⟩
  have hsum : S.card = ∑ X ∈ classes G d, X.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cl G d) (t := classes G d)]
    · exact Finset.sum_congr rfl fun X hX => by rw [hfib X hX]
    · intro u hu
      exact Finset.mem_image_of_mem _ hu
  have htot : S.card + (bad G d).card = 2 * d * r := by
    rw [← hV, ← Finset.card_univ, hS, bad]
    exact Finset.card_filter_add_card_filter_not _
  have hlow : (classes G d).card * (d - 36 * K) ≤ S.card := by
    rw [hsum, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun X hX => ?_
    obtain ⟨u₀, hu₀, rfl⟩ := mem_classes.mp hX
    have := (cl_card_bounds h hd hD hK hu₀).1
    omega
  have hupp : S.card ≤ (classes G d).card * (d + 4 * K) := by
    rw [hsum, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun X hX => ?_
    obtain ⟨u₀, hu₀, rfl⟩ := mem_classes.mp hX
    exact (cl_card_bounds h hd hD hK hu₀).2
  set m := (classes G d).card with hm
  obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (show 36 * K ≤ d by omega)
  rw [hd', Nat.add_sub_cancel_left] at hlow
  have hbig' : 1000 * (K * r) + 1000 * K + 1000 * r + 1000 ≤ d := by nlinarith
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have e1 : (m + 1) * (d + 4 * K) ≤ (2 * r) * (d + 4 * K) := Nat.mul_le_mul_right _ hlt
    nlinarith
  · have e1 : (2 * r + 1) * d' ≤ m * d' := Nat.mul_le_mul_right _ hgt
    nlinarith

/-- A labelling by `Fin (2r)` whose restriction to the good vertices is the partition into
classes; every label is used by a good vertex and every class has `d + O(K)` vertices. -/
theorem exists_labelling (h : Reg G d) (hd : 0 < d) {K r : ℕ} (hr : 0 < r)
    (hD : ∑ u, defect G d u ≤ K * d ^ 3) (hV : Fintype.card V = 2 * d * r)
    (hbig : 1000 * (K + 1) * (r + 1) ≤ d) :
    ∃ cls : V → Fin (2 * r),
      (∀ u v, Good G d u → Good G d v → (cls u = cls v ↔ d ≤ 2 * codeg G u v)) ∧
      (∀ i, ∃ u, Good G d u ∧ cls u = i) ∧
      (∀ i, d ≤ (univ.filter fun u => Good G d u ∧ cls u = i).card + 36 * K ∧
        (univ.filter fun u => Good G d u ∧ cls u = i).card ≤ d + 4 * K) := by
  have hK : 100 * K ≤ d := by nlinarith
  have hmem : ∀ u, Good G d u → cl G d u ∈ classes G d := fun u hu => mem_classes.mpr ⟨u, hu, rfl⟩
  let e : (classes G d) ≃ Fin (2 * r) := Finset.equivFinOfCardEq (card_classes h hd hD hV hbig)
  let cls : V → Fin (2 * r) := fun u =>
    if hu : Good G d u then e ⟨cl G d u, hmem u hu⟩ else ⟨0, by omega⟩
  have hcls : ∀ u (hu : Good G d u), cls u = e ⟨cl G d u, hmem u hu⟩ := fun u hu => dite_eq_left hu
  have h1 : ∀ u v, Good G d u → Good G d v → (cls u = cls v ↔ d ≤ 2 * codeg G u v) := by
    intro u v hu hv
    rw [hcls u hu, hcls v hv, e.apply_eq_iff_eq, Subtype.mk_eq_mk]
    exact ⟨rel_of_cl_eq h hv, cl_eq_of_rel h hd hu hv⟩
  have h2 : ∀ i, ∃ u, Good G d u ∧ cls u = i := by
    intro i
    obtain ⟨u, hu, hX⟩ := mem_classes.mp (e.symm i).2
    refine ⟨u, hu, ?_⟩
    rw [hcls u hu]
    have : (⟨cl G d u, hmem u hu⟩ : classes G d) = e.symm i := Subtype.ext hX
    rw [this, e.apply_symm_apply]
  refine ⟨cls, h1, h2, fun i => ?_⟩
  obtain ⟨u₀, hu₀, rfl⟩ := h2 i
  have h3 : (univ.filter fun u => Good G d u ∧ cls u = cls u₀) = cl G d u₀ := by
    ext a
    rw [Finset.mem_filter, mem_cl]
    constructor
    · rintro ⟨-, ha, hc⟩
      exact ⟨ha, (h1 u₀ a hu₀ ha).mp hc.symm⟩
    · rintro ⟨ha, hc⟩
      exact ⟨Finset.mem_univ _, ha, ((h1 u₀ a hu₀ ha).mpr hc).symm⟩
  rw [h3]
  exact cl_card_bounds h hd hD hK hu₀

end Partition

end Fixed

end UpperMatching
