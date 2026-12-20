import UpperMatching.Fixed.Partition.Classes

/-!
# Lemma 6.5, combinatorial half: the pairing of the classes (`proof.md` 751–753)

`G` has all degrees `d`, total defect at most `K d³`, and `cls : V → ι` is a labelling whose
restriction to the good vertices is the partition into classes (`Classes.lean`).

* `gdeg`, `gtot`, `mis`: the good neighbours of `u` with label `j`, all good neighbours, the good
  neighbours with a label other than `j`.
* `IsMaj u j`: `j` is a label with the largest number of good neighbours of `u`.
* `maj_defect`: `d² · mis j u ≤ 4 · defect u` for a majority label `j` of `u`: two good
  neighbours of `u` with different labels have fewer than `d/2` common neighbours, and the defect
  of `u` is `∑_{x,y ∈ N(u)} (d - codeg x y)`.
* `maj_unique_of_rel`: two good vertices of the same class have the same majority label.
* `exists_tau`: the map `τ` sending the label of a class to the majority label of its members is
  an involution, and at most `68 K d` ordered pairs `(u, x)` of adjacent vertices have
  `cls x ≠ τ (cls u)`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Partition

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {ι : Type*}

/-- The number of good neighbours of `u` with label `j`. -/
noncomputable def gdeg (d : ℕ) (cls : V → ι) (j : ι) (u : V) : ℕ :=
  ((nbr G u).filter fun x => Good G d x ∧ cls x = j).card

/-- The number of good neighbours of `u`. -/
noncomputable def gtot (d : ℕ) (u : V) : ℕ := ((nbr G u).filter fun x => Good G d x).card

/-- The number of good neighbours of `u` with a label other than `j`. -/
noncomputable def mis (d : ℕ) (cls : V → ι) (j : ι) (u : V) : ℕ :=
  ((nbr G u).filter fun x => Good G d x ∧ cls x ≠ j).card

/-- `j` is a label with the largest number of good neighbours of `u`. -/
def IsMaj (d : ℕ) (cls : V → ι) (u : V) (j : ι) : Prop :=
  ∀ j', gdeg G d cls j' u ≤ gdeg G d cls j u

variable {G} {d : ℕ} {cls : V → ι}

lemma exists_isMaj [Fintype ι] [Nonempty ι] (u : V) : ∃ j, IsMaj G d cls u j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun j => gdeg G d cls j u) Finset.univ_nonempty
  exact ⟨j, fun j' => hj j' (Finset.mem_univ _)⟩

lemma mis_add_gdeg (j : ι) (u : V) : mis G d cls j u + gdeg G d cls j u = gtot G d u := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (nbr G u).filter fun x => Good G d x)
    (fun x => cls x = j)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  exact (add_comm _ _).trans h1

lemma gdeg_le_mis {i j : ι} (hij : i ≠ j) (u : V) : gdeg G d cls i u ≤ mis G d cls j u := by
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, fun hc => hij (hx.2.2.symm.trans hc)⟩

lemma gtot_ge (h : Reg G d) (u : V) : d ≤ gtot G d u + (bad G d).card := by
  refine (h u).symm.le.trans
    (le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _))
  rw [Finset.mem_union, Finset.mem_filter, mem_bad]
  by_cases hg : Good G d x
  · exact Or.inl ⟨hx, hg⟩
  · exact Or.inr hg

/-- For a majority label `j` of `u`: `d² · mis j u ≤ 4 · defect u`. -/
lemma maj_defect (h : Reg G d)
    (hcls : ∀ u v, Good G d u → Good G d v → (cls u = cls v ↔ d ≤ 2 * codeg G u v))
    {u : V} {j : ι} (hj : IsMaj G d cls u j) (hg : d ≤ 2 * gtot G d u) :
    d ^ 2 * mis G d cls j u ≤ 4 * defect G d u := by
  set GN : Finset V := (nbr G u).filter fun x => Good G d x with hGN
  have h1 : ∀ x ∈ GN, d * mis G d cls j u ≤ 2 * ∑ y ∈ nbr G u, (d - codeg G x y) := by
    intro x hx
    rw [hGN, Finset.mem_filter] at hx
    have h2 : mis G d cls j u ≤ mis G d cls (cls x) u := by
      have a1 := mis_add_gdeg (G := G) (d := d) (cls := cls) j u
      have a2 := mis_add_gdeg (G := G) (d := d) (cls := cls) (cls x) u
      have a3 := hj (cls x)
      omega
    have h3 : d * mis G d cls (cls x) u ≤ 2 * ∑ y ∈ nbr G u, (d - codeg G x y) := by
      have h5 : ∑ _y ∈ (nbr G u).filter (fun y => Good G d y ∧ cls y ≠ cls x), d
          ≤ ∑ y ∈ (nbr G u).filter (fun y => Good G d y ∧ cls y ≠ cls x),
            2 * (d - codeg G x y) := by
        refine Finset.sum_le_sum fun y hy => ?_
        rw [Finset.mem_filter] at hy
        have h4 : ¬ d ≤ 2 * codeg G x y := fun hc =>
          hy.2.2 ((hcls x y hx.2 hy.2.1).mpr hc).symm
        omega
      have h6 : ∑ y ∈ (nbr G u).filter (fun y => Good G d y ∧ cls y ≠ cls x),
            2 * (d - codeg G x y) ≤ ∑ y ∈ nbr G u, 2 * (d - codeg G x y) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rw [Finset.sum_const, smul_eq_mul] at h5
      rw [← Finset.mul_sum (s := nbr G u)] at h6
      unfold mis
      rw [mul_comm]
      exact h5.trans h6
    exact (Nat.mul_le_mul_left d h2).trans h3
  have h2 : GN.card * (d * mis G d cls j u) ≤ 2 * defect G d u := by
    rw [defect_eq_nbr h u, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have h3 : gtot G d u = GN.card := rfl
  rw [h3] at hg
  have h4 : d * (d * mis G d cls j u) ≤ 2 * GN.card * (d * mis G d cls j u) :=
    Nat.mul_le_mul_right _ hg
  calc d ^ 2 * mis G d cls j u = d * (d * mis G d cls j u) := by ring
    _ ≤ 2 * GN.card * (d * mis G d cls j u) := h4
    _ = 2 * (GN.card * (d * mis G d cls j u)) := by ring
    _ ≤ 2 * (2 * defect G d u) := Nat.mul_le_mul_left _ h2
    _ = 4 * defect G d u := by ring

/-- A good vertex has at most `d/8` good neighbours outside its majority label. -/
lemma maj_good (h : Reg G d) (hd : 0 < d)
    (hcls : ∀ u v, Good G d u → Good G d v → (cls u = cls v ↔ d ≤ 2 * codeg G u v))
    {u : V} {j : ι} (hu : Good G d u) (hj : IsMaj G d cls u j) (hg : d ≤ 2 * gtot G d u) :
    8 * mis G d cls j u ≤ d := by
  have h1 := maj_defect h hcls hj hg
  unfold Good at hu
  have h2 : (8 * mis G d cls j u) * d ^ 2 ≤ d * d ^ 2 := by nlinarith
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

/-- Two good vertices of the same class have the same majority label. -/
lemma maj_unique_of_rel (h : Reg G d) (hd : 0 < d)
    (hcls : ∀ u v, Good G d u → Good G d v → (cls u = cls v ↔ d ≤ 2 * codeg G u v))
    {K : ℕ} (hD : ∑ u, defect G d u ≤ K * d ^ 3) (hbig : 100 * K ≤ d)
    {u u' : V} {j j' : ι} (hu : Good G d u) (hu' : Good G d u')
    (hrel : d ≤ 2 * codeg G u u') (hj : IsMaj G d cls u j) (hj' : IsMaj G d cls u' j') :
    j = j' := by
  by_contra hne
  have hb := card_bad_le hd hD
  have hg := gtot_ge h u
  have hg' := gtot_ge h u'
  have m1 := maj_good h hd hcls hu hj (by omega)
  have m2 := maj_good h hd hcls hu' hj' (by omega)
  have hdich := dichotomy h hd hu hu'
  have hc : codeg G u u' ≤ (bad G d).card + mis G d cls j u + mis G d cls j' u' := by
    unfold codeg mis
    refine le_trans (Finset.card_le_card fun x hx => ?_)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_union, mem_bad, Finset.mem_filter, Finset.mem_filter,
      mem_nbr, mem_nbr]
    by_cases hgx : Good G d x
    · by_cases hx1 : cls x = j
      · refine Or.inr ⟨hx.2.2, hgx, fun hx2 => hne (hx1.symm.trans hx2)⟩
      · exact Or.inl (Or.inr ⟨hx.2.1, hgx, hx1⟩)
    · exact Or.inl (Or.inl hgx)
  omega

/-- The pairing of the labels: an involution `τ` such that at most `68 K d` ordered pairs
`(u, x)` of adjacent vertices have `cls x ≠ τ (cls u)`. -/
theorem exists_tau [Fintype ι] [Nonempty ι] (h : Reg G d) (hd : 0 < d) {K : ℕ}
    (hD : ∑ u, defect G d u ≤ K * d ^ 3) (hbig : 1000 * K ≤ d)
    (hcls : ∀ u v, Good G d u → Good G d v → (cls u = cls v ↔ d ≤ 2 * codeg G u v))
    (hrep : ∀ i, ∃ u, Good G d u ∧ cls u = i)
    (hsize : ∀ i, d ≤ (univ.filter fun u => Good G d u ∧ cls u = i).card + 36 * K ∧
        (univ.filter fun u => Good G d u ∧ cls u = i).card ≤ d + 4 * K) :
    ∃ τ : ι → ι, Function.Involutive τ ∧
      (univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ cls p.2 ≠ τ (cls p.1)).card
        ≤ 68 * K * d := by
  have hb := card_bad_le hd hD
  have hK : 100 * K ≤ d := by omega
  have hgt : ∀ u, d ≤ 2 * gtot G d u := fun u => by
    have := gtot_ge h u
    omega
  choose maj hmaj using fun u : V => exists_isMaj (G := G) (d := d) (cls := cls) u
  choose rep hrepg hrepc using hrep
  have hτ : ∀ u, Good G d u → maj u = maj (rep (cls u)) := fun u hu =>
    maj_unique_of_rel h hd hcls hD hK hu (hrepg _)
      ((hcls u (rep (cls u)) hu (hrepg _)).mp (hrepc _).symm) (hmaj u) (hmaj _)
  refine ⟨fun i => maj (rep i), ?_, ?_⟩
  · -- the involution
    intro i
    change maj (rep (maj (rep i))) = i
    by_contra hne
    set j := maj (rep i) with hjdef
    set A : Finset V := univ.filter fun u => Good G d u ∧ cls u = i with hA
    set B : Finset V := univ.filter fun u => Good G d u ∧ cls u = j with hB
    have hcount : ∑ u ∈ A, gdeg G d cls j u = ∑ x ∈ B, gdeg G d cls i x := by
      have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B)
        (r := fun u x => G.Adj u x)
      have h2 : ∀ u, gdeg G d cls j u = (B.bipartiteAbove (fun u x => G.Adj u x) u).card := by
        intro u
        unfold gdeg Finset.bipartiteAbove
        congr 1
        ext x
        simp only [hB, nbr, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have h3 : ∀ x, gdeg G d cls i x = (A.bipartiteBelow (fun u x => G.Adj u x) x).card := by
        intro x
        unfold gdeg Finset.bipartiteBelow
        congr 1
        ext u
        simp only [hA, nbr, Finset.mem_filter, Finset.mem_univ, true_and, G.adj_comm x u]
        tauto
      simp_rw [h2, h3]
      exact h1
    have hAl : ∀ u ∈ A, 3 * d ≤ 4 * gdeg G d cls j u := by
      intro u hu
      rw [hA, Finset.mem_filter] at hu
      have h1 : maj u = j := by rw [hτ u hu.2.1, hu.2.2]
      have h2 := maj_good h hd hcls hu.2.1 (hmaj u) (hgt u)
      rw [h1] at h2
      have h3 := mis_add_gdeg (G := G) (d := d) (cls := cls) j u
      have h4 := gtot_ge h u
      omega
    have hBu : ∀ x ∈ B, 8 * gdeg G d cls i x ≤ d := by
      intro x hx
      rw [hB, Finset.mem_filter] at hx
      have h1 : maj x = maj (rep j) := by rw [hτ x hx.2.1, hx.2.2]
      have h2 := maj_good h hd hcls hx.2.1 (hmaj x) (hgt x)
      have h3 : gdeg G d cls i x ≤ mis G d cls (maj x) x :=
        gdeg_le_mis (fun hc => hne (h1.symm.trans hc.symm)) x
      omega
    have h1 : A.card * (3 * d) ≤ 4 * ∑ u ∈ A, gdeg G d cls j u := by
      rw [← smul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
      exact Finset.sum_le_sum hAl
    have h2 : 8 * ∑ x ∈ B, gdeg G d cls i x ≤ B.card * d := by
      rw [← smul_eq_mul (a := B.card), ← Finset.sum_const, Finset.mul_sum]
      exact Finset.sum_le_sum hBu
    have h3 : (6 * A.card) * d ≤ B.card * d := by
      rw [hcount] at h1
      calc (6 * A.card) * d = 2 * (A.card * (3 * d)) := by ring
        _ ≤ 2 * (4 * ∑ x ∈ B, gdeg G d cls i x) := Nat.mul_le_mul_left _ h1
        _ = 8 * ∑ x ∈ B, gdeg G d cls i x := by ring
        _ ≤ B.card * d := h2
    have h4 : 6 * A.card ≤ B.card := Nat.le_of_mul_le_mul_right h3 hd
    have h5 : d ≤ A.card + 36 * K := (hsize i).1
    have h6 : B.card ≤ d + 4 * K := (hsize j).2
    omega
  · -- the count of the incidences outside the pairing
    have hcard : (univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ cls p.2 ≠ maj (rep (cls p.1))).card
        = ∑ u, (univ.filter fun x => G.Adj u x ∧ cls x ≠ maj (rep (cls u))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
    rw [hcard]
    have hpt : ∀ u, (univ.filter fun x => G.Adj u x ∧ cls x ≠ maj (rep (cls u))).card
        ≤ (if u ∈ bad G d then d else 0) + ((bad G d).filter fun x => G.Adj u x).card
          + mis G d cls (maj u) u := by
      intro u
      by_cases hu : Good G d u
      · rw [← hτ u hu]
        refine le_trans (Finset.card_le_card fun x hx => ?_)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Nat.le_add_left _ _) _))
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_bad, mem_nbr]
        by_cases hgx : Good G d x
        · exact Or.inr ⟨hx.2.1, hgx, hx.2.2⟩
        · exact Or.inl ⟨hgx, hx.2.1⟩
      · have hub : u ∈ bad G d := mem_bad.mpr hu
        rw [ite_eq_left hub]
        have h1 : (univ.filter fun x => G.Adj u x ∧ cls x ≠ maj (rep (cls u))).card ≤ d := by
          rw [← h u]
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter] at hx
          exact mem_nbr.mpr hx.2.1
        omega
    have hs1 : ∑ u, (if u ∈ bad G d then d else 0) = (bad G d).card * d := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    have hs2 : ∑ u, ((bad G d).filter fun x => G.Adj u x).card = (bad G d).card * d := by
      have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset V)) (t := bad G d) (r := fun u x => G.Adj u x)
      unfold Finset.bipartiteAbove Finset.bipartiteBelow at h1
      rw [h1, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← h x]
      congr 1
      ext u
      simp [nbr, G.adj_comm x u]
    have hs3 : (∑ u, mis G d cls (maj u) u) * d ^ 2 ≤ (4 * K * d) * d ^ 2 := by
      have h1 : ∑ u, d ^ 2 * mis G d cls (maj u) u ≤ ∑ u, 4 * defect G d u :=
        Finset.sum_le_sum fun u _ => maj_defect h hcls (hmaj u) (hgt u)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
      nlinarith
    have hs3' : ∑ u, mis G d cls (maj u) u ≤ 4 * K * d :=
      Nat.le_of_mul_le_mul_right hs3 (by positivity)
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hpt u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs1, hs2] at hsum
    have hbd : (bad G d).card * d ≤ 32 * K * d := Nat.mul_le_mul_right _ hb
    have e : 68 * K * d = 32 * K * d + 32 * K * d + 4 * K * d := by ring
    omega

end Partition

end Fixed

end UpperMatching
