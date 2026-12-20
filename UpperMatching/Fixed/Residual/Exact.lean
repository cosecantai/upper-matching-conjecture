import UpperMatching.Fixed.Residual.Model

/-!
# Residual counts (Lemma 6.6): the exact formulas for a paired labelling

For a paired labelling `cls : V → Fin r × Bool` and a set `T` of deleted vertices, with
`a p = |X_{(p,true)} \ T|` and `b p = |X_{(p,false)} \ T|`:

* `matchPoly_paired`: the matching polynomial of the complete model minus `T` is
  `∏_p kPoly (a p) (b p)`;
* `count_paired`: `m_n(K₀ - T) = ∑_j ∏_p C(a_p, j_p) C(b_p, j_p) j_p!` over the vectors `j` with
  `∑_p j_p = n` (`coeff_prod`);
* `sum_reindex`: such a sum, rewritten as a sum over the vectors `k` of numbers of uncovered
  vertices per class, `k (p, true) = a_p - j_p`, `k (p, false) = b_p - j_p`;
* `tcoef_eq_sum`: `tcoef r L w = ∑_k ∏_X 1 / k_X!` over the vectors `k` with `∑_X k_X = 2L` and
  `k (p, true) - k (p, false) = w_p` (the multinomial theorem in the group algebra of `ℤ^r`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Residual

/-! ### Coefficients of a product of polynomials -/

lemma coeff_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ[X]) :
    ∀ n : ℕ, (∏ i ∈ s, f i).coeff n
      = ∑ l ∈ Finset.piAntidiag s n, ∏ i ∈ s, (f i).coeff (l i) := by
  induction s using Finset.cons_induction with
  | empty =>
    intro n
    cases n <;> simp [Polynomial.coeff_one]
  | cons a s has ih =>
    intro n
    rw [Finset.prod_cons, Polynomial.coeff_mul, Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_map, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_piAntidiag] at hg
    have hga : g a = 0 := by
      by_contra h
      exact has (hg.2 a h)
    rw [Finset.prod_cons]
    simp only [addRightEmbedding_apply, Pi.add_apply, ite_true, hga, zero_add]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => has (h ▸ hi)
    simp [hia]

/-- The coefficients of the matching polynomial of `G[S]` are the counts `m_n(G[S])`. -/
lemma matchPoly_coeff_in {V : Type*} (G : SimpleGraph V) (S : Finset V) (n : ℕ) :
    (matchPoly G S).coeff n = (matchCountIn G S n : ℚ) := by
  rw [matchCountIn, matchPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M.card = n
  · simp [h]
  · have h' : ¬ n = M.card := fun h'' => h h''.symm
    simp [h, h']

/-! ### The paired model -/

section Paired

variable {V : Type*} [Fintype V] {r : ℕ}

/-- The surviving vertices whose pair lies in `I`. -/
noncomputable def pregion (cls : V → Fin r × Bool) (T : Finset V) (I : Finset (Fin r)) :
    Finset V :=
  Finset.univ.filter fun v => (cls v).1 ∈ I ∧ v ∉ T

lemma mem_pregion {cls : V → Fin r × Bool} {T : Finset V} {I : Finset (Fin r)} {v : V} :
    v ∈ pregion cls T I ↔ (cls v).1 ∈ I ∧ v ∉ T := by
  simp [pregion]

lemma matchPoly_pregion (cls : V → Fin r × Bool) (T : Finset V) (I : Finset (Fin r)) :
    matchPoly (modelGraph cls partner) (pregion cls T I)
      = ∏ p ∈ I, kPoly (cell cls T (p, true)).card (cell cls T (p, false)).card := by
  induction I using Finset.induction_on with
  | empty =>
    have h : pregion cls T ∅ = ∅ := by
      ext v
      simp [mem_pregion]
    rw [h, matchPoly_empty, Finset.prod_empty]
  | insert p I hp ih =>
    have hsplit : pregion cls T (insert p I)
        = (cell cls T (p, true) ∪ cell cls T (p, false)) ∪ pregion cls T I := by
      ext v
      simp only [mem_pregion, Finset.mem_union, mem_cell, Finset.mem_insert]
      rcases hv : cls v with ⟨q, s⟩
      cases s <;> simp <;> tauto
    rw [hsplit, matchPoly_union, ih, Finset.prod_insert hp]
    · congr 1
      refine NoDefectAux.matchPoly_completeBipartite _ _ _ ?_ ?_ ?_
      · intro a ha b hb
        rw [mem_cell] at ha hb
        rw [modelGraph_partner_adj, ha.1, hb.1]
        rfl
      · intro a ha a' ha'
        rw [mem_cell] at ha ha'
        rw [modelGraph_partner_adj, ha.1, ha'.1]
        simp [partner]
      · intro b hb b' hb'
        rw [mem_cell] at hb hb'
        rw [modelGraph_partner_adj, hb.1, hb'.1]
        simp [partner]
    · rw [Finset.disjoint_left]
      intro v hv hv'
      rw [Finset.mem_union, mem_cell, mem_cell] at hv
      rw [mem_pregion] at hv'
      rcases hv with hv | hv
      · exact hp (by simpa [hv.1] using hv'.1)
      · exact hp (by simpa [hv.1] using hv'.1)
    · intro a ha b hb hadj
      rw [Finset.mem_union, mem_cell, mem_cell] at ha
      rw [mem_pregion] at hb
      rw [modelGraph_partner_adj] at hadj
      have h1 : (cls b).1 = (cls a).1 := by rw [hadj]; rfl
      rcases ha with ha | ha
      · exact hp (by simpa [h1, ha.1] using hb.1)
      · exact hp (by simpa [h1, ha.1] using hb.1)

/-- The matching polynomial of the complete model of a paired labelling, minus `T`. -/
lemma matchPoly_paired (cls : V → Fin r × Bool) (T : Finset V) :
    matchPoly (modelGraph cls partner) (Finset.univ \ T)
      = ∏ p, kPoly (cell cls T (p, true)).card (cell cls T (p, false)).card := by
  rw [← matchPoly_pregion cls T Finset.univ]
  congr 1
  ext v
  simp [mem_pregion]

/-- The exact count: a sum over the numbers of edges in each pair. -/
lemma count_paired (cls : V → Fin r × Bool) (T : Finset V) (n : ℕ) :
    (matchCountIn (modelGraph cls partner) (Finset.univ \ T) n : ℝ)
      = ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n,
          ∏ p, (((cell cls T (p, true)).card.choose (j p) : ℝ)
            * ((cell cls T (p, false)).card.choose (j p) : ℝ) * ((j p).factorial : ℝ)) := by
  have h : (matchCountIn (modelGraph cls partner) (Finset.univ \ T) n : ℚ)
      = ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n,
          ∏ p, (((cell cls T (p, true)).card.choose (j p) : ℚ)
            * ((cell cls T (p, false)).card.choose (j p) : ℚ) * ((j p).factorial : ℚ)) := by
    rw [← matchPoly_coeff_in, matchPoly_paired, coeff_prod]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun p _ => ?_
    rw [kPoly_coeff]
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  simp only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_prod, Rat.cast_mul] at h'
  exact h'

end Paired

/-! ### From the numbers of edges per pair to the numbers of uncovered vertices per class -/

lemma sum_reindex (r n L : ℕ) (a b : Fin r → ℕ)
    (hs : ∑ p, a p + ∑ p, b p = 2 * n + 2 * L) (ha : ∀ p, 2 * L ≤ a p)
    (F : (Fin r → ℕ) → ℝ) (hF : ∀ j, (∃ p, a p < j p ∨ b p < j p) → F j = 0) :
    ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n, F j
      = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r × Bool)) (2 * L),
          if (∀ p, (k (p, true) : ℤ) - (k (p, false) : ℤ) = (a p : ℤ) - (b p : ℤ))
            then F (fun p => a p - k (p, true)) else 0 := by
  rw [← Finset.sum_filter]
  have hL : ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n, F j
      = ∑ j ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin r)) n).filter
          (fun j => ∀ p, j p ≤ a p ∧ j p ≤ b p), F j := by
    rw [Finset.sum_filter_of_ne]
    intro j _ hj p
    by_contra hcon
    exact hj (hF j ⟨p, by omega⟩)
  rw [hL]
  refine Finset.sum_nbij' (fun j X => if X.2 then a X.1 - j X.1 else b X.1 - j X.1)
    (fun k p => a p - k (p, true)) ?_ ?_ ?_ ?_ ?_
  · -- from edges to vacancies
    intro j hj
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hj
    obtain ⟨⟨hsum, -⟩, hQ⟩ := hj
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ => Finset.mem_univ _⟩, ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      have h1 : ∑ p, (a p - j p) + ∑ p, (b p - j p) + 2 * ∑ p, j p = ∑ p, a p + ∑ p, b p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by
          have := hQ p
          omega
      rw [Finset.sum_add_distrib]
      rw [hsum] at h1
      omega
    · intro p
      have := hQ p
      simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
  · -- from vacancies to edges
    intro k hk
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    obtain ⟨⟨hsum, -⟩, hP⟩ := hk
    have hk_le : ∀ p, k (p, true) ≤ a p := fun p =>
      (hsum ▸ Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (p, true))).trans (ha p)
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ => Finset.mem_univ _⟩, ?_⟩
    · rw [Fintype.sum_prod_type] at hsum
      simp only [Fintype.sum_bool] at hsum
      rw [Finset.sum_add_distrib] at hsum
      have h1 : ∑ p, ((a p - k (p, true)) + k (p, true)) = ∑ p, a p :=
        Finset.sum_congr rfl fun p _ => by
          have := hk_le p
          omega
      rw [Finset.sum_add_distrib] at h1
      have h2 : ((∑ p, k (p, true) : ℕ) : ℤ) - ((∑ p, k (p, false) : ℕ) : ℤ)
          = ((∑ p, a p : ℕ) : ℤ) - ((∑ p, b p : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => hP p
      omega
    · intro p
      have h1 := hk_le p
      have h2 := hP p
      refine ⟨Nat.sub_le _ _, ?_⟩
      show a p - k (p, true) ≤ b p
      omega
  · intro j hj
    rw [Finset.mem_filter] at hj
    funext p
    have := hj.2 p
    simp only [ite_true]
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    obtain ⟨⟨hsum, -⟩, hP⟩ := hk
    have hk_le : ∀ p, k (p, true) ≤ a p := fun p =>
      (hsum ▸ Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (p, true))).trans (ha p)
    funext X
    rcases X with ⟨p, s⟩
    have h1 := hk_le p
    have h2 := hP p
    cases s
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [ite_true]
      omega
  · intro j hj
    rw [Finset.mem_filter] at hj
    congr 1
    funext p
    have := hj.2 p
    simp only [ite_true]
    omega

/-! ### The vacancy coefficients -/

/-- The number of words with a given total charge, by the multinomial theorem in the group
algebra of `ℤ^r`. -/
lemma card_words (r N : ℕ) (w : Fin r → ℤ) :
    ((Finset.univ.filter fun f : Fin N → Fin r × Bool => ∑ i, charge (f i) = w).card : ℚ)
      = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r × Bool)) N,
          if ∑ X, k X • charge X = w then (Nat.multinomial Finset.univ k : ℚ) else 0 := by
  have h1 := Fintype.sum_pow (fun X : Fin r × Bool =>
    (AddMonoidAlgebra.single (charge X) (1 : ℚ) : AddMonoidAlgebra ℚ (Fin r → ℤ))) N
  have h2 := Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun X : Fin r × Bool =>
    (AddMonoidAlgebra.single (charge X) (1 : ℚ) : AddMonoidAlgebra ℚ (Fin r → ℤ))) N
  rw [h1] at h2
  have h3 := congrArg (fun x => x.coeff w) h2
  simp only [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finset.prod_const_one, one_pow,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one] at h3
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact h3

lemma charge_sum_apply {r : ℕ} (k : Fin r × Bool → ℕ) (p : Fin r) :
    (∑ X, k X • charge X) p = (k (p, true) : ℤ) - (k (p, false) : ℤ) := by
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Pi.smul_apply, charge, nsmul_eq_mul, ite_true,
    Bool.false_eq_true, ite_false]
  rw [Finset.sum_eq_single p]
  · simp
    ring
  · intro q _ hq
    simp [hq]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- `tcoef r L w = ∑_k ∏_X 1 / k_X!`, the sum over the vectors `k` of numbers of uncovered
vertices per class with `∑_X k_X = 2L` and total charge `w`. -/
lemma tcoef_eq_sum (r L : ℕ) (w : Fin r → ℤ) :
    tcoef r L w
      = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r × Bool)) (2 * L),
          if (∀ p, (k (p, true) : ℤ) - (k (p, false) : ℤ) = w p)
            then ∏ X, (((k X).factorial : ℝ))⁻¹ else 0 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (card_words r (2 * L) w)
  simp only [Rat.cast_natCast, Rat.cast_sum] at h
  unfold tcoef
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_piAntidiag] at hk
  have hcond : (∑ X, k X • charge X = w)
      ↔ ∀ p, (k (p, true) : ℤ) - (k (p, false) : ℤ) = w p := by
    rw [funext_iff]
    exact forall_congr' fun p => by rw [charge_sum_apply]
  by_cases hc : ∑ X, k X • charge X = w
  · have hc' := hcond.mp hc
    simp only [hc, hc', ↓reduceIte, implies_true]
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin r × Bool)) k
    rw [hk.1] at hspec
    have hspec' : (∏ X, ((k X).factorial : ℝ)) * (Nat.multinomial Finset.univ k : ℝ)
        = ((2 * L).factorial : ℝ) := by
      exact_mod_cast hspec
    have hpos : (0 : ℝ) < ∏ X, ((k X).factorial : ℝ) :=
      Finset.prod_pos fun X _ => by positivity
    have hm : (0 : ℝ) < (Nat.multinomial Finset.univ k : ℝ) := by
      exact_mod_cast Nat.multinomial_pos _ _
    rw [Rat.cast_natCast, ← hspec', Finset.prod_inv_distrib]
    field_simp
  · have hc' : ¬ ∀ p, (k (p, true) : ℤ) - (k (p, false) : ℤ) = w p := fun h' => hc (hcond.mpr h')
    simp only [hc, hc', ↓reduceIte]
    simp

end Residual

end Fixed

end UpperMatching
