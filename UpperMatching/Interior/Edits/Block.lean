import UpperMatching.Interior.Edits.Expansion
import UpperMatching.Interior.NoDefect

/-!
# Lemma 4.9, step 2: the block estimates

`proof.md`, lines 483–491.

## The polynomials of the complete bipartite pieces

`Edits.kx a b x` is the value at `x` of the matching polynomial `kPoly a b` of `K_{a,b}`.

* `kx_sq_le`: `K_{a,b}(x)² ≤ K_{a,a}(x) K_{b,b}(x)` (Cauchy–Schwarz);
* `kx_diag`: `x^u (d)_u K_{d-u,d-u}(x) ≤ K_{d,d}(x)`; this is the source's
  `x^u E[(J)_u²] = E[(d - J)_u] ≤ (d)_u`, compared coefficient by coefficient;
* `kx_block_bound`: `(d x)^{u+v} K_{d-u,d-v}(x)² ≤ 2^{u+v} K_{d,d}(x)²` for `u, v ≤ d/2`.

## A labelled copy of the benchmark

For a graph `H` on `V` with an isomorphism `φ : H ≃g blockGraph d r`:

* `blk φ v`, `isL φ v`: the block and the side of the vertex `v`; `adj_iff`;
* `cell φ i s`: the side `s` of the block `i`, a set of `d` vertices;
* `resid`: the matching polynomial of `H - U` is the product over the blocks of
  `kPoly (d - u_i) (d - v_i)`, with `u_i`, `v_i` the numbers of vertices of `U` on the two sides
  of the block `i`;
* `resid_bound`: `(d x)^s F_{H-U}(x) ≤ 2^s F_H(x)` for `|U| = 2s ≤ d/2`;
* `resid_cross`, `resid_same`, `resid_diff`: the three cases of a pair `U = {u, v}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Edits

/-! ### The polynomials of the complete bipartite pieces -/

/-- The matching polynomial of `K_{a,b}` over `ℝ`. -/
noncomputable def kR (a b : ℕ) : ℝ[X] := (kPoly a b).map (algebraMap ℚ ℝ)

/-- The value at `x` of the matching polynomial of `K_{a,b}`. -/
noncomputable def kx (a b : ℕ) (x : ℝ) : ℝ := (kR a b).eval x

lemma kPoly_comm (a b : ℕ) : kPoly a b = kPoly b a := by
  ext j
  rw [kPoly_coeff, kPoly_coeff]
  ring

lemma kR_self (d : ℕ) : kR d d = blockR d := by
  rw [kR, blockR, kPoly_self]

lemma kR_comm (a b : ℕ) : kR a b = kR b a := by
  rw [kR, kR, kPoly_comm]

lemma natDegree_kPoly_le (a b : ℕ) : (kPoly a b).natDegree ≤ a := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [kPoly_coeff, Nat.choose_eq_zero_of_lt hN]
  simp

lemma kx_eq_sum (a b : ℕ) (x : ℝ) {n : ℕ} (h : a ≤ n) :
    kx a b x = ∑ j ∈ range (n + 1),
      (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * x ^ j := by
  have hdeg : ((kPoly a b).map (algebraMap ℚ ℝ)).natDegree < n + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le
      (by have := natDegree_kPoly_le a b; omega)
  rw [kx, kR, Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_map, kPoly_coeff]
  simp

lemma kx_nonneg (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kx a b x := by
  rw [kx_eq_sum a b x le_rfl]
  exact Finset.sum_nonneg fun j _ => by positivity

lemma kx_self (d : ℕ) (x : ℝ) : kx d d x = (blockR d).eval x := by
  rw [kx, kR_self]

/-- Cauchy–Schwarz: `K_{a,b}(x)² ≤ K_{a,a}(x) K_{b,b}(x)`. -/
lemma kx_sq_le (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) : kx a b x ^ 2 ≤ kx a a x * kx b b x := by
  rw [kx_eq_sum a b x (le_max_left a b), kx_eq_sum a a x (le_max_left a b),
    kx_eq_sum b b x (le_max_right a b)]
  have hw : ∀ j : ℕ, 0 ≤ (j.factorial : ℝ) * x ^ j := fun j => by positivity
  have h := Finset.sum_mul_sq_le_sq_mul_sq (range (max a b + 1))
    (fun j => (a.choose j : ℝ) * Real.sqrt ((j.factorial : ℝ) * x ^ j))
    (fun j => (b.choose j : ℝ) * Real.sqrt ((j.factorial : ℝ) * x ^ j))
  have e1 : ∀ j ∈ range (max a b + 1),
      (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * x ^ j
        = (a.choose j : ℝ) * Real.sqrt ((j.factorial : ℝ) * x ^ j)
          * ((b.choose j : ℝ) * Real.sqrt ((j.factorial : ℝ) * x ^ j)) := by
    intro j _
    linear_combination (-(a.choose j : ℝ) * (b.choose j : ℝ)) * Real.mul_self_sqrt (hw j)
  have e2 : ∀ c : ℕ, ∀ j ∈ range (max a b + 1),
      (c.choose j : ℝ) * (c.choose j : ℝ) * (j.factorial : ℝ) * x ^ j
        = ((c.choose j : ℝ) * Real.sqrt ((j.factorial : ℝ) * x ^ j)) ^ 2 := by
    intro c j _
    linear_combination (-(c.choose j : ℝ) * (c.choose j : ℝ)) * Real.mul_self_sqrt (hw j)
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl (e2 a), Finset.sum_congr rfl (e2 b)]
  exact h

lemma choose_le_choose_add (n j u : ℕ) : n.choose j ≤ (n + u).choose (j + u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

/-- The comparison of coefficients behind `kx_diag`. -/
lemma term_le {d u : ℕ} (hu : u ≤ d) (j : ℕ) :
    (d - u).choose j ^ 2 * j.factorial * d.descFactorial u
      ≤ d.choose (j + u) ^ 2 * (j + u).factorial := by
  have h1 : d.choose (j + u) * (j + u).factorial
      = d.descFactorial u * ((d - u).choose j * j.factorial) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
      mul_comm ((d - u).choose j), ← Nat.descFactorial_eq_factorial_mul_choose,
      mul_comm (d.descFactorial u)]
    have h := Nat.descFactorial_mul_descFactorial (n := d) (k := u) (m := j + u) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h.symm
  have h2 : (d - u).choose j ≤ d.choose (j + u) := by
    have h := choose_le_choose_add (d - u) j u
    rwa [Nat.sub_add_cancel hu] at h
  calc (d - u).choose j ^ 2 * j.factorial * d.descFactorial u
      = (d - u).choose j * (d.descFactorial u * ((d - u).choose j * j.factorial)) := by ring
    _ ≤ d.choose (j + u) * (d.descFactorial u * ((d - u).choose j * j.factorial)) :=
        Nat.mul_le_mul_right _ h2
    _ = d.choose (j + u) ^ 2 * (j + u).factorial := by rw [← h1]; ring

/-- `x^u (d)_u K_{d-u,d-u}(x) ≤ K_{d,d}(x)`. -/
lemma kx_diag {d u : ℕ} (hu : u ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    x ^ u * kx (d - u) (d - u) x * (d.descFactorial u : ℝ) ≤ kx d d x := by
  have hsplit : d + 1 = u + (d - u + 1) := by omega
  have hR : kx d d x = ∑ j ∈ range u,
        (d.choose j : ℝ) * (d.choose j : ℝ) * (j.factorial : ℝ) * x ^ j
      + ∑ j ∈ range (d - u + 1), (d.choose (u + j) : ℝ) * (d.choose (u + j) : ℝ)
          * ((u + j).factorial : ℝ) * x ^ (u + j) := by
    rw [kx_eq_sum d d x le_rfl, hsplit, Finset.sum_range_add]
  rw [hR, kx_eq_sum (d - u) (d - u) x le_rfl, Finset.mul_sum, Finset.sum_mul]
  have h0 : 0 ≤ ∑ j ∈ range u,
      (d.choose j : ℝ) * (d.choose j : ℝ) * (j.factorial : ℝ) * x ^ j :=
    Finset.sum_nonneg fun j _ => by positivity
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_add_of_nonneg_left h0)
  have h := term_le hu j
  have h' : (((d - u).choose j : ℝ)) ^ 2 * (j.factorial : ℝ) * (d.descFactorial u : ℝ)
      ≤ (d.choose (j + u) : ℝ) ^ 2 * ((j + u).factorial : ℝ) := by exact_mod_cast h
  have hxp : 0 ≤ x ^ (u + j) := pow_nonneg hx _
  have h'' := mul_le_mul_of_nonneg_right h' hxp
  rw [Nat.add_comm j u] at h''
  calc x ^ u * (((d - u).choose j : ℝ) * ((d - u).choose j : ℝ) * (j.factorial : ℝ) * x ^ j)
        * (d.descFactorial u : ℝ)
      = (((d - u).choose j : ℝ)) ^ 2 * (j.factorial : ℝ) * (d.descFactorial u : ℝ)
          * x ^ (u + j) := by rw [pow_add]; ring
    _ ≤ (d.choose (u + j) : ℝ) ^ 2 * ((u + j).factorial : ℝ) * x ^ (u + j) := h''
    _ = (d.choose (u + j) : ℝ) * (d.choose (u + j) : ℝ) * ((u + j).factorial : ℝ)
          * x ^ (u + j) := by ring

/-- `d^u ≤ 2^u (d)_u` for `u ≤ d/2`. -/
lemma pow_le_descFactorial {d u : ℕ} (hu : 2 * u ≤ d) : d ^ u ≤ 2 ^ u * d.descFactorial u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have ih' := ih (by omega)
    rw [Nat.descFactorial_succ, pow_succ, pow_succ]
    calc d ^ u * d ≤ (2 ^ u * d.descFactorial u) * (2 * (d - u)) :=
          Nat.mul_le_mul ih' (by omega)
      _ = 2 ^ u * 2 * ((d - u) * d.descFactorial u) := by ring

/-- The estimate for one block (`proof.md`, line 489):
`(d x)^{u+v} K_{d-u,d-v}(x)² ≤ 2^{u+v} K_{d,d}(x)²` when `u, v ≤ d/2`. -/
lemma kx_block_bound {d u v : ℕ} (hu : 2 * u ≤ d) (hv : 2 * v ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ((d : ℝ) * x) ^ (u + v) * kx (d - u) (d - v) x ^ 2 ≤ 2 ^ (u + v) * kx d d x ^ 2 := by
  have hside : ∀ w : ℕ, 2 * w ≤ d →
      ((d : ℝ) * x) ^ w * kx (d - w) (d - w) x ≤ 2 ^ w * kx d d x := by
    intro w hw
    have h1 := kx_diag (d := d) (u := w) (by omega) hx
    have h2 : ((d : ℝ)) ^ w ≤ 2 ^ w * (d.descFactorial w : ℝ) := by
      exact_mod_cast pow_le_descFactorial hw
    have h3 : 0 ≤ x ^ w * kx (d - w) (d - w) x := mul_nonneg (pow_nonneg hx _) (kx_nonneg _ _ hx)
    calc ((d : ℝ) * x) ^ w * kx (d - w) (d - w) x
        = (d : ℝ) ^ w * (x ^ w * kx (d - w) (d - w) x) := by rw [mul_pow]; ring
      _ ≤ (2 ^ w * (d.descFactorial w : ℝ)) * (x ^ w * kx (d - w) (d - w) x) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = 2 ^ w * (x ^ w * kx (d - w) (d - w) x * (d.descFactorial w : ℝ)) := by ring
      _ ≤ 2 ^ w * kx d d x := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcs := kx_sq_le (d - u) (d - v) hx
  have hdx : 0 ≤ ((d : ℝ) * x) ^ (u + v) := pow_nonneg (mul_nonneg (Nat.cast_nonneg d) hx) _
  have hU := hside u hu
  have hV := hside v hv
  have hU0 : 0 ≤ ((d : ℝ) * x) ^ u * kx (d - u) (d - u) x :=
    mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg d) hx) _) (kx_nonneg _ _ hx)
  have hV0 : 0 ≤ ((d : ℝ) * x) ^ v * kx (d - v) (d - v) x :=
    mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg d) hx) _) (kx_nonneg _ _ hx)
  have hK0 : 0 ≤ (2 : ℝ) ^ u * kx d d x := mul_nonneg (by positivity) (kx_nonneg _ _ hx)
  calc ((d : ℝ) * x) ^ (u + v) * kx (d - u) (d - v) x ^ 2
      ≤ ((d : ℝ) * x) ^ (u + v) * (kx (d - u) (d - u) x * kx (d - v) (d - v) x) :=
        mul_le_mul_of_nonneg_left hcs hdx
    _ = (((d : ℝ) * x) ^ u * kx (d - u) (d - u) x)
          * (((d : ℝ) * x) ^ v * kx (d - v) (d - v) x) := by rw [pow_add]; ring
    _ ≤ (2 ^ u * kx d d x) * (2 ^ v * kx d d x) := mul_le_mul hU hV hV0 hK0
    _ = 2 ^ (u + v) * kx d d x ^ 2 := by rw [pow_add]; ring

/-! ### Products over the blocks -/

lemma prod_one_special {M : Type*} [CommMonoid M] {r : ℕ} (f : Fin r → M) (i₀ : Fin r) (c : M)
    (h : ∀ i, i ≠ i₀ → f i = c) : ∏ i, f i = f i₀ * c ^ (r - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
    Finset.prod_congr rfl (fun i hi => h i (Finset.ne_of_mem_erase hi)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma prod_two_special {M : Type*} [CommMonoid M] {r : ℕ} (f : Fin r → M) {i₁ i₂ : Fin r}
    (h12 : i₁ ≠ i₂) (c : M) (h : ∀ i, i ≠ i₁ → i ≠ i₂ → f i = c) :
    ∏ i, f i = f i₁ * f i₂ * c ^ (r - 2) := by
  have h2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) f h2,
    Finset.prod_congr rfl (fun i hi => h i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
      (Finset.ne_of_mem_erase hi)), Finset.prod_const,
    Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, mul_assoc]
  rfl

/-- The matching polynomial is multiplicative over pairwise disjoint parts with no edges
between them. -/
lemma matchPoly_biUnion {V ι : Type*} (G : SimpleGraph V) (I : Finset ι) (P : ι → Finset V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j))
    (hno : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, ¬G.Adj a b) :
    matchPoly G (I.biUnion P) = ∏ i ∈ I, matchPoly G (P i) := by
  induction I using Finset.induction_on with
  | empty => simp [matchPoly_empty]
  | insert i I hi ih =>
    have hiI : i ∈ insert i I := Finset.mem_insert_self i I
    rw [Finset.biUnion_insert, matchPoly_union, Finset.prod_insert hi, ih]
    · exact fun j hj k hk hjk =>
        hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    · exact fun j hj k hk hjk =>
        hno j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    · rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj i hiI j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    · intro a ha b hb
      rw [Finset.mem_biUnion] at hb
      obtain ⟨j, hj, hbj⟩ := hb
      exact hno i hiI j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) a ha b hbj

/-! ### A labelled copy of the benchmark -/

section Label

variable {V : Type*} [Fintype V] {d r : ℕ} {H : SimpleGraph V} (φ : H ≃g blockGraph d r)

/-- The block of a vertex in the labelled copy. -/
def blk (v : V) : Fin r := (φ v).1

/-- The side of a vertex in the labelled copy (`true` for the left side). -/
def isL (v : V) : Bool := (φ v).2.isLeft

/-- The edges of the labelled copy join the two sides of one block. -/
lemma adj_iff {u v : V} : H.Adj u v ↔ blk φ u = blk φ v ∧ isL φ u ≠ isL φ v := by
  rw [← φ.map_adj_iff, blockGraph_adj]
  unfold blk isL
  generalize φ u = p
  generalize φ v = q
  rcases p with ⟨i, a | a⟩ <;> rcases q with ⟨j, b | b⟩ <;> simp

/-- The side `s` of the block `i`. -/
noncomputable def cell (i : Fin r) (s : Bool) : Finset V :=
  Finset.univ.filter fun v => blk φ v = i ∧ isL φ v = s

lemma mem_cell {i : Fin r} {s : Bool} {v : V} :
    v ∈ cell φ i s ↔ blk φ v = i ∧ isL φ v = s := by
  simp [cell]

lemma card_cell (i : Fin r) (s : Bool) : (cell φ i s).card = d := by
  have h1 : (cell φ i s).card
      = ((Finset.univ : Finset (Fin r × (Fin d ⊕ Fin d))).filter
          fun p => p.1 = i ∧ p.2.isLeft = s).card := by
    refine Finset.card_bij (fun v _ => φ v) ?_ ?_ ?_
    · intro v hv
      rw [mem_cell] at hv
      simpa [blk, isL] using hv
    · intro v _ w _ h
      exact φ.injective h
    · intro p hp
      refine ⟨φ.symm p, ?_, by simp⟩
      rw [Finset.mem_filter] at hp
      rw [mem_cell]
      simpa [blk, isL] using hp.2
  rw [h1]
  cases s with
  | true =>
    have h2 : ((Finset.univ : Finset (Fin r × (Fin d ⊕ Fin d))).filter
        fun p => p.1 = i ∧ p.2.isLeft = true) = sideL i := by
      ext p
      rw [Finset.mem_filter, mem_sideL]
      simp
    rw [h2, card_sideL]
  | false =>
    have h2 : ((Finset.univ : Finset (Fin r × (Fin d ⊕ Fin d))).filter
        fun p => p.1 = i ∧ p.2.isLeft = false) = sideR i := by
      ext p
      rw [Finset.mem_filter, mem_sideR]
      rcases p with ⟨j, a | a⟩ <;> simp
    rw [h2, card_sideR]

lemma inter_cell (U : Finset V) (i : Fin r) (s : Bool) :
    U ∩ cell φ i s = U.filter fun v => blk φ v = i ∧ isL φ v = s := by
  ext v
  simp [mem_cell]

/-- The vertices of `U`, counted by block and side. -/
lemma sum_card_inter (U : Finset V) :
    ∑ i : Fin r, ((U ∩ cell φ i true).card + (U ∩ cell φ i false).card) = U.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := blk φ) (t := Finset.univ)
    (fun v _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inter_cell, inter_cell, ← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    cases isL φ v <;> simp
  · rw [Finset.disjoint_left]
    intro v h1 h2
    rw [Finset.mem_filter] at h1 h2
    have := h1.2.2.symm.trans h2.2.2
    exact absurd this (by simp)

/-- **The residual polynomial**: the matching polynomial of the labelled copy with the vertices
of `U` removed is the product over the blocks of the polynomials of the remaining complete
bipartite pieces. -/
lemma resid (U : Finset V) :
    matchPoly H (Finset.univ \ U)
      = ∏ i : Fin r, kPoly (d - (U ∩ cell φ i true).card) (d - (U ∩ cell φ i false).card) := by
  have hU : Finset.univ \ U
      = (Finset.univ : Finset (Fin r)).biUnion
          fun i => (cell φ i true \ U) ∪ (cell φ i false \ U) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_union, mem_cell]
    constructor
    · intro hv
      refine ⟨blk φ v, ?_⟩
      cases h : isL φ v
      · exact Or.inr ⟨⟨rfl, rfl⟩, hv⟩
      · exact Or.inl ⟨⟨rfl, rfl⟩, hv⟩
    · rintro ⟨i, h | h⟩ <;> exact h.2
  have hblk : ∀ i : Fin r, ∀ v ∈ (cell φ i true \ U) ∪ (cell φ i false \ U), blk φ v = i := by
    intro i v hv
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, mem_cell, mem_cell] at hv
    rcases hv with h | h <;> exact h.1.1
  rw [hU, matchPoly_biUnion]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [NoDefectAux.matchPoly_completeBipartite H (cell φ i true \ U) (cell φ i false \ U),
      Finset.card_sdiff, Finset.card_sdiff, card_cell, card_cell]
    · intro a ha b hb
      rw [Finset.mem_sdiff, mem_cell] at ha hb
      rw [adj_iff φ, ha.1.1, hb.1.1, ha.1.2, hb.1.2]
      exact ⟨rfl, by simp⟩
    · intro a ha b hb hadj
      rw [Finset.mem_sdiff, mem_cell] at ha hb
      rw [adj_iff φ, ha.1.2, hb.1.2] at hadj
      exact hadj.2 rfl
    · intro a ha b hb hadj
      rw [Finset.mem_sdiff, mem_cell] at ha hb
      rw [adj_iff φ, ha.1.2, hb.1.2] at hadj
      exact hadj.2 rfl
  · intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hij ((hblk i v hv).symm.trans (hblk j v hv'))
  · intro i _ j _ hij a ha b hb hadj
    rw [adj_iff φ, hblk i a ha, hblk j b hb] at hadj
    exact hij hadj.1

include φ in
/-- The matching polynomial of the labelled copy. -/
lemma matchPoly_label : matchPoly H Finset.univ = blockPoly d ^ r := by
  have h := resid φ (∅ : Finset V)
  simp only [Finset.sdiff_empty, Finset.empty_inter, Finset.card_empty, Nat.sub_zero,
    kPoly_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

include φ in
/-- **The residual estimate** (`proof.md`, lines 489–491): for a set `U` of `2s ≤ d/2`
vertices, `(d x)^s F_{H-U}(x) ≤ 2^s F_H(x)`. -/
lemma resid_bound (U : Finset V) {s : ℕ} (hU : U.card = 2 * s) (hd : 2 * U.card ≤ d) {x : ℝ}
    (hx : 0 ≤ x) :
    ((d : ℝ) * x) ^ s * ((matchPoly H (Finset.univ \ U)).map (algebraMap ℚ ℝ)).eval x
      ≤ 2 ^ s * (blockR d).eval x ^ r := by
  set cL : Fin r → ℕ := fun i => (U ∩ cell φ i true).card with hcL
  set cR : Fin r → ℕ := fun i => (U ∩ cell φ i false).card with hcR
  have hval : ((matchPoly H (Finset.univ \ U)).map (algebraMap ℚ ℝ)).eval x
      = ∏ i : Fin r, kx (d - cL i) (d - cR i) x := by
    rw [resid φ U, Polynomial.map_prod, Polynomial.eval_prod]
    rfl
  have hsum : ∑ i : Fin r, (cL i + cR i) = 2 * s := by
    rw [← hU]
    exact sum_card_inter φ U
  have hle : ∀ i : Fin r, 2 * cL i ≤ d ∧ 2 * cR i ≤ d := by
    intro i
    have h1 : cL i ≤ U.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : cR i ≤ U.card := Finset.card_le_card Finset.inter_subset_left
    constructor <;> omega
  have hdx : 0 ≤ (d : ℝ) * x := mul_nonneg (Nat.cast_nonneg d) hx
  have hK : 0 ≤ ∏ i : Fin r, kx (d - cL i) (d - cR i) x :=
    Finset.prod_nonneg fun i _ => kx_nonneg _ _ hx
  have hb : 0 ≤ (blockR d).eval x := (Inst.blockR_eval_pos d hx).le
  rw [hval]
  refine (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hdx _) hK)
    (mul_nonneg (by positivity) (pow_nonneg hb _)) two_ne_zero).mp ?_
  calc (((d : ℝ) * x) ^ s * ∏ i : Fin r, kx (d - cL i) (d - cR i) x) ^ 2
      = ∏ i : Fin r, (((d : ℝ) * x) ^ (cL i + cR i) * kx (d - cL i) (d - cR i) x ^ 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, Finset.prod_pow]
        ring
    _ ≤ ∏ i : Fin r, ((2 : ℝ) ^ (cL i + cR i) * kx d d x ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg hdx _) (sq_nonneg _))
          (fun i _ => kx_block_bound (hle i).1 (hle i).2 hx)
    _ = (2 ^ s * (blockR d).eval x ^ r) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, kx_self]
        ring

/-! ### The three kinds of pairs -/

lemma card_pair_inter_cell {u v : V} (huv : u ≠ v) (i : Fin r) (s : Bool) :
    (({u, v} : Finset V) ∩ cell φ i s).card
      = (if blk φ u = i ∧ isL φ u = s then 1 else 0)
        + (if blk φ v = i ∧ isL φ v = s then 1 else 0) := by
  rw [inter_cell, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [huv]

include φ in
/-- A pair across the two sides of one block (an edge of the labelled copy). -/
lemma resid_cross {u v : V} (h : H.Adj u v) :
    matchPoly H (Finset.univ \ {u, v}) = kPoly (d - 1) (d - 1) * blockPoly d ^ (r - 1) := by
  have huv : u ≠ v := h.ne
  rw [adj_iff φ] at h
  rw [resid φ, prod_one_special _ (blk φ u) (blockPoly d)]
  · congr 1
    rw [card_pair_inter_cell φ huv, card_pair_inter_cell φ huv, ← h.1]
    have h2 := h.2
    cases hu : isL φ u <;> cases hv : isL φ v <;> simp [hu, hv] at h2 ⊢
  · intro i hi
    rw [card_pair_inter_cell φ huv, card_pair_inter_cell φ huv]
    have hi' : ¬ blk φ u = i := fun h' => hi h'.symm
    have hi'' : ¬ blk φ v = i := fun h' => hi (h.1.trans h').symm
    simp [hi', hi'', kPoly_self]

/-- A pair inside one side of a block. -/
lemma resid_same {u v : V} (huv : u ≠ v) (hb : blk φ u = blk φ v) (hs : isL φ u = isL φ v) :
    matchPoly H (Finset.univ \ {u, v}) = kPoly (d - 2) d * blockPoly d ^ (r - 1) := by
  rw [resid φ, prod_one_special _ (blk φ u) (blockPoly d)]
  · congr 1
    rw [card_pair_inter_cell φ huv, card_pair_inter_cell φ huv, ← hb, ← hs]
    cases hu : isL φ u
    · simp
      exact kPoly_comm _ _
    · simp
  · intro i hi
    rw [card_pair_inter_cell φ huv, card_pair_inter_cell φ huv]
    have hi' : ¬ blk φ u = i := fun h' => hi h'.symm
    have hi'' : ¬ blk φ v = i := fun h' => hi (hb.trans h').symm
    simp [hi', hi'', kPoly_self]

/-- A pair with its two vertices in different blocks. -/
lemma resid_diff {u v : V} (hb : blk φ u ≠ blk φ v) :
    matchPoly H (Finset.univ \ {u, v}) = kPoly (d - 1) d ^ 2 * blockPoly d ^ (r - 2) := by
  have huv : u ≠ v := fun h => hb (h ▸ rfl)
  have hb' : ¬ blk φ v = blk φ u := fun h => hb h.symm
  rw [resid φ, prod_two_special _ hb (blockPoly d)]
  · congr 1
    rw [card_pair_inter_cell φ huv, card_pair_inter_cell φ huv, card_pair_inter_cell φ huv,
      card_pair_inter_cell φ huv, sq]
    congr 1
    · cases hu : isL φ u
      · simp [hb']
        exact kPoly_comm _ _
      · simp [hb']
    · cases hv : isL φ v
      · simp [hb]
        exact kPoly_comm _ _
      · simp [hb]
  · intro i hi1 hi2
    rw [card_pair_inter_cell φ huv, card_pair_inter_cell φ huv]
    have hi' : ¬ blk φ u = i := fun h' => hi1 h'.symm
    have hi'' : ¬ blk φ v = i := fun h' => hi2 h'.symm
    simp [hi', hi'', kPoly_self]

end Label

end Edits

end UpperMatching
