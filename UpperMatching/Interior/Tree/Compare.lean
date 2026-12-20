import UpperMatching.Interior.Tree.Count

/-!
# Lemma 4.4, step 3: comparison with the model recursion

In `r · K_{d,d}` a vertex at depth `h` of a path-injective tree map has `alpha d h = d - ⌈h/2⌉`
available children, so the tree counts there are given by the model recursion `sm d n h`
(`proof.md`, line 343).  For a general graph, `D n v anc = tl n v anc - sm n |anc|` is the
difference from the model, `sd v anc` is the difference between the actual and the model number
of available children at a state, and `dl` is its absolute value.

The recursion `D_succ` expresses `D (n+1)` through the differences at the children, lower order
differences, and `sd`.  With the potential
`psi n v anc = ∑_{k<n} d^{n-1-k} ∑_{paths of k edges from the state} dl`
it gives (`natAbs_D_le`, `natAbs_D_sub_le`)
`|D n| ≤ 16^n psi n` and `|D (n+1) - sgnSum n| ≤ 16^{n+1} d psi n`,
where `sgnSum n` is the sum of `sd` over the paths with `n` edges from the state.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Tree

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)

/-- The model number of available children at depth `h`: `d - ⌈h/2⌉`. -/
def alpha (h : ℕ) : ℕ := d - (h + 1) / 2

/-- The model tree count at depth `h`. -/
def sm : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, h => alpha d h * ∑ m : Fin (n + 1), sm m (h + 1) * sm (n - m) h

/-- Actual minus model number of available children. -/
noncomputable def sd (v : V) (anc : List V) : ℤ :=
  ((av G v anc).card : ℤ) - (alpha d anc.length : ℤ)

/-- The absolute discrepancy of the number of available children. -/
noncomputable def dl (v : V) (anc : List V) : ℕ := (sd G d v anc).natAbs

/-- Actual minus model tree count. -/
noncomputable def D (n : ℕ) (v : V) (anc : List V) : ℤ :=
  (tl G n v anc : ℤ) - (sm d n anc.length : ℤ)

/-- The potential: `psi n = ∑_{k<n} d^{n-1-k} ∑_{paths of k edges} dl`. -/
noncomputable def psi : ℕ → V → List V → ℕ
  | 0, _, _ => 0
  | n + 1, v, anc => d ^ n * dl G d v anc + ∑ w ∈ av G v anc, psi n w (v :: anc)

/-- The sum of `sd` over the paths with `k` edges starting from a state. -/
noncomputable def sgnSum : ℕ → V → List V → ℤ
  | 0, v, anc => sd G d v anc
  | k + 1, v, anc => ∑ w ∈ av G v anc, sgnSum k w (v :: anc)

/-- The lower order part of the recursion for `D`. -/
noncomputable def Lrem (n : ℕ) (v : V) (anc : List V) : ℤ :=
  ∑ w ∈ av G v anc, ∑ m ∈ Finset.range n, D G d m w (v :: anc) * (tl G (n - m) v anc : ℤ)
  + ((av G v anc).card : ℤ)
      * ∑ m ∈ Finset.range (n + 1), (sm d m (anc.length + 1) : ℤ) * D G d (n - m) v anc
  + sd G d v anc
      * ∑ m ∈ Finset.range (n + 1), (sm d m (anc.length + 1) : ℤ) * (sm d (n - m) anc.length : ℤ)

variable {G d}

lemma alpha_le (h : ℕ) : alpha d h ≤ d := Nat.sub_le _ _

@[simp] lemma sm_zero (h : ℕ) : sm d 0 h = 1 := by rw [sm]

lemma sm_succ (n h : ℕ) :
    sm d (n + 1) h = alpha d h * ∑ m ∈ Finset.range (n + 1), sm d m (h + 1) * sm d (n - m) h := by
  rw [sm]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun m => sm d m (h + 1) * sm d (n - m) h) (n + 1)

lemma sm_le (n : ℕ) : ∀ h : ℕ, sm d n h ≤ catalan n * d ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases n with _ | n
    · simp
    · rw [sm_succ]
      calc alpha d h * ∑ m ∈ Finset.range (n + 1), sm d m (h + 1) * sm d (n - m) h
          ≤ d * (catalan (n + 1) * d ^ n) :=
            Nat.mul_le_mul (alpha_le h) (conv_le (fun m hm => ih m (Nat.lt_succ_of_le hm) (h + 1))
              (fun m hm => ih m (Nat.lt_succ_of_le hm) h))
        _ = catalan (n + 1) * d ^ (n + 1) := by ring

lemma sm_le_four_pow (n h : ℕ) : sm d n h ≤ 4 ^ n * d ^ n :=
  (sm_le n h).trans (Nat.mul_le_mul_right _ (catalan_le_four_pow n))

@[simp] lemma D_zero (v : V) (anc : List V) : D G d 0 v anc = 0 := by simp [D]

/-- The recursion for the difference from the model. -/
lemma D_succ (n : ℕ) (v : V) (anc : List V) :
    D G d (n + 1) v anc = ∑ w ∈ av G v anc, D G d n w (v :: anc) + Lrem G d n v anc := by
  have key : ∀ w : V, ∑ m ∈ Finset.range (n + 1),
        ((tl G m w (v :: anc) : ℤ) * (tl G (n - m) v anc : ℤ))
      = D G d n w (v :: anc)
        + ∑ m ∈ Finset.range n, D G d m w (v :: anc) * (tl G (n - m) v anc : ℤ)
        + ∑ m ∈ Finset.range (n + 1), (sm d m (anc.length + 1) : ℤ) * D G d (n - m) v anc
        + ∑ m ∈ Finset.range (n + 1),
            (sm d m (anc.length + 1) : ℤ) * (sm d (n - m) anc.length : ℤ) := by
    intro w
    have h1 : D G d n w (v :: anc)
        + ∑ m ∈ Finset.range n, D G d m w (v :: anc) * (tl G (n - m) v anc : ℤ)
        = ∑ m ∈ Finset.range (n + 1), D G d m w (v :: anc) * (tl G (n - m) v anc : ℤ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, tl_zero]
      push_cast
      ring
    rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [D, List.length_cons]
    ring
  simp only [D, Lrem]
  rw [tl_succ, sm_succ]
  push_cast
  rw [Finset.sum_congr rfl fun w _ => key w]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sd, D, List.length_cons]
  ring

lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs :=
  Finset.le_sum_of_subadditive Int.natAbs Int.natAbs_zero.le Int.natAbs_add_le s f

/-! ### The potential -/

lemma psi_succ (n : ℕ) (v : V) (anc : List V) :
    psi G d (n + 1) v anc = d ^ n * dl G d v anc + ∑ w ∈ av G v anc, psi G d n w (v :: anc) := rfl

lemma psi_mono (n : ℕ) : ∀ (v : V) (anc : List V), d * psi G d n v anc ≤ psi G d (n + 1) v anc := by
  induction n with
  | zero => intro v anc; simp [psi]
  | succ n ih =>
    intro v anc
    rw [psi_succ (n + 1), psi_succ n, mul_add, Finset.mul_sum]
    refine Nat.add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun w _ => ih w (v :: anc))

lemma psi_mono_pow (m n : ℕ) (v : V) (anc : List V) :
    d ^ m * psi G d n v anc ≤ psi G d (n + m) v anc := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc d ^ (m + 1) * psi G d n v anc = d * (d ^ m * psi G d n v anc) := by ring
      _ ≤ d * psi G d (n + m) v anc := Nat.mul_le_mul_left _ ih
      _ ≤ psi G d (n + m + 1) v anc := psi_mono _ v anc

lemma dl_le_psi (n : ℕ) (v : V) (anc : List V) : d ^ n * dl G d v anc ≤ psi G d (n + 1) v anc :=
  Nat.le_add_right _ _

lemma sum_psi_le (n : ℕ) (v : V) (anc : List V) :
    ∑ w ∈ av G v anc, psi G d n w (v :: anc) ≤ psi G d (n + 1) v anc :=
  Nat.le_add_left _ _

/-! ### Geometric sums -/

lemma geo1 (n : ℕ) : 12 * ∑ m ∈ Finset.range (n + 1), 16 ^ m * 4 ^ (n - m) + 4 ^ (n + 1)
    = 16 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    have h : ∑ m ∈ Finset.range (n + 1), 16 ^ m * 4 ^ (n + 1 - m)
        = 4 * ∑ m ∈ Finset.range (n + 1), 16 ^ m * 4 ^ (n - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), pow_succ]
      ring
    rw [h]
    have e1 : (16 : ℕ) ^ (n + 1 + 1) = 16 * 16 ^ (n + 1) := by ring
    have e2 : (4 : ℕ) ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by ring
    omega

lemma geo2 (n : ℕ) : 12 * ∑ m ∈ Finset.range (n + 1), 4 ^ m * 16 ^ (n - m) + 4 ^ (n + 1)
    = 16 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    have h : ∑ m ∈ Finset.range (n + 1), 4 ^ m * 16 ^ (n + 1 - m)
        = 16 * ∑ m ∈ Finset.range (n + 1), 4 ^ m * 16 ^ (n - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), pow_succ]
      ring
    rw [h]
    have e1 : (16 : ℕ) ^ (n + 1 + 1) = 16 * 16 ^ (n + 1) := by ring
    have e2 : (4 : ℕ) ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by ring
    omega

lemma geo1_le (n : ℕ) : ∑ m ∈ Finset.range (n + 1), 16 ^ m * 4 ^ (n - m) ≤ 2 * 16 ^ n := by
  have h := geo1 n
  rw [pow_succ 16 n] at h
  generalize (∑ m ∈ Finset.range (n + 1), _ : ℕ) = S at h ⊢
  generalize (16 : ℕ) ^ n = a at h ⊢
  generalize (4 : ℕ) ^ (n + 1) = b at h
  omega

lemma geo2_le (n : ℕ) : ∑ m ∈ Finset.range (n + 1), 4 ^ m * 16 ^ (n - m) ≤ 2 * 16 ^ n := by
  have h := geo2 n
  rw [pow_succ 16 n] at h
  generalize (∑ m ∈ Finset.range (n + 1), _ : ℕ) = S at h ⊢
  generalize (16 : ℕ) ^ n = a at h ⊢
  generalize (4 : ℕ) ^ (n + 1) = b at h
  omega

/-! ### The bounds -/

section Bounds

variable (hd : ∀ v, (nbr G v).card ≤ d)
include hd

lemma natAbs_Lrem_le (n : ℕ)
    (ih : ∀ m ≤ n, ∀ (v : V) (anc : List V), (D G d m v anc).natAbs ≤ 16 ^ m * psi G d m v anc)
    (v : V) (anc : List V) :
    (Lrem G d n v anc).natAbs
      ≤ 4 * 16 ^ n * (d * psi G d n v anc) + 4 ^ (n + 1) * (d ^ n * dl G d v anc) := by
  have hT1 : (∑ w ∈ av G v anc, ∑ m ∈ Finset.range n,
      D G d m w (v :: anc) * (tl G (n - m) v anc : ℤ)).natAbs
        ≤ 2 * 16 ^ n * (d * psi G d n v anc) := by
    rcases n with _ | n
    · simp
    · have hw : ∀ w ∈ av G v anc, (∑ m ∈ Finset.range (n + 1),
          D G d m w (v :: anc) * (tl G (n + 1 - m) v anc : ℤ)).natAbs
            ≤ 2 * 16 ^ (n + 1) * (d * psi G d n w (v :: anc)) := by
        intro w _
        calc (∑ m ∈ Finset.range (n + 1),
              D G d m w (v :: anc) * (tl G (n + 1 - m) v anc : ℤ)).natAbs
            ≤ ∑ m ∈ Finset.range (n + 1),
                (D G d m w (v :: anc) * (tl G (n + 1 - m) v anc : ℤ)).natAbs := natAbs_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range (n + 1),
                (16 ^ m * 4 ^ (n + 1 - m)) * (d * psi G d n w (v :: anc)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              have h1 := ih m (by omega) w (v :: anc)
              have h2 := tl_le_four_pow hd (n + 1 - m) v anc
              have h3 := psi_mono_pow (G := G) (d := d) (n - m) m w (v :: anc)
              rw [Nat.add_sub_cancel' hm'] at h3
              have e : d ^ (n + 1 - m) = d * d ^ (n - m) := by
                rw [Nat.succ_sub hm', pow_succ]; ring
              calc (D G d m w (v :: anc)).natAbs * tl G (n + 1 - m) v anc
                  ≤ (16 ^ m * psi G d m w (v :: anc)) * (4 ^ (n + 1 - m) * d ^ (n + 1 - m)) :=
                    Nat.mul_le_mul h1 h2
                _ = 16 ^ m * 4 ^ (n + 1 - m) * (d * (d ^ (n - m) * psi G d m w (v :: anc))) := by
                    rw [e]; ring
                _ ≤ 16 ^ m * 4 ^ (n + 1 - m) * (d * psi G d n w (v :: anc)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
          _ = (∑ m ∈ Finset.range (n + 1), 16 ^ m * 4 ^ (n + 1 - m))
                * (d * psi G d n w (v :: anc)) := by rw [Finset.sum_mul]
          _ ≤ 2 * 16 ^ (n + 1) * (d * psi G d n w (v :: anc)) := by
              refine Nat.mul_le_mul_right _ ?_
              calc ∑ m ∈ Finset.range (n + 1), 16 ^ m * 4 ^ (n + 1 - m)
                  ≤ ∑ m ∈ Finset.range (n + 1 + 1), 16 ^ m * 4 ^ (n + 1 - m) :=
                    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _))
                _ ≤ 2 * 16 ^ (n + 1) := geo1_le (n + 1)
      calc (∑ w ∈ av G v anc, ∑ m ∈ Finset.range (n + 1),
              D G d m w (v :: anc) * (tl G (n + 1 - m) v anc : ℤ)).natAbs
          ≤ ∑ w ∈ av G v anc, (∑ m ∈ Finset.range (n + 1),
              D G d m w (v :: anc) * (tl G (n + 1 - m) v anc : ℤ)).natAbs := natAbs_sum_le _ _
        _ ≤ ∑ w ∈ av G v anc, 2 * 16 ^ (n + 1) * (d * psi G d n w (v :: anc)) :=
            Finset.sum_le_sum hw
        _ = 2 * 16 ^ (n + 1) * (d * ∑ w ∈ av G v anc, psi G d n w (v :: anc)) := by
            simp only [Finset.mul_sum]
        _ ≤ 2 * 16 ^ (n + 1) * (d * psi G d (n + 1) v anc) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_psi_le n v anc))
  have hT2 : (((av G v anc).card : ℤ) * ∑ m ∈ Finset.range (n + 1),
      (sm d m (anc.length + 1) : ℤ) * D G d (n - m) v anc).natAbs
        ≤ 2 * 16 ^ n * (d * psi G d n v anc) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc (av G v anc).card * (∑ m ∈ Finset.range (n + 1),
            (sm d m (anc.length + 1) : ℤ) * D G d (n - m) v anc).natAbs
        ≤ d * ∑ m ∈ Finset.range (n + 1), (4 ^ m * 16 ^ (n - m)) * psi G d n v anc := by
          refine Nat.mul_le_mul (card_av_le hd v anc)
            ((natAbs_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_))
          have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have h1 := ih (n - m) (Nat.sub_le n m) v anc
          have h2 := sm_le_four_pow (d := d) m (anc.length + 1)
          have h3 := psi_mono_pow (G := G) (d := d) m (n - m) v anc
          rw [Nat.sub_add_cancel hm'] at h3
          calc sm d m (anc.length + 1) * (D G d (n - m) v anc).natAbs
              ≤ (4 ^ m * d ^ m) * (16 ^ (n - m) * psi G d (n - m) v anc) := Nat.mul_le_mul h2 h1
            _ = 4 ^ m * 16 ^ (n - m) * (d ^ m * psi G d (n - m) v anc) := by ring
            _ ≤ 4 ^ m * 16 ^ (n - m) * psi G d n v anc := Nat.mul_le_mul_left _ h3
      _ = (∑ m ∈ Finset.range (n + 1), 4 ^ m * 16 ^ (n - m)) * (d * psi G d n v anc) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 2 * 16 ^ n * (d * psi G d n v anc) := Nat.mul_le_mul_right _ (geo2_le n)
  have hT3 : (sd G d v anc * ∑ m ∈ Finset.range (n + 1),
      (sm d m (anc.length + 1) : ℤ) * (sm d (n - m) anc.length : ℤ)).natAbs
        ≤ 4 ^ (n + 1) * (d ^ n * dl G d v anc) := by
    have hS : (∑ m ∈ Finset.range (n + 1),
        (sm d m (anc.length + 1) : ℤ) * (sm d (n - m) anc.length : ℤ))
        = ((∑ m ∈ Finset.range (n + 1),
            sm d m (anc.length + 1) * sm d (n - m) anc.length : ℕ) : ℤ) := by
      push_cast; rfl
    rw [Int.natAbs_mul, hS, Int.natAbs_natCast]
    have h := conv_le (d := d) (n := n) (a := fun m => sm d m (anc.length + 1))
      (b := fun m => sm d m anc.length) (fun m _ => sm_le m _) (fun m _ => sm_le m _)
    have hc := catalan_le_four_pow (n + 1)
    calc (sd G d v anc).natAbs
          * ∑ m ∈ Finset.range (n + 1), sm d m (anc.length + 1) * sm d (n - m) anc.length
        ≤ dl G d v anc * (4 ^ (n + 1) * d ^ n) :=
          Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ hc))
      _ = 4 ^ (n + 1) * (d ^ n * dl G d v anc) := by ring
  unfold Lrem
  calc _ ≤ 2 * 16 ^ n * (d * psi G d n v anc) + 2 * 16 ^ n * (d * psi G d n v anc)
          + 4 ^ (n + 1) * (d ^ n * dl G d v anc) :=
        (Int.natAbs_add_le _ _).trans
          (Nat.add_le_add ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hT1 hT2)) hT3)
    _ = _ := by ring

/-- The difference from the model is bounded by the potential. -/
theorem natAbs_D_le (n : ℕ) :
    ∀ (v : V) (anc : List V), (D G d n v anc).natAbs ≤ 16 ^ n * psi G d n v anc := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v anc
    rcases n with _ | n
    · simp
    · rw [D_succ]
      have h1 : (∑ w ∈ av G v anc, D G d n w (v :: anc)).natAbs
          ≤ 16 ^ n * psi G d (n + 1) v anc :=
        calc (∑ w ∈ av G v anc, D G d n w (v :: anc)).natAbs
            ≤ ∑ w ∈ av G v anc, (D G d n w (v :: anc)).natAbs := natAbs_sum_le _ _
          _ ≤ ∑ w ∈ av G v anc, 16 ^ n * psi G d n w (v :: anc) :=
              Finset.sum_le_sum fun w _ => ih n (Nat.lt_succ_self n) w (v :: anc)
          _ = 16 ^ n * ∑ w ∈ av G v anc, psi G d n w (v :: anc) := by rw [Finset.mul_sum]
          _ ≤ 16 ^ n * psi G d (n + 1) v anc := Nat.mul_le_mul_left _ (sum_psi_le n v anc)
      have h2 := natAbs_Lrem_le hd n (fun m hm => ih m (Nat.lt_succ_of_le hm)) v anc
      have h3 : d * psi G d n v anc ≤ psi G d (n + 1) v anc := psi_mono n v anc
      have h4 : d ^ n * dl G d v anc ≤ psi G d (n + 1) v anc := dl_le_psi n v anc
      have h5 : (4 : ℕ) ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
      calc (∑ w ∈ av G v anc, D G d n w (v :: anc) + Lrem G d n v anc).natAbs
          ≤ 16 ^ n * psi G d (n + 1) v anc
            + (4 * 16 ^ n * (d * psi G d n v anc) + 4 ^ (n + 1) * (d ^ n * dl G d v anc)) :=
            (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)
        _ ≤ 16 ^ n * psi G d (n + 1) v anc
            + (4 * 16 ^ n * psi G d (n + 1) v anc + 4 * 16 ^ n * psi G d (n + 1) v anc) := by
            have e : (4 : ℕ) ^ (n + 1) ≤ 4 * 16 ^ n := by rw [pow_succ]; omega
            gcongr
        _ ≤ 16 ^ (n + 1) * psi G d (n + 1) v anc := by
            rw [pow_succ 16 n]
            nlinarith [Nat.zero_le (16 ^ n * psi G d (n + 1) v anc)]

/-- The difference from the model, up to the sum of the top order discrepancies. -/
theorem natAbs_D_sub_le (n : ℕ) :
    ∀ (v : V) (anc : List V),
      (D G d (n + 1) v anc - sgnSum G d n v anc).natAbs ≤ 16 ^ (n + 1) * (d * psi G d n v anc) := by
  induction n with
  | zero =>
    intro v anc
    have : D G d 1 v anc - sgnSum G d 0 v anc = 0 := by
      rw [D_succ]
      simp [Lrem, sgnSum]
    rw [this]
    simp
  | succ n ih =>
    intro v anc
    have e : D G d (n + 1 + 1) v anc - sgnSum G d (n + 1) v anc
        = ∑ w ∈ av G v anc, (D G d (n + 1) w (v :: anc) - sgnSum G d n w (v :: anc))
          + Lrem G d (n + 1) v anc := by
      rw [D_succ (n + 1), Finset.sum_sub_distrib]
      simp only [sgnSum]
      ring
    rw [e]
    have h1 : (∑ w ∈ av G v anc, (D G d (n + 1) w (v :: anc) - sgnSum G d n w (v :: anc))).natAbs
        ≤ 16 ^ (n + 1) * (d * psi G d (n + 1) v anc) :=
      calc (∑ w ∈ av G v anc, (D G d (n + 1) w (v :: anc) - sgnSum G d n w (v :: anc))).natAbs
          ≤ ∑ w ∈ av G v anc, (D G d (n + 1) w (v :: anc) - sgnSum G d n w (v :: anc)).natAbs :=
            natAbs_sum_le _ _
        _ ≤ ∑ w ∈ av G v anc, 16 ^ (n + 1) * (d * psi G d n w (v :: anc)) :=
            Finset.sum_le_sum fun w _ => ih w (v :: anc)
        _ = 16 ^ (n + 1) * (d * ∑ w ∈ av G v anc, psi G d n w (v :: anc)) := by
            simp only [Finset.mul_sum]
        _ ≤ 16 ^ (n + 1) * (d * psi G d (n + 1) v anc) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_psi_le n v anc))
    have h2 := natAbs_Lrem_le hd (n + 1) (fun m _ => natAbs_D_le hd m) v anc
    have h4 : d ^ (n + 1) * dl G d v anc ≤ d * psi G d (n + 1) v anc := by
      have := dl_le_psi (G := G) (d := d) n v anc
      calc d ^ (n + 1) * dl G d v anc = d * (d ^ n * dl G d v anc) := by ring
        _ ≤ d * psi G d (n + 1) v anc := Nat.mul_le_mul_left _ this
    have h5 : (4 : ℕ) ^ (n + 1) ≤ 16 ^ (n + 1) := Nat.pow_le_pow_left (by norm_num) _
    calc (∑ w ∈ av G v anc, (D G d (n + 1) w (v :: anc) - sgnSum G d n w (v :: anc))
            + Lrem G d (n + 1) v anc).natAbs
        ≤ 16 ^ (n + 1) * (d * psi G d (n + 1) v anc)
          + (4 * 16 ^ (n + 1) * (d * psi G d (n + 1) v anc)
            + 4 ^ (n + 1 + 1) * (d ^ (n + 1) * dl G d v anc)) :=
          (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 16 ^ (n + 1) * (d * psi G d (n + 1) v anc)
          + (4 * 16 ^ (n + 1) * (d * psi G d (n + 1) v anc)
            + 4 * 16 ^ (n + 1) * (d * psi G d (n + 1) v anc)) := by
          have e : (4 : ℕ) ^ (n + 1 + 1) ≤ 4 * 16 ^ (n + 1) := by rw [pow_succ 4 (n + 1)]; omega
          gcongr
      _ ≤ 16 ^ (n + 1 + 1) * (d * psi G d (n + 1) v anc) := by
          rw [pow_succ 16 (n + 1)]
          nlinarith [Nat.zero_le (16 ^ (n + 1) * (d * psi G d (n + 1) v anc))]

end Bounds

end Tree

end UpperMatching
