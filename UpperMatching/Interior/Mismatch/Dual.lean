import UpperMatching.Basic

/-!
# Lemma 4.5 (quantitative mismatch): the real dual and its lower bounds

This file is pure real analysis (`proof.md`, lines 367–371 and 388–400).  A real vector
`F 0, …, F (d - 1)` solving the recurrence (C.7),
`(d - i) F i - y i (i - 1) F (i - 1) = P - i C` for `0 ≤ i ≤ d`,
is bounded below by a discrete maximum principle:

* `dual_lower`: `ε / (i + 1) ≤ F i` when `4 d ε ≤ C`;
* `diff_lower`: `κ / ((k + 1) (k + 2)) ≤ F k - F (k + 1)` when `3 d κ ≤ 2 y ε`;
* `pointwise`: the summation of line 400, which turns these bounds into the weight
  `((a - b)² + t) / ((1 + a) (1 + b))` of one matched edge.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace MismatchAux

/-- A discrete maximum principle on `0, …, n - 1`: an operator with positive diagonal weights
`α` and nonnegative couplings `β` (to the right) and `γ` (to the left) cannot send a vector with
a negative entry to a nonnegative vector. -/
lemma max_principle (n : ℕ) (h α β γ : ℕ → ℝ)
    (hα : ∀ i < n, 0 < α i) (hβ : ∀ i < n, 0 ≤ β i) (hγ : ∀ i < n, 0 ≤ γ i)
    (hβ' : ∀ i < n, β i = 0 ∨ i + 1 < n) (hγ' : ∀ i < n, γ i = 0 ∨ 1 ≤ i)
    (hrow : ∀ i < n,
      0 ≤ α i * h i + β i * (h i - h (i + 1)) + γ i * (h i - h (i - 1))) :
    ∀ i < n, 0 ≤ h i := by
  intro i hi
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨j, hj, hmin⟩ :=
    Finset.exists_min_image (Finset.range n) h ⟨i, Finset.mem_range.mpr hi⟩
  rw [Finset.mem_range] at hj
  have hjneg : h j < 0 := lt_of_le_of_lt (hmin i (Finset.mem_range.mpr hi)) hneg
  have h1 : β j * (h j - h (j + 1)) ≤ 0 := by
    rcases hβ' j hj with h0 | h0
    · rw [h0]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hβ j hj)
        (sub_nonpos.mpr (hmin _ (Finset.mem_range.mpr h0)))
  have h2 : γ j * (h j - h (j - 1)) ≤ 0 := by
    rcases hγ' j hj with h0 | h0
    · rw [h0]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hγ j hj)
        (sub_nonpos.mpr (hmin _ (Finset.mem_range.mpr (by omega))))
  have h3 : α j * h j < 0 := mul_neg_of_pos_of_neg (hα j hj) hjneg
  linarith [hrow j hj]

section Recurrence

variable {d : ℕ} {y P Cc : ℝ} {F : ℕ → ℝ}

/-- Row `0` minus row `1` of (C.7). -/
lemma row_zero (h0 : (d : ℝ) * F 0 = P)
    (hS : ∀ i, i + 1 ≤ d →
      ((d : ℝ) - (i + 1)) * F (i + 1) - y * (i + 1) * i * F i = P - (i + 1) * Cc)
    (hd : 1 ≤ d) : (d : ℝ) * F 0 - ((d : ℝ) - 1) * F 1 = Cc := by
  have h1 := hS 0 hd
  simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, sub_zero] at h1
  linear_combination h0 - h1

/-- Row `k + 1` minus row `k + 2` of (C.7). -/
lemma row_succ
    (hS : ∀ i, i + 1 ≤ d →
      ((d : ℝ) - (i + 1)) * F (i + 1) - y * (i + 1) * i * F i = P - (i + 1) * Cc)
    {k : ℕ} (hk : k + 2 ≤ d) :
    ((d : ℝ) - k - 1) * F (k + 1) - y * (k + 1) * k * F k - ((d : ℝ) - k - 2) * F (k + 2)
      + y * (k + 2) * (k + 1) * F (k + 1) = Cc := by
  have h1 := hS k (by omega)
  have h2 := hS (k + 1) hk
  push_cast at h2
  linear_combination h1 - h2

/-- The first lower bound (`proof.md`, line 392): `F i ≥ ε / (i + 1)`. -/
lemma dual_lower (hd : 1 ≤ d) (hy : 0 < y) (hyd : y ≤ d)
    (h0 : (d : ℝ) * F 0 = P)
    (hS : ∀ i, i + 1 ≤ d →
      ((d : ℝ) - (i + 1)) * F (i + 1) - y * (i + 1) * i * F i = P - (i + 1) * Cc)
    {ε : ℝ} (hε : 0 ≤ ε) (hεC : 4 * d * ε ≤ Cc) :
    ∀ i < d, ε / (i + 1) ≤ F i := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have key := max_principle d (fun i => F i - ε / ((i : ℝ) + 1)) (fun i => 1 + 2 * i * y)
    (fun i => (d : ℝ) - 1 - i) (fun i => y * i * ((i : ℝ) - 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := key i hi
    linarith
  · intro i _
    positivity
  · intro i hi
    have : ((i : ℝ) + 1) ≤ d := by exact_mod_cast hi
    linarith
  · intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · have : (1 : ℝ) ≤ i := by exact_mod_cast hpos
      have : 0 ≤ (i : ℝ) - 1 := by linarith
      positivity
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) d with h | h
    · exact Or.inr h
    · left
      have : i + 1 = d := by omega
      rw [← this]
      push_cast
      ring
  · intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · left; simp
    · exact Or.inr hpos
  · intro i hi
    rcases i with _ | k
    · have hr := row_zero h0 hS hd
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, div_one,
        Nat.cast_one]
      have h2 : ε / (1 + 1) = ε / 2 := by norm_num
      rw [h2]
      nlinarith [mul_nonneg hε (sub_nonneg.mpr hd1)]
    · have hr := row_succ hS (k := k) (by omega)
      have hk2 : ((k : ℝ) + 2) ≤ d := by exact_mod_cast (by omega : k + 2 ≤ d)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = ε / ((k : ℝ) + 1) := ⟨_, rfl⟩
      obtain ⟨e2, he2⟩ : ∃ e2 : ℝ, e2 = ε / ((k : ℝ) + 1 + 1) := ⟨_, rfl⟩
      obtain ⟨e3, he3⟩ : ∃ e3 : ℝ, e3 = ε / ((k : ℝ) + 1 + 1 + 1) := ⟨_, rfl⟩
      have m1 : ((k : ℝ) + 1) * e1 = ε := by rw [he1]; field_simp
      have m2 : ((k : ℝ) + 2) * e2 = ε := by rw [he2]; field_simp; ring
      have p2 : 0 ≤ e2 := by rw [he2]; positivity
      have p3 : 0 ≤ e3 := by rw [he3]; positivity
      have l2 : e2 ≤ ε := by nlinarith
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [← he1, ← he2, ← he3]
      have hid : (1 + 2 * ((k : ℝ) + 1) * y) * (F (k + 1) - e2)
            + ((d : ℝ) - 1 - (k + 1)) * (F (k + 1) - e2 - (F (k + 1 + 1) - e3))
            + y * ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) * (F (k + 1) - e2 - (F k - e1))
          = Cc - (y * ε + e2 + ((d : ℝ) - k - 2) * (e2 - e3)) := by
        linear_combination hr + (y * k) * m1 - (y * (k + 1)) * m2
      rw [hid]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk2) p3, mul_nonneg (sub_nonneg.mpr hk2) p2,
        mul_nonneg hε (sub_nonneg.mpr hyd), mul_nonneg hε hk0,
        mul_nonneg (sub_nonneg.mpr l2) (sub_nonneg.mpr hk2), mul_nonneg hε (sub_nonneg.mpr hd1)]

/-- Row `1`-difference of the difference equation (`proof.md`, line 394) at `i = 1`. -/
lemma zrow_zero (h0 : (d : ℝ) * F 0 = P)
    (hS : ∀ i, i + 1 ≤ d →
      ((d : ℝ) - (i + 1)) * F (i + 1) - y * (i + 1) * i * F i = P - (i + 1) * Cc)
    (hd : 2 ≤ d) :
    (d : ℝ) * (F 0 - F 1) - ((d : ℝ) - 2) * (F 1 - F 2) = 2 * y * F 1 := by
  have h1 := row_zero h0 hS (by omega)
  have h2 := row_succ hS (k := 0) hd
  simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, sub_zero] at h2
  linear_combination h1 - h2

/-- The second lower bound (`proof.md`, lines 393–399): `F k - F (k + 1) ≥ κ / ((k+1)(k+2))`. -/
lemma diff_lower (hy : 0 < y) (hyd : y ≤ d)
    (h0 : (d : ℝ) * F 0 = P)
    (hS : ∀ i, i + 1 ≤ d →
      ((d : ℝ) - (i + 1)) * F (i + 1) - y * (i + 1) * i * F i = P - (i + 1) * Cc)
    {ε κ : ℝ} (hF : ∀ i < d, ε / (i + 1) ≤ F i) (hκ : 0 ≤ κ) (hκε : 3 * d * κ ≤ 2 * y * ε) :
    ∀ k, k + 2 ≤ d → κ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ F k - F (k + 1) := by
  have key := max_principle (d - 1)
    (fun k => F k - F (k + 1) - κ / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
    (fun k => 2 + 4 * y * k) (fun k => (d : ℝ) - 2 - k) (fun k => y * k * ((k : ℝ) - 1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := key k (by omega)
    linarith
  · intro k _
    positivity
  · intro k hk
    have : ((k : ℝ) + 2) ≤ d := by exact_mod_cast (by omega : k + 2 ≤ d)
    linarith
  · intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      have : 0 ≤ (k : ℝ) - 1 := by linarith
      positivity
  · intro k hk
    rcases Nat.lt_or_ge (k + 1) (d - 1) with h | h
    · exact Or.inr h
    · left
      have : d = k + 2 := by omega
      rw [this]
      push_cast
      ring
  · intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · left; simp
    · exact Or.inr hpos
  · intro k hk
    rcases k with _ | j
    · have hd2 : 2 ≤ d := by omega
      have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have hr := zrow_zero h0 hS hd2
      have hF1 := hF 1 (by omega)
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, Nat.cast_one]
        at hF1 ⊢
      norm_num at hF1 ⊢
      nlinarith [mul_nonneg hκ (sub_nonneg.mpr hd2'), mul_le_mul_of_nonneg_left hF1 hy.le]
    · have hj3 : j + 3 ≤ d := by omega
      have hj3' : ((j : ℝ) + 3) ≤ d := by exact_mod_cast hj3
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have r1 := row_succ hS (k := j) (by omega)
      have r2 := row_succ hS (k := j + 1) (by omega)
      have hFw := hF (j + 2) (by omega)
      push_cast at r2 hFw
      obtain ⟨v0, hv0⟩ : ∃ v0 : ℝ, v0 = κ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := ⟨_, rfl⟩
      obtain ⟨v1, hv1⟩ : ∃ v1 : ℝ, v1 = κ / (((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2)) :=
        ⟨_, rfl⟩
      obtain ⟨v2, hv2⟩ :
        ∃ v2 : ℝ, v2 = κ / (((j : ℝ) + 1 + 1 + 1) * ((j : ℝ) + 1 + 1 + 2)) := ⟨_, rfl⟩
      obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = κ / ((j : ℝ) + 1) := ⟨_, rfl⟩
      obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ, t2 = κ / ((j : ℝ) + 2) := ⟨_, rfl⟩
      obtain ⟨t3, ht3⟩ : ∃ t3 : ℝ, t3 = κ / ((j : ℝ) + 3) := ⟨_, rfl⟩
      obtain ⟨t4, ht4⟩ : ∃ t4 : ℝ, t4 = κ / ((j : ℝ) + 4) := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ε / ((j : ℝ) + 2 + 1) := ⟨_, rfl⟩
      have m1 : ((j : ℝ) + 1) * t1 = κ := by rw [ht1]; field_simp
      have m2 : ((j : ℝ) + 2) * t2 = κ := by rw [ht2]; field_simp
      have m3 : ((j : ℝ) + 3) * t3 = κ := by rw [ht3]; field_simp
      have m4 : ((j : ℝ) + 4) * t4 = κ := by rw [ht4]; field_simp
      have mw : ((j : ℝ) + 3) * w = ε := by rw [hw]; field_simp; ring
      have e0 : v0 = t1 - t2 := by rw [hv0, ht1, ht2]; field_simp; ring
      have e1 : v1 = t2 - t3 := by rw [hv1, ht2, ht3]; field_simp; ring
      have e2 : v2 = t3 - t4 := by rw [hv2, ht3, ht4]; field_simp; ring
      have p3 : 0 ≤ t3 := by rw [ht3]; positivity
      have p4 : 0 ≤ t4 := by rw [ht4]; positivity
      have q23 : ((j : ℝ) + 2) * (t2 - t3) = t3 := by linear_combination m2 - m3
      have q34 : ((j : ℝ) + 3) * (t3 - t4) = t4 := by linear_combination m3 - m4
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hj3p : (0 : ℝ) < (j : ℝ) + 3 := by positivity
      have l23 : 0 ≤ t2 - t3 := by
        refine le_of_mul_le_mul_left ?_ hj2
        rw [q23, mul_zero]
        exact p3
      have u23 : t2 - t3 ≤ t3 := by
        linarith [mul_nonneg hj0 l23]
      have l34 : 0 ≤ t3 - t4 := by
        refine le_of_mul_le_mul_left ?_ hj3p
        rw [q34, mul_zero]
        exact p4
      have hwt : 3 * d * t3 ≤ 2 * y * w := by
        have h3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
        refine le_of_mul_le_mul_left ?_ h3
        calc ((j : ℝ) + 3) * (3 * d * t3) = 3 * d * κ := by rw [← m3]; ring
          _ ≤ 2 * y * ε := hκε
          _ = ((j : ℝ) + 3) * (2 * y * w) := by rw [← mw]; ring
      rw [← hw] at hFw
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [← hv0, ← hv1, ← hv2, e0, e1, e2]
      have hid : (2 + 4 * y * ((j : ℝ) + 1)) * (F (j + 1) - F (j + 1 + 1) - (t2 - t3))
            + ((d : ℝ) - 2 - (j + 1))
              * (F (j + 1) - F (j + 1 + 1) - (t2 - t3)
                  - (F (j + 1 + 1) - F (j + 1 + 1 + 1) - (t3 - t4)))
            + y * ((j : ℝ) + 1) * ((j : ℝ) + 1 - 1)
              * (F (j + 1) - F (j + 1 + 1) - (t2 - t3) - (F j - F (j + 1) - (t1 - t2)))
          = 2 * y * F (j + 2)
            - (2 * y * t3 + ((d : ℝ) - j - 1) * (t2 - t3) - ((d : ℝ) - 3 - j) * (t3 - t4)) := by
        linear_combination r1 - r2 - y * (2 * ((j : ℝ) + 1)) * m2 + y * ((j : ℝ) + 2) * m3
          + y * j * m1
      rw [hid]
      have hdj : (0 : ℝ) ≤ (d : ℝ) - j - 1 := by linarith
      have hdj3 : (0 : ℝ) ≤ (d : ℝ) - 3 - j := by linarith
      linarith [mul_nonneg hdj3 l34, mul_nonneg hdj (sub_nonneg.mpr u23), mul_nonneg p3 hj0,
        mul_nonneg p3 (sub_nonneg.mpr hyd), mul_le_mul_of_nonneg_left hFw hy.le]

end Recurrence

/-! ### The summation (`proof.md`, line 400) -/

section Pointwise

variable {d : ℕ} {F : ℕ → ℝ} {κ : ℝ}

lemma tele (hz : ∀ k, k + 2 ≤ d → κ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ F k - F (k + 1))
    {a b : ℕ} (hab : b ≤ a) (ha : a + 1 ≤ d) :
    κ * (1 / ((b : ℝ) + 1) - 1 / ((a : ℝ) + 1)) ≤ F b - F a := by
  induction a, hab using Nat.le_induction with
  | base => simp
  | succ a hba ih =>
    have h1 := ih (by omega)
    have h2 := hz a (by omega)
    have e : κ * (1 / ((b : ℝ) + 1) - 1 / (((a + 1 : ℕ) : ℝ) + 1))
        = κ * (1 / ((b : ℝ) + 1) - 1 / ((a : ℝ) + 1))
          + κ / (((a : ℝ) + 1) * ((a : ℝ) + 2)) := by
      push_cast
      field_simp
      ring
    rw [e]
    linarith

lemma pointwise_aux (hκ : 0 ≤ κ)
    (hz : ∀ k, k + 2 ≤ d → κ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ F k - F (k + 1))
    {a b t : ℕ} (hab : b ≤ a) (ha : a + 1 ≤ d) (ht : t ≤ b) :
    κ * ((((a : ℝ) - b) ^ 2 + t) / ((1 + (a : ℝ)) * (1 + (b : ℝ))))
      ≤ t * ((F (b - 1) - F b) + (F (a - 1) - F a)) + ((a : ℝ) - b) * (F b - F a) := by
  have hab' : (0 : ℝ) ≤ (a : ℝ) - b := sub_nonneg.mpr (by exact_mod_cast hab)
  have h1 := mul_le_mul_of_nonneg_left (tele hz hab ha) hab'
  have h2 : (t : ℝ) * (κ / ((1 + (a : ℝ)) * (1 + (b : ℝ))))
      ≤ t * ((F (b - 1) - F b) + (F (a - 1) - F a)) := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hb := hz b' (by omega)
      have ha' := hz a' (by omega)
      have hapos : 0 ≤ κ / (((a' : ℝ) + 1) * ((a' : ℝ) + 2)) := by positivity
      have hle : κ / ((1 + (((a' + 1 : ℕ)) : ℝ)) * (1 + (((b' + 1 : ℕ)) : ℝ)))
          ≤ κ / (((b' : ℝ) + 1) * ((b' : ℝ) + 2)) := by
        apply div_le_div_of_nonneg_left hκ (by positivity)
        have hba : (b' : ℝ) ≤ a' := by exact_mod_cast (by omega : b' ≤ a')
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) b', Nat.cast_nonneg (α := ℝ) a']
      simp only [Nat.add_sub_cancel]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
      linarith
  have e : κ * ((((a : ℝ) - b) ^ 2 + t) / ((1 + (a : ℝ)) * (1 + (b : ℝ))))
      = ((a : ℝ) - b) * (κ * (1 / ((b : ℝ) + 1) - 1 / ((a : ℝ) + 1)))
        + (t : ℝ) * (κ / ((1 + (a : ℝ)) * (1 + (b : ℝ)))) := by
    field_simp
    ring
  rw [e]
  linarith

/-- The weight of one matched edge: for `a, b ≤ d - 1` free neighbours at the two ends and
`t ≤ min a b` common free neighbours. -/
lemma pointwise (hκ : 0 ≤ κ)
    (hz : ∀ k, k + 2 ≤ d → κ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ F k - F (k + 1))
    {a b t : ℕ} (ha : a + 1 ≤ d) (hb : b + 1 ≤ d) (hta : t ≤ a) (htb : t ≤ b) :
    κ * ((((a : ℝ) - b) ^ 2 + t) / ((1 + (a : ℝ)) * (1 + (b : ℝ))))
      ≤ t * ((F (b - 1) - F b) + (F (a - 1) - F a)) + ((a : ℝ) - b) * (F b - F a) := by
  rcases le_total b a with h | h
  · exact pointwise_aux hκ hz h ha htb
  · have h1 := pointwise_aux hκ hz h hb hta
    have e : κ * ((((a : ℝ) - b) ^ 2 + t) / ((1 + (a : ℝ)) * (1 + (b : ℝ))))
        = κ * ((((b : ℝ) - a) ^ 2 + t) / ((1 + (b : ℝ)) * (1 + (a : ℝ)))) := by
      ring
    rw [e]
    linarith

end Pointwise

end MismatchAux

end UpperMatching
