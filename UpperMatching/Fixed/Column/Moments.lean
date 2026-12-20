import UpperMatching.Fixed.Column.Pointwise

/-!
# Lemma 6.3, parts (b)–(c): the expectations

Expectations over the random set `R` of retained rows of the quantities of
`UpperMatching/Fixed/Column/Pointwise.lean`, for a fixed supported permutation `σ`
(`proof.md` lines 672–686):

* `bernE_uR_pow`: the even moments of `s_i - p d` are `O(d^a)` (this replaces the good event of
  the source);
* `bernE_Qp_sq`: the second moment of the quadratic form is at most `2 d²`;
* `bernE_Err_le`: `𝔼 Err_k ≤ A / d²` with `A = errConst C p₀` for `p ∈ [p₀, 1]`;
* `column_bound`: for every supported `σ`,
  `𝔼 ∑_{j ∈ σR} (1 - T_j)²/(1 + T_j) ≥ ∑_k ((1 - p)/(16 d²) ∑_{h ≠ k} c_{kh}² - A/d²)`,
  which is (D.5) before the sum over the diagonal coefficients and the linear algebra.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Column

lemma sub_pow_le (x y : ℝ) (a : ℕ) :
    (x - y) ^ (2 * a) ≤ 4 ^ a * (x ^ (2 * a) + y ^ (2 * a)) := by
  have h : (x - y) ^ 2 ≤ 4 * max (x ^ 2) (y ^ 2) := by
    have h1 := le_max_left (x ^ 2) (y ^ 2)
    have h2 := le_max_right (x ^ 2) (y ^ 2)
    nlinarith [sq_nonneg (x + y)]
  have hx : 0 ≤ x ^ (2 * a) := by rw [pow_mul]; positivity
  have hy : 0 ≤ y ^ (2 * a) := by rw [pow_mul]; positivity
  calc (x - y) ^ (2 * a) = ((x - y) ^ 2) ^ a := pow_mul _ _ _
    _ ≤ (4 * max (x ^ 2) (y ^ 2)) ^ a := pow_le_pow_left₀ (sq_nonneg _) h a
    _ = 4 ^ a * (max (x ^ 2) (y ^ 2)) ^ a := mul_pow _ _ _
    _ ≤ 4 ^ a * (x ^ (2 * a) + y ^ (2 * a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases max_cases (x ^ 2) (y ^ 2) with h | h
        · rw [h.1, ← pow_mul]; linarith
        · rw [h.1, ← pow_mul]; linarith

/-- The constant of the moment of order `2a` of `s_i - p d`. -/
noncomputable def Umom (C a : ℕ) : ℝ := 4 ^ a * (Kmom a + (C : ℝ) ^ (2 * a))

lemma Umom_nonneg (C a : ℕ) : 0 ≤ Umom C a := by
  unfold Umom
  have := (Kmom_pos a).le
  positivity

variable {W : Type*} [Fintype W] [DecidableEq W]

section Graph

variable {H : SimpleGraph W} [DecidableRel H.Adj] {σ : Equiv.Perm W} {p : ℝ} {d : ℕ} {C : ℕ}

lemma Bm_sq (i h : W) : Bm H σ i h ^ 2 = Bm H σ i h := by
  unfold Bm
  split_ifs <;> simp

lemma abs_Bm_le_one (i h : W) : |Bm H σ i h| ≤ 1 := by
  rw [abs_of_nonneg (Bm_nonneg H σ i h)]
  exact Bm_le_one H σ i h

/-- Even moments of `∑_h B_{ih} ξ_h`. -/
lemma bernE_row_pow (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d) (hdeg : ∀ v, H.degree v ≤ d)
    (i : W) (a : ℕ) :
    bernE p (fun R => (∑ h, Bm H σ i h * xi p R h) ^ (2 * a)) ≤ Kmom a * (d : ℝ) ^ a := by
  refine bernE_moment hp0 hp1 (fun h => Bm H σ i h) Finset.univ
    (fun h _ => abs_Bm_le_one i h) (by exact_mod_cast hd) ?_ a
  simp_rw [Bm_sq]
  rw [sum_Bm_row]
  exact_mod_cast hdeg i

/-- Even moments of `Z_k = ∑_i B_{ik} ξ_i`. -/
lemma bernE_Zk_pow (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d) (hdeg : ∀ v, H.degree v ≤ d)
    (k : W) (a : ℕ) :
    bernE p (fun R => Zk H σ p k R ^ (2 * a)) ≤ Kmom a * (d : ℝ) ^ a := by
  refine bernE_moment hp0 hp1 (fun i => Bm H σ i k) Finset.univ
    (fun i _ => abs_Bm_le_one i k) (by exact_mod_cast hd) ?_ a
  simp_rw [Bm_sq]
  rw [sum_Bm_col]
  exact_mod_cast hdeg (σ k)

/-- Even moments of `u_i = s_i - p d` (`proof.md` line 676, the moment bound). -/
lemma bernE_uR_pow (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (i : W) (a : ℕ) :
    bernE p (fun R => uR H σ p d R i ^ (2 * a)) ≤ Umom C a * (d : ℝ) ^ a := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
  have h2 : (d : ℝ) ≤ (H.degree i : ℝ) + C := by exact_mod_cast (hdeg i).1
  have hw : |p * ((d : ℝ) - (H.degree i : ℝ))| ≤ (C : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg hp0 (by linarith))]
    calc p * ((d : ℝ) - (H.degree i : ℝ)) ≤ 1 * (C : ℝ) :=
          mul_le_mul hp1 (by linarith) (by linarith) zero_le_one
      _ = C := one_mul _
  have hpt : ∀ R : Finset W, uR H σ p d R i ^ (2 * a)
      ≤ 4 ^ a * (∑ h, Bm H σ i h * xi p R h) ^ (2 * a) + 4 ^ a * (C : ℝ) ^ (2 * a) := by
    intro R
    rw [uR_eq]
    have := sub_pow_le (∑ h, Bm H σ i h * xi p R h) (p * ((d : ℝ) - (H.degree i : ℝ))) a
    have h3 := pow_le_of_abs_le hw a
    have h4 : (0 : ℝ) ≤ 4 ^ a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  refine (bernE_mono hp0 hp1 hpt).trans ?_
  rw [bernE_add, bernE_const_mul, bernE_const]
  have h5 := bernE_row_pow (σ := σ) hp0 hp1 hd (fun v => (hdeg v).2) i a
  have h6 : (1 : ℝ) ≤ (d : ℝ) ^ a := one_le_pow₀ hd'
  have h4 : (0 : ℝ) ≤ 4 ^ a := by positivity
  have h7 : (0 : ℝ) ≤ 4 ^ a * (C : ℝ) ^ (2 * a) := by
    have : (0 : ℝ) ≤ (C : ℝ) ^ (2 * a) := by positivity
    positivity
  unfold Umom
  nlinarith [mul_le_mul_of_nonneg_left h5 h4, mul_le_mul_of_nonneg_left h6 h7]

lemma aQ_nonneg (k i h : W) : 0 ≤ aQ H σ k i h := by
  unfold aQ
  split_ifs <;>
    first | exact le_rfl | exact mul_nonneg (Bm_nonneg H σ i k) (Bm_nonneg H σ i h)

lemma aQ_le (k i h : W) : aQ H σ k i h ≤ Bm H σ i k * Bm H σ i h := by
  unfold aQ
  split_ifs <;>
    first | exact le_rfl | exact mul_nonneg (Bm_nonneg H σ i k) (Bm_nonneg H σ i h)

lemma aQ_le_one (k i h : W) : aQ H σ k i h ≤ 1 := by
  refine (aQ_le k i h).trans ?_
  calc Bm H σ i k * Bm H σ i h ≤ 1 * 1 :=
        mul_le_mul (Bm_le_one H σ i k) (Bm_le_one H σ i h) (Bm_nonneg H σ i h) zero_le_one
    _ = 1 := one_mul 1

/-- The second moment of the quadratic form `Q'_k` (`proof.md` line 678: "only `O(d²)` terms
can survive in the squared expansion by the singleton rule"). -/
lemma bernE_Qp_sq (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hdeg : ∀ v, H.degree v ≤ d) (k : W) :
    bernE p (fun R => Qp H σ p k R ^ 2) ≤ 2 * (d : ℝ) ^ 2 := by
  have h := bernE_quad_sq_le hp0 hp1 (aQ H σ k) (aQ_nonneg k) (fun i => by simp [aQ])
  refine h.trans ?_
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc ∑ i, ∑ h, (aQ H σ k i h ^ 2 + aQ H σ k i h * aQ H σ k h i)
      ≤ ∑ i, ∑ h, 2 * (Bm H σ i k * Bm H σ i h) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => ?_
        have a0 := aQ_nonneg (H := H) (σ := σ) k i h
        have a1 := aQ_le (H := H) (σ := σ) k i h
        have a2 := aQ_le_one (H := H) (σ := σ) k i h
        have a3 := aQ_le_one (H := H) (σ := σ) k h i
        nlinarith [mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]
    _ = 2 * ∑ i, Bm H σ i k * ∑ h, Bm H σ i h := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * ∑ i, Bm H σ i k * (d : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (Bm_nonneg H σ i k)
        rw [sum_Bm_row]
        exact_mod_cast hdeg i
    _ = 2 * ((∑ i, Bm H σ i k) * (d : ℝ)) := by rw [Finset.sum_mul]
    _ ≤ 2 * ((d : ℝ) * (d : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hd0) (by norm_num)
        rw [sum_Bm_col]
        exact_mod_cast hdeg (σ k)
    _ = 2 * (d : ℝ) ^ 2 := by ring

lemma bernE_uR_four (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (i : W) :
    bernE p (fun R => uR H σ p d R i ^ 4) ≤ Umom C 2 * (d : ℝ) ^ 2 :=
  bernE_uR_pow hp0 hp1 hd hdeg i 2

lemma bernE_uR_eight (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (i : W) :
    bernE p (fun R => uR H σ p d R i ^ 8) ≤ Umom C 4 * (d : ℝ) ^ 4 :=
  bernE_uR_pow hp0 hp1 hd hdeg i 4

lemma bernE_uR_twelve (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (i : W) :
    bernE p (fun R => uR H σ p d R i ^ 12) ≤ Umom C 6 * (d : ℝ) ^ 6 :=
  bernE_uR_pow hp0 hp1 hd hdeg i 6

lemma bernE_rr_sq (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (i : W) :
    bernE p (fun R => rr H σ p d R i ^ 2)
      ≤ 8 / (p * (d : ℝ)) ^ 6 * (Umom C 2 * (d : ℝ) ^ 2)
        + 32 / (p * (d : ℝ)) ^ 8 * (Umom C 4 * (d : ℝ) ^ 4) := by
  have hpt : ∀ R : Finset W, rr H σ p d R i ^ 2
      ≤ 8 / (p * (d : ℝ)) ^ 6 * uR H σ p d R i ^ 4
        + 32 / (p * (d : ℝ)) ^ 8 * uR H σ p d R i ^ 8 := by
    intro R
    unfold rr
    have e : 8 / (p * (d : ℝ)) ^ 6 * uR H σ p d R i ^ 4
        + 32 / (p * (d : ℝ)) ^ 8 * uR H σ p d R i ^ 8
        = 2 * (2 * uR H σ p d R i ^ 2 / (p * (d : ℝ)) ^ 3) ^ 2
          + 2 * (4 * uR H σ p d R i ^ 4 / (p * (d : ℝ)) ^ 4) ^ 2 := by
      rw [div_pow, div_pow]
      ring
    rw [e]
    nlinarith [sq_nonneg (2 * uR H σ p d R i ^ 2 / (p * (d : ℝ)) ^ 3
      - 4 * uR H σ p d R i ^ 4 / (p * (d : ℝ)) ^ 4)]
  refine (bernE_mono hp0 hp1 hpt).trans ?_
  rw [bernE_add, bernE_const_mul, bernE_const_mul]
  have h1 := bernE_uR_four (σ := σ) hp0 hp1 hd hdeg i
  have h2 := bernE_uR_eight (σ := σ) hp0 hp1 hd hdeg i
  have c1 : 0 ≤ 8 / (p * (d : ℝ)) ^ 6 := by positivity
  have c2 : 0 ≤ 32 / (p * (d : ℝ)) ^ 8 := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 c1, mul_le_mul_of_nonneg_left h2 c2]

lemma bernE_q4 (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (i : W) :
    bernE p (fun R => q4 H σ p d R i)
      ≤ 16 / (p * (d : ℝ)) ^ 8 * (Umom C 2 * (d : ℝ) ^ 2)
        + 256 / (p * (d : ℝ)) ^ 12 * (Umom C 6 * (d : ℝ) ^ 6) := by
  have e : (fun R : Finset W => q4 H σ p d R i)
      = fun R => 16 / (p * (d : ℝ)) ^ 8 * uR H σ p d R i ^ 4
        + 256 / (p * (d : ℝ)) ^ 12 * uR H σ p d R i ^ 12 := by
    funext R
    unfold q4
    ring
  rw [e, bernE_add, bernE_const_mul, bernE_const_mul]
  have h1 := bernE_uR_four (σ := σ) hp0 hp1 hd hdeg i
  have h2 := bernE_uR_twelve (σ := σ) hp0 hp1 hd hdeg i
  have c1 : 0 ≤ 16 / (p * (d : ℝ)) ^ 8 := by positivity
  have c2 : 0 ≤ 256 / (p * (d : ℝ)) ^ 12 := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 c1, mul_le_mul_of_nonneg_left h2 c2]

/-- The explicit bound for `𝔼 Err_k`. -/
lemma bernE_Err_le_aux (hp0 : 0 < p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (k : W) :
    bernE p (Err H σ p d C k)
      ≤ 1 / (8 * (p * (d : ℝ)) ^ 2) + (C : ℝ) ^ 2 / (d : ℝ) ^ 2 + (C : ℝ) ^ 2 / (p * (d : ℝ)) ^ 2
        + 2 * (d : ℝ) ^ 2 / (p * (d : ℝ)) ^ 4 + 27 / 16 * ((C : ℝ) ^ 4 / (d : ℝ) ^ 4)
        + 2 / (p * (d : ℝ)) ^ 4 * (2 * (d : ℝ) ^ 2)
        + (d : ℝ) * ((d : ℝ) * (8 / (p * (d : ℝ)) ^ 6 * (Umom C 2 * (d : ℝ) ^ 2)
            + 32 / (p * (d : ℝ)) ^ 8 * (Umom C 4 * (d : ℝ) ^ 4)))
        + 27 / 16 * (d : ℝ) ^ 3 * ((d : ℝ) * (16 / (p * (d : ℝ)) ^ 8 * (Umom C 2 * (d : ℝ) ^ 2)
            + 256 / (p * (d : ℝ)) ^ 12 * (Umom C 6 * (d : ℝ) ^ 6)))
        + 27 / 16 / (p * (d : ℝ)) ^ 4 * (Kmom 2 * (d : ℝ) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdegU : ∀ v, H.degree v ≤ d := fun v => (hdeg v).2
  have hcol : ∑ i, Bm H σ i k ≤ (d : ℝ) := by
    rw [sum_Bm_col]
    exact_mod_cast hdegU (σ k)
  have e : Err H σ p d C k = fun R =>
      (1 / (8 * (p * (d : ℝ)) ^ 2) + (C : ℝ) ^ 2 / (d : ℝ) ^ 2 + (C : ℝ) ^ 2 / (p * (d : ℝ)) ^ 2
        + 2 * (d : ℝ) ^ 2 / (p * (d : ℝ)) ^ 4 + 27 / 16 * ((C : ℝ) ^ 4 / (d : ℝ) ^ 4))
      + 2 / (p * (d : ℝ)) ^ 4 * Qp H σ p k R ^ 2
      + (d : ℝ) * ∑ i, Bm H σ i k * rr H σ p d R i ^ 2
      + 27 / 16 * (d : ℝ) ^ 3 * ∑ i, Bm H σ i k * q4 H σ p d R i
      + 27 / 16 / (p * (d : ℝ)) ^ 4 * Zk H σ p k R ^ 4 := by
    funext R
    unfold Err
    ring
  rw [e]
  simp only [bernE_add, bernE_const_mul, bernE_const, bernE_sum]
  have hQ := bernE_Qp_sq (σ := σ) hp0.le hp1 hdegU k
  have hZ : bernE p (fun R => Zk H σ p k R ^ 4) ≤ Kmom 2 * (d : ℝ) ^ 2 :=
    bernE_Zk_pow hp0.le hp1 hd hdegU k 2
  have hrr0 : 0 ≤ 8 / (p * (d : ℝ)) ^ 6 * (Umom C 2 * (d : ℝ) ^ 2)
      + 32 / (p * (d : ℝ)) ^ 8 * (Umom C 4 * (d : ℝ) ^ 4) := by
    have := Umom_nonneg C 2
    have := Umom_nonneg C 4
    positivity
  have hq0 : 0 ≤ 16 / (p * (d : ℝ)) ^ 8 * (Umom C 2 * (d : ℝ) ^ 2)
      + 256 / (p * (d : ℝ)) ^ 12 * (Umom C 6 * (d : ℝ) ^ 6) := by
    have := Umom_nonneg C 2
    have := Umom_nonneg C 6
    positivity
  have hrr : ∑ i, Bm H σ i k * bernE p (fun R => rr H σ p d R i ^ 2)
      ≤ (d : ℝ) * (8 / (p * (d : ℝ)) ^ 6 * (Umom C 2 * (d : ℝ) ^ 2)
        + 32 / (p * (d : ℝ)) ^ 8 * (Umom C 4 * (d : ℝ) ^ 4)) := by
    calc ∑ i, Bm H σ i k * bernE p (fun R => rr H σ p d R i ^ 2)
        ≤ ∑ i, Bm H σ i k * (8 / (p * (d : ℝ)) ^ 6 * (Umom C 2 * (d : ℝ) ^ 2)
          + 32 / (p * (d : ℝ)) ^ 8 * (Umom C 4 * (d : ℝ) ^ 4)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (bernE_rr_sq hp0.le hp1 hd hdeg i) (Bm_nonneg H σ i k)
      _ = (∑ i, Bm H σ i k) * (8 / (p * (d : ℝ)) ^ 6 * (Umom C 2 * (d : ℝ) ^ 2)
          + 32 / (p * (d : ℝ)) ^ 8 * (Umom C 4 * (d : ℝ) ^ 4)) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcol hrr0
  have hq : ∑ i, Bm H σ i k * bernE p (fun R => q4 H σ p d R i)
      ≤ (d : ℝ) * (16 / (p * (d : ℝ)) ^ 8 * (Umom C 2 * (d : ℝ) ^ 2)
        + 256 / (p * (d : ℝ)) ^ 12 * (Umom C 6 * (d : ℝ) ^ 6)) := by
    calc ∑ i, Bm H σ i k * bernE p (fun R => q4 H σ p d R i)
        ≤ ∑ i, Bm H σ i k * (16 / (p * (d : ℝ)) ^ 8 * (Umom C 2 * (d : ℝ) ^ 2)
          + 256 / (p * (d : ℝ)) ^ 12 * (Umom C 6 * (d : ℝ) ^ 6)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (bernE_q4 hp0.le hp1 hd hdeg i) (Bm_nonneg H σ i k)
      _ = (∑ i, Bm H σ i k) * (16 / (p * (d : ℝ)) ^ 8 * (Umom C 2 * (d : ℝ) ^ 2)
          + 256 / (p * (d : ℝ)) ^ 12 * (Umom C 6 * (d : ℝ) ^ 6)) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcol hq0
  have c1 : 0 ≤ 2 / (p * (d : ℝ)) ^ 4 := by positivity
  have c2 : 0 ≤ 27 / 16 * (d : ℝ) ^ 3 := by positivity
  have c3 : 0 ≤ 27 / 16 / (p * (d : ℝ)) ^ 4 := by positivity
  linarith [mul_le_mul_of_nonneg_left hQ c1, mul_le_mul_of_nonneg_left hrr hd'.le,
    mul_le_mul_of_nonneg_left hq c2, mul_le_mul_of_nonneg_left hZ c3]

/-- The constant `A(C, p₀)` in `𝔼 Err_k ≤ A / d²`. -/
noncomputable def errConst (C : ℕ) (p₀ : ℝ) : ℝ :=
  (1 / 8 + (C : ℝ) ^ 2 + 6 + 35 * Umom C 2 + 32 * Umom C 4 + 432 * Umom C 6 + 27 / 16 * Kmom 2)
      * (1 / p₀) ^ 12
    + (C : ℝ) ^ 2 + 27 / 16 * (C : ℝ) ^ 4

lemma errConst_nonneg (C : ℕ) {p₀ : ℝ} (hp₀ : 0 < p₀) : 0 ≤ errConst C p₀ := by
  unfold errConst
  have := Umom_nonneg C 2
  have := Umom_nonneg C 4
  have := Umom_nonneg C 6
  have := (Kmom_pos 2).le
  positivity

lemma inv_pow_le {p₀ p : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hp1 : p ≤ 1) {j : ℕ} (hj : j ≤ 12) :
    (1 / p) ^ j ≤ (1 / p₀) ^ 12 := by
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hp
  have h1 : 1 ≤ 1 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have h2 : 1 / p ≤ 1 / p₀ := one_div_le_one_div_of_le hp₀ hp
  calc (1 / p) ^ j ≤ (1 / p) ^ 12 := pow_le_pow_right₀ h1 hj
    _ ≤ (1 / p₀) ^ 12 := pow_le_pow_left₀ (by positivity) h2 12

/-- `𝔼 Err_k ≤ A / d²`, uniformly for `p ∈ [p₀, 1]`. -/
lemma bernE_Err_le {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (k : W) :
    bernE p (Err H σ p d C k) ≤ errConst C p₀ / (d : ℝ) ^ 2 := by
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine (bernE_Err_le_aux (σ := σ) hp0 hp1 hd hdeg k).trans ?_
  have hU2 := Umom_nonneg C 2
  have hU4 := Umom_nonneg C 4
  have hU6 := Umom_nonneg C 6
  have hK2 := (Kmom_pos 2).le
  have hC2 : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
  have hC4 : (0 : ℝ) ≤ (C : ℝ) ^ 4 := by positivity
  have i2 := inv_pow_le hp₀ hp hp1 (j := 2) (by norm_num)
  have i4 := inv_pow_le hp₀ hp hp1 (j := 4) (by norm_num)
  have i6 := inv_pow_le hp₀ hp hp1 (j := 6) (by norm_num)
  have i8 := inv_pow_le hp₀ hp hp1 (j := 8) (by norm_num)
  have i12 := inv_pow_le hp₀ hp hp1 (j := 12) (by norm_num)
  set Q : ℝ := (1 / p₀) ^ 12 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have e : 1 / (8 * (p * (d : ℝ)) ^ 2) + (C : ℝ) ^ 2 / (d : ℝ) ^ 2 + (C : ℝ) ^ 2 / (p * (d : ℝ)) ^ 2
        + 2 * (d : ℝ) ^ 2 / (p * (d : ℝ)) ^ 4 + 27 / 16 * ((C : ℝ) ^ 4 / (d : ℝ) ^ 4)
        + 2 / (p * (d : ℝ)) ^ 4 * (2 * (d : ℝ) ^ 2)
        + (d : ℝ) * ((d : ℝ) * (8 / (p * (d : ℝ)) ^ 6 * (Umom C 2 * (d : ℝ) ^ 2)
            + 32 / (p * (d : ℝ)) ^ 8 * (Umom C 4 * (d : ℝ) ^ 4)))
        + 27 / 16 * (d : ℝ) ^ 3 * ((d : ℝ) * (16 / (p * (d : ℝ)) ^ 8 * (Umom C 2 * (d : ℝ) ^ 2)
            + 256 / (p * (d : ℝ)) ^ 12 * (Umom C 6 * (d : ℝ) ^ 6)))
        + 27 / 16 / (p * (d : ℝ)) ^ 4 * (Kmom 2 * (d : ℝ) ^ 2)
      = (1 / 8 * (1 / p) ^ 2 + (C : ℝ) ^ 2 + (C : ℝ) ^ 2 * (1 / p) ^ 2 + 6 * (1 / p) ^ 4
          + 8 * Umom C 2 * (1 / p) ^ 6 + 32 * Umom C 4 * (1 / p) ^ 8
          + 27 * Umom C 2 * (1 / p) ^ 8 + 432 * Umom C 6 * (1 / p) ^ 12
          + 27 / 16 * Kmom 2 * (1 / p) ^ 4) * (1 / (d : ℝ) ^ 2)
        + 27 / 16 * (C : ℝ) ^ 4 * (1 / (d : ℝ) ^ 4) := by
    field_simp
    ring
  rw [e]
  have inner : 1 / 8 * (1 / p) ^ 2 + (C : ℝ) ^ 2 + (C : ℝ) ^ 2 * (1 / p) ^ 2 + 6 * (1 / p) ^ 4
          + 8 * Umom C 2 * (1 / p) ^ 6 + 32 * Umom C 4 * (1 / p) ^ 8
          + 27 * Umom C 2 * (1 / p) ^ 8 + 432 * Umom C 6 * (1 / p) ^ 12
          + 27 / 16 * Kmom 2 * (1 / p) ^ 4
      ≤ (1 / 8 + (C : ℝ) ^ 2 + 6 + 35 * Umom C 2 + 32 * Umom C 4 + 432 * Umom C 6
          + 27 / 16 * Kmom 2) * Q + (C : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left i2 hC2, mul_le_mul_of_nonneg_left i6 hU2,
      mul_le_mul_of_nonneg_left i8 hU4, mul_le_mul_of_nonneg_left i8 hU2,
      mul_le_mul_of_nonneg_left i12 hU6, mul_le_mul_of_nonneg_left i4 hK2]
  have hE : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by positivity
  have h4 : 1 / (d : ℝ) ^ 4 ≤ 1 / (d : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd1 (by norm_num))
  have h5 := mul_le_mul_of_nonneg_right inner hE
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 27 / 16 * (C : ℝ) ^ 4)
  have e2 : errConst C p₀ / (d : ℝ) ^ 2
      = ((1 / 8 + (C : ℝ) ^ 2 + 6 + 35 * Umom C 2 + 32 * Umom C 4 + 432 * Umom C 6
          + 27 / 16 * Kmom 2) * Q + (C : ℝ) ^ 2) * (1 / (d : ℝ) ^ 2)
        + 27 / 16 * (C : ℝ) ^ 4 * (1 / (d : ℝ) ^ 2) := by
    unfold errConst
    ring
  rw [e2]
  linarith

/-- **(D.5) for a fixed supported permutation**, before the linear algebra:
`𝔼 ∑_{j ∈ σR} (1 - T_j)²/(1 + T_j) ≥ ∑_k ((1 - p)/(16 d²) ∑_{h ≠ k} c_{kh}² - A/d²)`. -/
theorem column_bound {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (hσ : ∀ v, H.Adj v (σ v)) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) :
    ∑ k, ((1 - p) / (16 * (d : ℝ) ^ 2) * ∑ h ∈ (Finset.univ : Finset W).erase k, cK H σ d k h ^ 2
        - errConst C p₀ / (d : ℝ) ^ 2)
      ≤ bernE p (fun R => ∑ j ∈ R.image σ,
          (1 - revealT H σ R j) ^ 2 / (1 + revealT H σ R j)) := by
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpt : ∀ R : Finset W,
      ∑ k, (1 / (16 * (p * (d : ℝ)) ^ 2) * (eta R k * Lp H σ p d k R ^ 2) - Err H σ p d C k R)
        ≤ ∑ j ∈ R.image σ, (1 - revealT H σ R j) ^ 2 / (1 + revealT H σ R j) := by
    intro R
    rw [Finset.sum_image (fun a _ b _ h => σ.injective h), ← sum_eta_mul R]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ R
    · rw [eta_of_mem hk, one_mul, one_mul]
      have h1 := pointwise hσ hdeg hd hp0 hp1 R k
      have e : 1 / (16 * (p * (d : ℝ)) ^ 2) * Lp H σ p d k R ^ 2
          = Lp H σ p d k R ^ 2 / (16 * (p * (d : ℝ)) ^ 2) := by ring
      rw [e]
      exact h1
    · rw [eta_of_notMem hk, zero_mul, zero_mul, mul_zero]
      linarith [Err_nonneg H σ p d C k R]
  refine le_trans ?_ (bernE_mono hp0.le hp1 hpt)
  rw [bernE_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [bernE_sub, bernE_const_mul]
  have h1 : bernE p (fun R => eta R k * Lp H σ p d k R ^ 2)
      = p * (p * (1 - p)) * ∑ h ∈ (Finset.univ : Finset W).erase k, cK H σ d k h ^ 2 :=
    bernE_eta_mul_sq_sum p k (cK H σ d k)
  have h2 : bernE p (fun R => Err H σ p d C k R) ≤ errConst C p₀ / (d : ℝ) ^ 2 :=
    bernE_Err_le hp₀ hp hp1 hd hdeg k
  rw [h1]
  have e : 1 / (16 * (p * (d : ℝ)) ^ 2)
        * (p * (p * (1 - p)) * ∑ h ∈ (Finset.univ : Finset W).erase k, cK H σ d k h ^ 2)
      = (1 - p) / (16 * (d : ℝ) ^ 2)
        * ∑ h ∈ (Finset.univ : Finset W).erase k, cK H σ d k h ^ 2 := by
    field_simp
  rw [e]
  linarith

end Graph

end Column

end Fixed

end UpperMatching
