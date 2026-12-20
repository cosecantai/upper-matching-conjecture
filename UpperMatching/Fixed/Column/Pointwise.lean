import UpperMatching.Fixed.Column.Bern
import UpperMatching.Fixed.Column.Matrix

/-!
# Lemma 6.3, part (c): the linearisation (D.4), pointwise

For a supported permutation `σ`, a set `R` of retained rows and a column `σ k`, with `m = p d`,
`B_{ih} = A_{i,σ(h)}`, `s_i = ∑_h B_{ih} η_h`,
`T - 1 = (1/m) ∑_h (B_{hk} - (BᵗB)_{hk}/d) ξ_h + E_k` (`T_decomp`), where the error `E_k` is made
of two deterministic terms of size `C/d`, `C/m`, the quadratic form
`∑_{i,h} B_{ik} B_{ih} ξ_i ξ_h / m²` and the Taylor remainders of `1/s_i` (`proof.md` 678).

The source expands `1/s_i` on a good event.  Here the exact identity
`1/s = 1/m - (s - m)/m² + (s - m)²/(m² s)` is used, and for `s ≥ 1` the remainder is at most
`2 (s - m)²/m³ + 4 (s - m)⁴/m⁴` (`rho_bounds`), so no event is needed; similarly
`(1 - T)²/(1 + T) ≥ (T - 1)²/4 - (T - 1)⁴/16` for all `T ≥ 0` (`scalar_main`) replaces the bound
`T ≤ 3` on the good event.  The result is `pointwise`:
`(1 - T)²/(1 + T) ≥ L'_k²/(16 m²) - Err_k`, where `L'_k = ∑_{h ≠ k} c_{kh} ξ_h` and `Err_k ≥ 0`
is a sum of terms whose expectations are `O(1/d²)`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Column

/-! ### Scalar inequalities -/

lemma scalar_main {x : ℝ} (hx : -1 ≤ x) : x ^ 2 / 4 - x ^ 4 / 16 ≤ x ^ 2 / (2 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x + 1))
    (sq_nonneg (x - 1)), mul_nonneg (sq_nonneg x) (sq_nonneg (x - 1 / 2)), sq_nonneg x]

lemma pow_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) (n : ℕ) : a ^ (2 * n) ≤ b ^ (2 * n) := by
  have : a ^ (2 * n) = |a| ^ (2 * n) := by rw [pow_mul, pow_mul, sq_abs]
  rw [this]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

lemma sq_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  simpa using pow_le_of_abs_le h 1

lemma pow_four_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 4 ≤ b ^ 4 := by
  simpa using pow_le_of_abs_le h 2

lemma add_three_pow_four_le (a b c : ℝ) : (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - c ^ 2), sq_nonneg (b ^ 2 - c ^ 2)]
  have h0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := by linarith
    _ = _ := by ring

lemma add_four_sq_le (a b c e : ℝ) :
    (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e), sq_nonneg (b - c),
    sq_nonneg (b - e), sq_nonneg (c - e)]

lemma half_sq_sub_sq_le (y e : ℝ) : y ^ 2 / 2 - e ^ 2 ≤ (y + e) ^ 2 := by
  nlinarith [sq_nonneg (y + 2 * e)]

lemma add_sq_le_two (Q D d : ℝ) (h0 : 0 ≤ D) (h1 : D ≤ d) :
    (Q + D) ^ 2 ≤ 2 * d ^ 2 + 2 * Q ^ 2 := by
  nlinarith [sq_nonneg (Q - D), mul_nonneg h0 (sub_nonneg.mpr h1)]

lemma half_sq_sub_one_le (a L : ℝ) (ha : a ^ 2 ≤ 1) : L ^ 2 / 2 - 1 ≤ (a + L) ^ 2 := by
  nlinarith [sq_nonneg (2 * a + L)]

/-- The remainder of the first-order expansion of `1/s` at `m`. -/
lemma rho_bounds {s m : ℝ} (hs : 1 ≤ s) (hm : 0 < m) :
    0 ≤ s⁻¹ - 1 / m + (s - m) / m ^ 2
      ∧ s⁻¹ - 1 / m + (s - m) / m ^ 2 ≤ 2 * (s - m) ^ 2 / m ^ 3 + 4 * (s - m) ^ 4 / m ^ 4 := by
  have hs0 : 0 < s := by linarith
  have e : s⁻¹ - 1 / m + (s - m) / m ^ 2 = (s - m) ^ 2 / (m ^ 2 * s) := by
    field_simp
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  have hA : 0 ≤ 2 * (s - m) ^ 2 / m ^ 3 := by positivity
  have hB : 0 ≤ 4 * (s - m) ^ 4 / m ^ 4 := by positivity
  by_cases h : m / 2 ≤ s
  · have : (s - m) ^ 2 / (m ^ 2 * s) ≤ 2 * (s - m) ^ 2 / m ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (s - m)) (sq_nonneg m))
        (by linarith : (0 : ℝ) ≤ 2 * s - m)]
    linarith
  · rw [not_le] at h
    have h1 : (s - m) ^ 2 / (m ^ 2 * s) ≤ (s - m) ^ 2 / m ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg m]
    have h2 : (s - m) ^ 2 / m ^ 2 ≤ 4 * (s - m) ^ 4 / m ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ 4 * (s - m) ^ 2 - m ^ 2 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (s - m)) (sq_nonneg m)) h3]
    linarith

/-- The fourth power of `1/s - 1/m`. -/
lemma inv_sub_pow_four_le {s m : ℝ} (hs : 1 ≤ s) (hm : 0 < m) :
    (s⁻¹ - 1 / m) ^ 4 ≤ 16 * (s - m) ^ 4 / m ^ 8 + 256 * (s - m) ^ 12 / m ^ 12 := by
  have hs0 : 0 < s := by linarith
  have e : s⁻¹ - 1 / m = (m - s) / (s * m) := by
    field_simp
  have hA : 0 ≤ 16 * (s - m) ^ 4 / m ^ 8 := by positivity
  have hB : 0 ≤ 256 * (s - m) ^ 12 / m ^ 12 := by positivity
  by_cases h : m / 2 ≤ s
  · have h1 : (s⁻¹ - 1 / m) ^ 4 = (s - m) ^ 4 * (1 / (s * m) ^ 4) := by
      rw [e, div_pow]
      ring
    have h2 : 16 * (s - m) ^ 4 / m ^ 8 = (s - m) ^ 4 * (16 / m ^ 8) := by ring
    have h3 : 1 / (s * m) ^ 4 ≤ 16 / m ^ 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : m ^ 4 ≤ (2 * s) ^ 4 := pow_le_pow_left₀ hm.le (by linarith) 4
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ m ^ 4)]
    rw [h1, h2] at *
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (s - m) ^ 4)
    linarith
  · rw [not_le] at h
    set t : ℝ := (m - s) / m with ht
    have ht2 : 1 / 2 ≤ t := by
      rw [ht, le_div_iff₀ hm]
      linarith
    have h0 : 0 ≤ (m - s) / (s * m) := by
      apply div_nonneg (by linarith) (by positivity)
    have h1 : (m - s) / (s * m) ≤ t := by
      rw [ht]
      apply div_le_div_of_nonneg_left (by linarith) hm
      nlinarith
    have h2 : (s⁻¹ - 1 / m) ^ 4 ≤ t ^ 4 := by
      rw [e]
      exact pow_le_pow_left₀ h0 h1 4
    have h3 : (1 : ℝ) ≤ (2 * t) ^ 8 := one_le_pow₀ (by linarith)
    have h4 : t ^ 4 ≤ 256 * t ^ 12 := by
      have : 0 ≤ t ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 this]
    have h5 : 256 * t ^ 12 = 256 * (s - m) ^ 12 / m ^ 12 := by
      rw [ht, div_pow]
      ring
    linarith

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma sum_eta_mul (R : Finset W) (f : W → ℝ) : ∑ i, eta R i * f i = ∑ i ∈ R, f i := by
  simp only [eta, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The quantities of the linearisation -/

section Graph

variable (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W) (p : ℝ) (d : ℕ)

lemma revealS_cast (R : Finset W) (i : W) :
    (revealS H σ R i : ℝ) = ∑ h, Bm H σ i h * eta R h := by
  unfold revealS
  rw [Finset.card_filter]
  push_cast
  rw [← sum_eta_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold Bm
  ring

lemma one_le_revealS {σ : Equiv.Perm W} (hσ : ∀ v, H.Adj v (σ v)) {R : Finset W} {i : W}
    (hi : i ∈ R) : (1 : ℝ) ≤ (revealS H σ R i : ℝ) := by
  have : 0 < revealS H σ R i := by
    unfold revealS
    rw [Finset.card_pos]
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hσ i⟩⟩
  exact_mod_cast this

lemma revealT_eq (R : Finset W) (k : W) :
    revealT H σ R (σ k)
      = ∑ i, eta R i * (Bm H σ i k * ((revealS H σ R i : ℝ))⁻¹) := by
  unfold revealT
  rw [sum_eta_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold revealU Bm
  split_ifs <;> simp

/-- `u_i = s_i - p d`. -/
noncomputable def uR (R : Finset W) (i : W) : ℝ := (revealS H σ R i : ℝ) - p * (d : ℝ)

lemma uR_eq (R : Finset W) (i : W) :
    uR H σ p d R i = ∑ h, Bm H σ i h * xi p R h - p * ((d : ℝ) - (H.degree i : ℝ)) := by
  unfold uR
  rw [revealS_cast, ← sum_Bm_row H σ i]
  have : ∑ h, Bm H σ i h * eta R h = ∑ h, Bm H σ i h * xi p R h + ∑ h, p * Bm H σ i h := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by rw [eta_eq_xi_add p]; ring
  rw [this, ← Finset.mul_sum]
  ring

/-- `c_{kh} = B_{hk} - (BᵗB)_{hk}/d`. -/
noncomputable def cK (k h : W) : ℝ :=
  Bm H σ h k - (∑ i, Bm H σ i h * Bm H σ i k) / (d : ℝ)

lemma abs_cK_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, H.degree v ≤ d) (k h : W) :
    |cK H σ d k h| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 ≤ ∑ i, Bm H σ i h * Bm H σ i k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Bm_nonneg H σ i h) (Bm_nonneg H σ i k)
  have h2 : ∑ i, Bm H σ i h * Bm H σ i k ≤ (d : ℝ) := by
    calc ∑ i, Bm H σ i h * Bm H σ i k ≤ ∑ i, Bm H σ i k :=
          Finset.sum_le_sum fun i _ => by
            have := mul_le_mul_of_nonneg_right (Bm_le_one H σ i h) (Bm_nonneg H σ i k)
            linarith
      _ = (H.degree (σ k) : ℝ) := sum_Bm_col H σ k
      _ ≤ d := by exact_mod_cast hdeg (σ k)
  have h3 : 0 ≤ (∑ i, Bm H σ i h * Bm H σ i k) / (d : ℝ) := div_nonneg h1 hd'.le
  have h4 : (∑ i, Bm H σ i h * Bm H σ i k) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd']
    exact h2
  unfold cK
  rw [abs_le]
  constructor <;> linarith [Bm_nonneg H σ h k, Bm_le_one H σ h k]

/-- `L'_k = ∑_{h ≠ k} c_{kh} ξ_h`. -/
noncomputable def Lp (k : W) (R : Finset W) : ℝ :=
  ∑ h ∈ (Finset.univ : Finset W).erase k, cK H σ d k h * xi p R h

/-- The coefficients of the off-diagonal quadratic form. -/
noncomputable def aQ (k i h : W) : ℝ := if i = h then 0 else Bm H σ i k * Bm H σ i h

/-- `Q'_k = ∑_{i ≠ h} B_{ik} B_{ih} ξ_i ξ_h`. -/
noncomputable def Qp (k : W) (R : Finset W) : ℝ :=
  ∑ i, ∑ h, aQ H σ k i h * (xi p R i * xi p R h)

/-- `Z_k = ∑_i B_{ik} ξ_i`. -/
noncomputable def Zk (k : W) (R : Finset W) : ℝ := ∑ i, Bm H σ i k * xi p R i

/-- The bound for the Taylor remainder of `1/s_i`. -/
noncomputable def rr (R : Finset W) (i : W) : ℝ :=
  2 * uR H σ p d R i ^ 2 / (p * (d : ℝ)) ^ 3 + 4 * uR H σ p d R i ^ 4 / (p * (d : ℝ)) ^ 4

/-- The bound for `(1/s_i - 1/m)⁴`. -/
noncomputable def q4 (R : Finset W) (i : W) : ℝ :=
  16 * uR H σ p d R i ^ 4 / (p * (d : ℝ)) ^ 8 + 256 * uR H σ p d R i ^ 12 / (p * (d : ℝ)) ^ 12

/-- The error of column `k`. -/
noncomputable def Err (C : ℕ) (k : W) (R : Finset W) : ℝ :=
  1 / (8 * (p * (d : ℝ)) ^ 2) + (C : ℝ) ^ 2 / (d : ℝ) ^ 2 + (C : ℝ) ^ 2 / (p * (d : ℝ)) ^ 2
    + (2 * (d : ℝ) ^ 2 + 2 * Qp H σ p k R ^ 2) / (p * (d : ℝ)) ^ 4
    + (d : ℝ) * ∑ i, Bm H σ i k * rr H σ p d R i ^ 2
    + 27 / 16 * ((d : ℝ) ^ 3 * ∑ i, Bm H σ i k * q4 H σ p d R i
        + Zk H σ p k R ^ 4 / (p * (d : ℝ)) ^ 4 + (C : ℝ) ^ 4 / (d : ℝ) ^ 4)

lemma rr_nonneg {p : ℝ} (hp : 0 ≤ p) (R : Finset W) (i : W) : 0 ≤ rr H σ p d R i := by
  unfold rr
  positivity

lemma q4_nonneg (R : Finset W) (i : W) : 0 ≤ q4 H σ p d R i := by
  unfold q4
  positivity

lemma Err_nonneg (C : ℕ) (k : W) (R : Finset W) :
    0 ≤ Err H σ p d C k R := by
  have h1 : 0 ≤ ∑ i, Bm H σ i k * rr H σ p d R i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Bm_nonneg H σ i k) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i, Bm H σ i k * q4 H σ p d R i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Bm_nonneg H σ i k) (q4_nonneg H σ p d R i)
  unfold Err
  positivity

/-! ### The decomposition (D.4) -/

/-- (D.4) as an exact identity. -/
lemma T_decomp {p : ℝ} (hp : p ≠ 0) {d : ℕ} (hd : d ≠ 0) (R : Finset W) (k : W) :
    revealT H σ R (σ k) - 1
      = (∑ h, cK H σ d k h * xi p R h) / (p * (d : ℝ))
        - (∑ i, ∑ h, Bm H σ i k * Bm H σ i h * (xi p R i * xi p R h)) / (p * (d : ℝ)) ^ 2
        - ((d : ℝ) - (H.degree (σ k) : ℝ)) / (d : ℝ)
        + p / (p * (d : ℝ)) ^ 2
            * ∑ i, eta R i * Bm H σ i k * ((d : ℝ) - (H.degree i : ℝ))
        + ∑ i, eta R i * Bm H σ i k
            * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ))
                + ((revealS H σ R i : ℝ) - p * (d : ℝ)) / (p * (d : ℝ)) ^ 2) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  set m : ℝ := p * (d : ℝ) with hm
  have hm0 : m ≠ 0 := mul_ne_zero hp hd'
  set Y : W → ℝ := fun i => ∑ h, Bm H σ i h * xi p R h with hY
  set δ : W → ℝ := fun i => (d : ℝ) - (H.degree i : ℝ) with hδ
  have hs : ∀ i, (revealS H σ R i : ℝ) - m = Y i - p * δ i := fun i => uR_eq H σ p d R i
  -- the linear sums
  have h1 : ∑ i, eta R i * Bm H σ i k = ∑ i, Bm H σ i k * xi p R i + p * (H.degree (σ k) : ℝ) := by
    rw [← sum_Bm_col H σ k, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [eta_eq_xi_add p]; ring
  have h2 : ∑ i, eta R i * Bm H σ i k * ((revealS H σ R i : ℝ) - m)
      = ∑ i, ∑ h, Bm H σ i k * Bm H σ i h * (xi p R i * xi p R h)
        + p * ∑ h, (∑ i, Bm H σ i h * Bm H σ i k) * xi p R h
        - p * ∑ i, eta R i * Bm H σ i k * δ i := by
    have e1 : ∀ i, eta R i * Bm H σ i k * ((revealS H σ R i : ℝ) - m)
        = ∑ h, Bm H σ i k * Bm H σ i h * (xi p R i * xi p R h)
          + p * ∑ h, Bm H σ i h * Bm H σ i k * xi p R h
          - p * (eta R i * Bm H σ i k * δ i) := by
      intro i
      rw [hs i, eta_eq_xi_add p R i]
      have a1 : ∑ h, Bm H σ i k * Bm H σ i h * (xi p R i * xi p R h)
          = xi p R i * Bm H σ i k * Y i := by
        rw [hY, Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by ring
      have a2 : ∑ h, Bm H σ i h * Bm H σ i k * xi p R h = Bm H σ i k * Y i := by
        rw [hY, Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by ring
      rw [a1, a2]
      ring
    simp_rw [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 3
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => (Finset.sum_mul _ _ _).symm
  have h3 : ∑ h, cK H σ d k h * xi p R h
      = ∑ i, Bm H σ i k * xi p R i
        - (1 / (d : ℝ)) * ∑ h, (∑ i, Bm H σ i h * Bm H σ i k) * xi p R h := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => by unfold cK; ring
  -- splitting `1/s`
  have h0 : revealT H σ R (σ k)
      = (1 / m) * ∑ i, eta R i * Bm H σ i k
        - (1 / m ^ 2) * ∑ i, eta R i * Bm H σ i k * ((revealS H σ R i : ℝ) - m)
        + ∑ i, eta R i * Bm H σ i k
            * (((revealS H σ R i : ℝ))⁻¹ - 1 / m + ((revealS H σ R i : ℝ) - m) / m ^ 2) := by
    rw [revealT_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h0, h1, h2, h3]
  have e : p / m ^ 2 = 1 / (m * (d : ℝ)) := by
    rw [hm]
    field_simp
  have e' : p * (H.degree (σ k) : ℝ) / m = (H.degree (σ k) : ℝ) / (d : ℝ) := by
    rw [hm]
    field_simp
  have e'' : (1 / m ^ 2) * (p * ∑ h, (∑ i, Bm H σ i h * Bm H σ i k) * xi p R h)
      = (1 / (d : ℝ)) * (∑ h, (∑ i, Bm H σ i h * Bm H σ i k) * xi p R h) / m := by
    rw [hm]
    field_simp
  have e''' : ((d : ℝ) - (H.degree (σ k) : ℝ)) / (d : ℝ) = 1 - (H.degree (σ k) : ℝ) / (d : ℝ) := by
    field_simp
  have e4 : (1 / m ^ 2) * (p * ∑ i, eta R i * Bm H σ i k * δ i)
      = p / m ^ 2 * ∑ i, eta R i * Bm H σ i k * δ i := by ring
  rw [e''']
  linear_combination e' - e'' + e4

/-! ### Bounds for the error terms -/

lemma sum_eta_Bm (R : Finset W) (k : W) :
    ∑ i, eta R i * Bm H σ i k = Zk H σ p k R + p * (H.degree (σ k) : ℝ) := by
  unfold Zk
  rw [← sum_Bm_col H σ k, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [eta_eq_xi_add p]; ring

variable {H σ p d}

lemma E3_bounds (hσ : ∀ v, H.Adj v (σ v)) (hp : 0 < p) (hd : 0 < d) (R : Finset W) (k : W) :
    0 ≤ ∑ i, eta R i * Bm H σ i k
          * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ))
              + ((revealS H σ R i : ℝ) - p * (d : ℝ)) / (p * (d : ℝ)) ^ 2)
      ∧ ∑ i, eta R i * Bm H σ i k
          * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ))
              + ((revealS H σ R i : ℝ) - p * (d : ℝ)) / (p * (d : ℝ)) ^ 2)
        ≤ ∑ i, Bm H σ i k * rr H σ p d R i := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < p * (d : ℝ) := mul_pos hp hd'
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i ∈ R
    · exact mul_nonneg (mul_nonneg (eta_nonneg R i) (Bm_nonneg H σ i k))
        (rho_bounds (one_le_revealS H hσ hi) hm).1
    · rw [eta_of_notMem hi, zero_mul, zero_mul]
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ R
    · rw [eta_of_mem hi, one_mul]
      exact mul_le_mul_of_nonneg_left (rho_bounds (one_le_revealS H hσ hi) hm).2
        (Bm_nonneg H σ i k)
    · rw [eta_of_notMem hi, zero_mul, zero_mul]
      exact mul_nonneg (Bm_nonneg H σ i k) (rr_nonneg H σ d hp.le R i)

lemma z_pow_four_le (hσ : ∀ v, H.Adj v (σ v)) (hp : 0 < p) (hd : 0 < d)
    (hdeg : ∀ v, H.degree v ≤ d) (R : Finset W) (k : W) :
    (∑ i, Bm H σ i k * (eta R i * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ))))) ^ 4
      ≤ (d : ℝ) ^ 3 * ∑ i, Bm H σ i k * q4 H σ p d R i := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < p * (d : ℝ) := mul_pos hp hd'
  have h1 := wsum_pow_four_le Finset.univ (fun i => Bm H σ i k)
    (fun i => eta R i * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ))))
    (fun i _ => Bm_nonneg H σ i k)
  refine h1.trans ?_
  have h2 : (∑ i, Bm H σ i k) ^ 3 ≤ (d : ℝ) ^ 3 := by
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => Bm_nonneg H σ i k)
    rw [sum_Bm_col]
    exact_mod_cast hdeg (σ k)
  have h3 : ∑ i, Bm H σ i k * (eta R i * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ)))) ^ 4
      ≤ ∑ i, Bm H σ i k * q4 H σ p d R i := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Bm_nonneg H σ i k)
    by_cases hi : i ∈ R
    · rw [eta_of_mem hi, one_mul]
      exact inv_sub_pow_four_le (one_le_revealS H hσ hi) hm
    · rw [eta_of_notMem hi, zero_mul]
      have := q4_nonneg H σ p d R i
      simpa using this
  exact mul_le_mul h2 h3
    (Finset.sum_nonneg fun i _ => mul_nonneg (Bm_nonneg H σ i k) (by positivity)) (by positivity)

lemma Qfull_eq (R : Finset W) (k : W) :
    ∑ i, ∑ h, Bm H σ i k * Bm H σ i h * (xi p R i * xi p R h)
      = Qp H σ p k R + ∑ i, Bm H σ i k * Bm H σ i i * xi p R i ^ 2 := by
  unfold Qp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ h, Bm H σ i k * Bm H σ i h * (xi p R i * xi p R h)
      = aQ H σ k i h * (xi p R i * xi p R h)
        + (if i = h then Bm H σ i k * Bm H σ i i * xi p R i ^ 2 else 0) := by
    intro h
    unfold aQ
    split_ifs with e
    · subst e
      ring
    · ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- **The pointwise form of (D.4)–(D.5)**: for every set `R` of retained rows and every `k`,
`(1 - T_{σ k})² / (1 + T_{σ k}) ≥ L'_k² / (16 m²) - Err_k`. -/
theorem pointwise (hσ : ∀ v, H.Adj v (σ v)) {C : ℕ}
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (hd : 0 < d) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (R : Finset W) (k : W) :
    Lp H σ p d k R ^ 2 / (16 * (p * (d : ℝ)) ^ 2) - Err H σ p d C k R
      ≤ (1 - revealT H σ R (σ k)) ^ 2 / (1 + revealT H σ R (σ k)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdegU : ∀ v, H.degree v ≤ d := fun v => (hdeg v).2
  have hδ : ∀ v, 0 ≤ (d : ℝ) - (H.degree v : ℝ) ∧ (d : ℝ) - (H.degree v : ℝ) ≤ (C : ℝ) := by
    intro v
    have h1 : (H.degree v : ℝ) ≤ d := by exact_mod_cast (hdeg v).2
    have h2 : (d : ℝ) ≤ (H.degree v : ℝ) + C := by exact_mod_cast (hdeg v).1
    constructor <;> linarith
  have hcol : ∑ i, Bm H σ i k ≤ (d : ℝ) := by
    rw [sum_Bm_col]
    exact_mod_cast hdegU (σ k)
  have hcol0 : 0 ≤ ∑ i, Bm H σ i k := Finset.sum_nonneg fun i _ => Bm_nonneg H σ i k
  unfold Err
  have hdec := T_decomp H σ hp0.ne' hd.ne' R k
  have hE3 := E3_bounds hσ hp0 hd R k
  have hz := z_pow_four_le hσ hp0 hd hdegU R k
  have hT0 : 0 ≤ revealT H σ R (σ k) := by
    rw [revealT_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (eta_nonneg R i)
      (mul_nonneg (Bm_nonneg H σ i k) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  -- the second decomposition, for the fourth power
  have hdec2 : revealT H σ R (σ k) - 1
      = ∑ i, Bm H σ i k * (eta R i * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ))))
        + Zk H σ p k R / (p * (d : ℝ)) + -(((d : ℝ) - (H.degree (σ k) : ℝ)) / (d : ℝ)) := by
    have h1 := sum_eta_Bm H σ p R k
    have h2 : revealT H σ R (σ k)
        = ∑ i, Bm H σ i k * (eta R i * (((revealS H σ R i : ℝ))⁻¹ - 1 / (p * (d : ℝ))))
          + 1 / (p * (d : ℝ)) * ∑ i, eta R i * Bm H σ i k := by
      rw [revealT_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h1]
    field_simp
    ring
  have hQ := Qfull_eq (H := H) (σ := σ) (p := p) R k
  have hDk0 : 0 ≤ ∑ i, Bm H σ i k * Bm H σ i i * xi p R i ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Bm_nonneg H σ i k) (Bm_nonneg H σ i i)) (sq_nonneg _)
  have hDk1 : ∑ i, Bm H σ i k * Bm H σ i i * xi p R i ^ 2 ≤ (d : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hcol
    have a1 := Bm_nonneg H σ i k
    have a2 := Bm_le_one H σ i i
    have a3 := Bm_nonneg H σ i i
    have a4 := xi_sq_le_one hp0.le hp1 R i
    have a5 := sq_nonneg (xi p R i)
    calc Bm H σ i k * Bm H σ i i * xi p R i ^ 2 ≤ Bm H σ i k * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 a1) a4 a5 (by linarith)
      _ = Bm H σ i k := by ring
  have hL : ∑ h, cK H σ d k h * xi p R h = cK H σ d k k * xi p R k + Lp H σ p d k R := by
    unfold Lp
    rw [Finset.add_sum_erase Finset.univ (fun h => cK H σ d k h * xi p R h) (Finset.mem_univ k)]
  have ha : |cK H σ d k k * xi p R k| ≤ 1 := by
    rw [abs_mul]
    calc |cK H σ d k k| * |xi p R k| ≤ 1 * 1 :=
          mul_le_mul (abs_cK_le H σ hd hdegU k k) (abs_xi_le_one hp0.le hp1 R k)
            (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have he2 : 0 ≤ ∑ i, eta R i * Bm H σ i k * ((d : ℝ) - (H.degree i : ℝ))
      ∧ ∑ i, eta R i * Bm H σ i k * ((d : ℝ) - (H.degree i : ℝ)) ≤ (C : ℝ) * (d : ℝ) := by
    constructor
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (eta_nonneg R i) (Bm_nonneg H σ i k)) (hδ i).1
    · calc ∑ i, eta R i * Bm H σ i k * ((d : ℝ) - (H.degree i : ℝ))
          ≤ ∑ i, Bm H σ i k * (C : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have a1 := Bm_nonneg H σ i k
            have a2 := eta_le_one R i
            have a3 := eta_nonneg R i
            calc eta R i * Bm H σ i k * ((d : ℝ) - (H.degree i : ℝ))
                ≤ 1 * Bm H σ i k * (C : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right a2 a1) (hδ i).2 (hδ i).1 (by linarith)
              _ = Bm H σ i k * (C : ℝ) := by ring
        _ = (∑ i, Bm H σ i k) * (C : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (d : ℝ) * (C : ℝ) := mul_le_mul_of_nonneg_right hcol (Nat.cast_nonneg _)
        _ = (C : ℝ) * (d : ℝ) := mul_comm _ _
  have hSR := wsum_sq_le Finset.univ (fun i => Bm H σ i k) (fun i => rr H σ p d R i)
    (fun i _ => Bm_nonneg H σ i k)
  have hSR0 : 0 ≤ ∑ i, Bm H σ i k * rr H σ p d R i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Bm_nonneg H σ i k) (sq_nonneg _)
  -- abbreviations
  set m : ℝ := p * (d : ℝ) with hm
  have hm0 : 0 < m := mul_pos hp0 hd'
  set T := revealT H σ R (σ k) with hT
  set Lfull := ∑ h, cK H σ d k h * xi p R h with hLfull
  set Qfull := ∑ i, ∑ h, Bm H σ i k * Bm H σ i h * (xi p R i * xi p R h) with hQfull
  set e1 := ((d : ℝ) - (H.degree (σ k) : ℝ)) / (d : ℝ) with he1
  set S2 := ∑ i, eta R i * Bm H σ i k * ((d : ℝ) - (H.degree i : ℝ)) with hS2
  set E3 := ∑ i, eta R i * Bm H σ i k
          * (((revealS H σ R i : ℝ))⁻¹ - 1 / m + ((revealS H σ R i : ℝ) - m) / m ^ 2) with hE3def
  set z := ∑ i, Bm H σ i k * (eta R i * (((revealS H σ R i : ℝ))⁻¹ - 1 / m)) with hzdef
  set SR := ∑ i, Bm H σ i k * rr H σ p d R i with hSRdef
  set SR2 := ∑ i, Bm H σ i k * rr H σ p d R i ^ 2 with hSR2def
  set SQ4 := ∑ i, Bm H σ i k * q4 H σ p d R i with hSQ4def
  set Dk := ∑ i, Bm H σ i k * Bm H σ i i * xi p R i ^ 2 with hDkdef
  set a := cK H σ d k k * xi p R k with hadef
  set L := Lp H σ p d k R with hLdef
  set Q := Qp H σ p k R with hQdef
  set Z := Zk H σ p k R with hZdef
  -- the scalar inequality
  have hf : (T - 1) ^ 2 / 4 - (T - 1) ^ 4 / 16 ≤ (1 - T) ^ 2 / (1 + T) := by
    have := scalar_main (x := T - 1) (by linarith)
    have e : (1 - T) ^ 2 / (1 + T) = (T - 1) ^ 2 / (2 + (T - 1)) := by
      congr 1 <;> ring
    rw [e]
    exact this
  -- bounds for the pieces
  have b1 : 0 ≤ e1 ∧ e1 ≤ (C : ℝ) / (d : ℝ) := by
    rw [he1]
    exact ⟨div_nonneg (hδ _).1 hd'.le, div_le_div_of_nonneg_right (hδ _).2 hd'.le⟩
  have b1sq : e1 ^ 2 ≤ (C : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ b1.1 b1.2 2
  have b1four : e1 ^ 4 ≤ (C : ℝ) ^ 4 / (d : ℝ) ^ 4 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ b1.1 b1.2 4
  have b2 : 0 ≤ p / m ^ 2 * S2 ∧ p / m ^ 2 * S2 ≤ (C : ℝ) / m := by
    constructor
    · exact mul_nonneg (div_nonneg hp0.le (sq_nonneg _)) he2.1
    · calc p / m ^ 2 * S2 ≤ p / m ^ 2 * ((C : ℝ) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left he2.2 (div_nonneg hp0.le (sq_nonneg _))
        _ = (C : ℝ) / m := by
            rw [hm]
            field_simp
  have b2sq : (p / m ^ 2 * S2) ^ 2 ≤ (C : ℝ) ^ 2 / m ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ b2.1 b2.2 2
  have b3sq : E3 ^ 2 ≤ (d : ℝ) * SR2 := by
    calc E3 ^ 2 ≤ SR ^ 2 := pow_le_pow_left₀ hE3.1 hE3.2 2
      _ ≤ (∑ i, Bm H σ i k) * SR2 := hSR
      _ ≤ (d : ℝ) * SR2 := mul_le_mul_of_nonneg_right hcol hSR0
  have bq : (Qfull / m ^ 2) ^ 2 ≤ (2 * (d : ℝ) ^ 2 + 2 * Q ^ 2) / m ^ 4 := by
    have e : (Qfull / m ^ 2) ^ 2 = Qfull ^ 2 / m ^ 4 := by
      rw [div_pow]
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hQ]
    exact add_sq_le_two Q Dk _ hDk0 hDk1
  have bL : L ^ 2 / 2 - 1 ≤ Lfull ^ 2 := by
    rw [hL]
    have : a ^ 2 ≤ 1 := by
      have := sq_le_of_abs_le ha
      simpa using this
    exact half_sq_sub_one_le a L this
  have bG : 8 * (L ^ 2 / (16 * m ^ 2)) - 8 * (1 / (8 * m ^ 2)) ≤ (Lfull / m) ^ 2 := by
    have e : 8 * (L ^ 2 / (16 * m ^ 2)) - 8 * (1 / (8 * m ^ 2)) = (L ^ 2 / 2 - 1) / m ^ 2 := by
      field_simp
      ring
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right bL (by positivity)
  -- squares and fourth powers of `T - 1`
  have hC := add_four_sq_le (-(Qfull / m ^ 2)) (-e1) (p / m ^ 2 * S2) E3
  have hA : (Lfull / m) ^ 2 / 2
      - (-(Qfull / m ^ 2) + -e1 + p / m ^ 2 * S2 + E3) ^ 2 ≤ (T - 1) ^ 2 := by
    have e : T - 1 = Lfull / m + (-(Qfull / m ^ 2) + -e1 + p / m ^ 2 * S2 + E3) := by
      rw [hdec]
      ring
    rw [e]
    exact half_sq_sub_sq_le _ _
  have hF := add_three_pow_four_le z (Z / m) (-e1)
  rw [← hdec2] at hF
  have hZ4 : (Z / m) ^ 4 = Z ^ 4 / m ^ 4 := div_pow _ _ _
  have e1neg2 : (-e1) ^ 2 = e1 ^ 2 := by ring
  have e1neg4 : (-e1) ^ 4 = e1 ^ 4 := by ring
  have qneg2 : (-(Qfull / m ^ 2)) ^ 2 = (Qfull / m ^ 2) ^ 2 := by ring
  rw [e1neg2, qneg2] at hC
  rw [e1neg4, hZ4] at hF
  linarith

end Graph

end Column

end Fixed

end UpperMatching
