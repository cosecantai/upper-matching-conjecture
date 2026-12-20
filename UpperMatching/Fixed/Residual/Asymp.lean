import UpperMatching.Fixed.Residual.Exact

/-!
# Residual counts (Lemma 5.7): the asymptotic estimate of Lemma 5.7(ii), arithmetic part

For pair sizes `a p, b p = d + O(1)` and `n = dr - L - h` with `∑_p (a p + b p) = 2n + 2L`:

* `lf_sub_lf`: `log m! - log n! = (m - n) log d + O(B²/d)` for `m, n ∈ [d - B, d + B]`
  (the factorial ratios `w!/d!` of the proof of Lemma 5.7(ii));
* `term_bound`: one term `∏_p C(a_p, j_p) C(b_p, j_p) j_p!` of the exact count, times
  `d^h / Z`, is the vacancy weight `∏_X 1 / k_X!` up to a factor `1 + O(1/d)`;
* `tcoef_eq_sum_vw`: `tcoef` is the sum of the vacancy weights;
* `asymp_core`: `|d^h (∑_j ∏_p ⋯) / Z - tcoef r L (a - b)| ≤ 16 r B² (2r)^{2L} / d`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Residual

/-! ### Logarithms of factorials -/

lemma abs_log_le {x : ℝ} (hx : 1 / 2 ≤ x) : |Real.log x| ≤ 2 * |x - 1| := by
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hx0
  have h2 := Real.one_sub_inv_le_log_of_pos hx0
  have hinv : x⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hx0]
    linarith
  have hinv0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have h3 : 1 - x⁻¹ = x⁻¹ * (x - 1) := by
    field_simp
  have h4 : |x⁻¹ * (x - 1)| ≤ 2 * |x - 1| := by
    rw [abs_mul, abs_of_pos hinv0]
    exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := (abs_le.mp h4).1
    linarith
  · have := le_abs_self (x - 1)
    have := abs_nonneg (x - 1)
    linarith

lemma abs_log_sub_log_le {B d i : ℕ} (hB : 2 * B ≤ d) (hd : 1 ≤ d) (h1 : d ≤ i + B)
    (h2 : i ≤ d + B) :
    |Real.log (i : ℝ) - Real.log (d : ℝ)| ≤ 2 * (B : ℝ) / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : 1 ≤ i := by omega
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  rw [← Real.log_div hi0.ne' hd0.ne']
  have hhalf : (1 : ℝ) / 2 ≤ (i : ℝ) / d := by
    rw [le_div_iff₀ hd0]
    have : (d : ℝ) ≤ 2 * i := by exact_mod_cast (show d ≤ 2 * i by omega)
    linarith
  refine (abs_log_le hhalf).trans ?_
  have h3 : (i : ℝ) / d - 1 = ((i : ℝ) - d) / d := by
    field_simp
  have h4 : |(i : ℝ) - d| ≤ B := by
    rw [abs_le]
    have h5 : (d : ℝ) ≤ i + B := by exact_mod_cast h1
    have h6 : (i : ℝ) ≤ d + B := by exact_mod_cast h2
    constructor <;> linarith
  rw [h3, abs_div, abs_of_pos hd0, mul_div_assoc]
  gcongr

/-- `log m!`. -/
noncomputable def lf (m : ℕ) : ℝ := Real.log (m.factorial : ℝ)

lemma exp_lf (m : ℕ) : Real.exp (lf m) = (m.factorial : ℝ) :=
  Real.exp_log (by positivity)

lemma lf_succ (m : ℕ) : lf (m + 1) = lf m + Real.log ((m + 1 : ℕ) : ℝ) := by
  unfold lf
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]

lemma lf_add_sub {B d n : ℕ} (hB : 2 * B ≤ d) (hd : 1 ≤ d) (hn : d ≤ n + B) :
    ∀ t : ℕ, n + t ≤ d + B →
      |lf (n + t) - lf n - (t : ℝ) * Real.log (d : ℝ)| ≤ (t : ℝ) * (2 * (B : ℝ) / (d : ℝ)) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := abs_log_sub_log_le (i := n + t + 1) hB hd (by omega) (by omega)
    rw [← add_assoc, lf_succ]
    have h3 : lf (n + t) + Real.log ((n + t + 1 : ℕ) : ℝ) - lf n
        - ((t + 1 : ℕ) : ℝ) * Real.log (d : ℝ)
        = (lf (n + t) - lf n - (t : ℝ) * Real.log (d : ℝ))
          + (Real.log ((n + t + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) := by
      push_cast
      ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ (t : ℝ) * (2 * (B : ℝ) / (d : ℝ)) + 2 * (B : ℝ) / (d : ℝ) := add_le_add h1 h2
      _ = ((t + 1 : ℕ) : ℝ) * (2 * (B : ℝ) / (d : ℝ)) := by
          push_cast
          ring

/-- `log m! - log n! = (m - n) log d + O(B²/d)` for `m, n ∈ [d - B, d + B]`. -/
lemma lf_sub_lf {B d m n : ℕ} (hB : 2 * B ≤ d) (hd : 1 ≤ d) (hm1 : d ≤ m + B)
    (hm2 : m ≤ d + B) (hn1 : d ≤ n + B) (hn2 : n ≤ d + B) :
    |lf m - lf n - ((m : ℝ) - (n : ℝ)) * Real.log (d : ℝ)| ≤ 4 * (B : ℝ) ^ 2 / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hstep : ∀ (t : ℕ), t ≤ 2 * B →
      (t : ℝ) * (2 * (B : ℝ) / (d : ℝ)) ≤ 4 * (B : ℝ) ^ 2 / (d : ℝ) := by
    intro t ht
    have ht' : (t : ℝ) ≤ 2 * B := by exact_mod_cast ht
    have h0 : (0 : ℝ) ≤ 2 * (B : ℝ) / (d : ℝ) := by positivity
    calc (t : ℝ) * (2 * (B : ℝ) / (d : ℝ)) ≤ (2 * B) * (2 * (B : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right ht' h0
      _ = 4 * (B : ℝ) ^ 2 / (d : ℝ) := by ring
  rcases le_total n m with hnm | hmn
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have h1 := lf_add_sub hB hd hn1 t hm2
    have h2 : ((n + t : ℕ) : ℝ) - (n : ℝ) = (t : ℝ) := by push_cast; ring
    rw [h2]
    exact h1.trans (hstep t (by omega))
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h1 := lf_add_sub hB hd hm1 t hn2
    have h2 : lf m - lf (m + t) - ((m : ℝ) - ((m + t : ℕ) : ℝ)) * Real.log (d : ℝ)
        = -(lf (m + t) - lf m - (t : ℝ) * Real.log (d : ℝ)) := by
      push_cast
      ring
    rw [h2, abs_neg]
    exact h1.trans (hstep t (by omega))

/-! ### One term of the exact count -/

section Terms

variable {r : ℕ}

/-- One term of the exact count: `∏_p C(a_p, j_p) C(b_p, j_p) j_p!`. -/
noncomputable def ew (a b j : Fin r → ℕ) : ℝ :=
  ∏ p, (((a p).choose (j p) : ℝ) * ((b p).choose (j p) : ℝ) * ((j p).factorial : ℝ))

/-- The vacancy weight `∏_p 1 / ((a_p - j_p)! (b_p - j_p)!)`. -/
noncomputable def vw (a b j : Fin r → ℕ) : ℝ :=
  if ∀ p, j p ≤ a p ∧ j p ≤ b p then
    ∏ p, ((((a p - j p).factorial : ℝ))⁻¹ * (((b p - j p).factorial : ℝ))⁻¹)
  else 0

lemma vw_nonneg (a b j : Fin r → ℕ) : 0 ≤ vw a b j := by
  unfold vw
  split_ifs
  · exact Finset.prod_nonneg fun p _ => by positivity
  · exact le_rfl

lemma ew_eq_zero {a b j : Fin r → ℕ} (h : ∃ p, a p < j p ∨ b p < j p) : ew a b j = 0 := by
  obtain ⟨p, hp⟩ := h
  unfold ew
  refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
  rcases hp with hp | hp
  · rw [Nat.choose_eq_zero_of_lt hp]
    simp
  · rw [Nat.choose_eq_zero_of_lt hp]
    simp

lemma vw_eq_zero {a b j : Fin r → ℕ} (h : ∃ p, a p < j p ∨ b p < j p) : vw a b j = 0 := by
  obtain ⟨p, hp⟩ := h
  have hne : ¬ ∀ p, j p ≤ a p ∧ j p ≤ b p := by
    intro hall
    have := hall p
    omega
  unfold vw
  simp only [hne, ↓reduceIte]

lemma vw_of_le {a b j : Fin r → ℕ} (hle : ∀ p, j p ≤ a p ∧ j p ≤ b p) :
    vw a b j = ∏ p, ((((a p - j p).factorial : ℝ))⁻¹ * (((b p - j p).factorial : ℝ))⁻¹) := by
  unfold vw
  simp only [hle, and_self, implies_true, ↓reduceIte]

lemma ew_eq {a b j : Fin r → ℕ} (hle : ∀ p, j p ≤ a p ∧ j p ≤ b p) :
    ew a b j = vw a b j * Real.exp (∑ p, (lf (a p) + lf (b p) - lf (j p))) := by
  rw [vw_of_le hle]
  unfold ew
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Real.exp_sub, Real.exp_add, exp_lf, exp_lf, exp_lf, Nat.cast_choose ℝ (hle p).1,
    Nat.cast_choose ℝ (hle p).2]
  have h1 : ((j p).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((a p - j p).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((b p - j p).factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma pow_div_normZ {d : ℕ} (hd : 1 ≤ d) (r L h : ℕ) :
    (d : ℝ) ^ h / normZ d r L
      = Real.exp ((h : ℝ) * Real.log (d : ℝ) - (r : ℝ) * lf d - (L : ℝ) * Real.log (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hd0, exp_lf, normZ, div_div]

/-- One term, times `d^h / Z`, is the vacancy weight up to a factor `1 + O(1/d)`. -/
lemma term_bound (L h d n B : ℕ) (a b j : Fin r → ℕ) (hd : 1 ≤ d) (hB : 2 * B ≤ d)
    (hBd : 8 * r * B ^ 2 ≤ d) (hdr : d * r = n + L + h)
    (hs : ∑ p, a p + ∑ p, b p = 2 * n + 2 * L) (hj : ∑ p, j p = n)
    (hle : ∀ p, j p ≤ a p ∧ j p ≤ b p)
    (haB : ∀ p, d ≤ a p + B ∧ a p ≤ d + B) (hbB : ∀ p, d ≤ b p + B ∧ b p ≤ d + B)
    (hjB : ∀ p, d ≤ j p + B ∧ j p ≤ d + B) :
    |(d : ℝ) ^ h * ew a b j / normZ d r L - vw a b j|
      ≤ (16 * (r : ℝ) * (B : ℝ) ^ 2 / (d : ℝ)) * vw a b j := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set E : ℝ := ((h : ℝ) * Real.log (d : ℝ) - (r : ℝ) * lf d - (L : ℝ) * Real.log (d : ℝ))
    + ∑ p, (lf (a p) + lf (b p) - lf (j p)) with hE
  have key : (d : ℝ) ^ h * ew a b j / normZ d r L = vw a b j * Real.exp E := by
    rw [hE, Real.exp_add, ← pow_div_normZ hd, ew_eq hle]
    ring
  -- the exponent
  have hsum : ∑ p, ((a p : ℝ) - (j p : ℝ) + ((b p : ℝ) - (d : ℝ))) = (L : ℝ) - (h : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ p, (a p : ℝ)) + ∑ p, (b p : ℝ) = 2 * (n : ℝ) + 2 * (L : ℝ) := by
      exact_mod_cast hs
    have h2 : ∑ p, (j p : ℝ) = (n : ℝ) := by exact_mod_cast hj
    have h3 : (d : ℝ) * (r : ℝ) = (n : ℝ) + L + h := by exact_mod_cast hdr
    linarith
  have hEsum : E = ∑ p, ((lf (a p) - lf (j p) - ((a p : ℝ) - (j p : ℝ)) * Real.log (d : ℝ))
      + (lf (b p) - lf d - ((b p : ℝ) - (d : ℝ)) * Real.log (d : ℝ))) := by
    have h1 : ∑ p, ((lf (a p) - lf (j p) - ((a p : ℝ) - (j p : ℝ)) * Real.log (d : ℝ))
        + (lf (b p) - lf d - ((b p : ℝ) - (d : ℝ)) * Real.log (d : ℝ)))
        = ∑ p, ((lf (a p) + lf (b p) - lf (j p)) - lf d
            - ((a p : ℝ) - (j p : ℝ) + ((b p : ℝ) - (d : ℝ))) * Real.log (d : ℝ)) :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hE]
    ring
  have hEabs : |E| ≤ 8 * (r : ℝ) * (B : ℝ) ^ 2 / (d : ℝ) := by
    rw [hEsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin r)),
        |(lf (a p) - lf (j p) - ((a p : ℝ) - (j p : ℝ)) * Real.log (d : ℝ))
          + (lf (b p) - lf d - ((b p : ℝ) - (d : ℝ)) * Real.log (d : ℝ))|
          ≤ 8 * (B : ℝ) ^ 2 / (d : ℝ) := by
      intro p _
      have h1 := lf_sub_lf hB hd (haB p).1 (haB p).2 (hjB p).1 (hjB p).2
      have h2 := lf_sub_lf (m := b p) (n := d) hB hd (hbB p).1 (hbB p).2 (by omega) (by omega)
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ 4 * (B : ℝ) ^ 2 / (d : ℝ) + 4 * (B : ℝ) ^ 2 / (d : ℝ) := add_le_add h1 h2
        _ = 8 * (B : ℝ) ^ 2 / (d : ℝ) := by ring
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hE1 : |E| ≤ 1 := by
    refine hEabs.trans ?_
    rw [div_le_one hd0]
    exact_mod_cast hBd
  have hexp := Real.abs_exp_sub_one_le hE1
  rw [key]
  have h1 : vw a b j * Real.exp E - vw a b j = vw a b j * (Real.exp E - 1) := by ring
  rw [h1, abs_mul, abs_of_nonneg (vw_nonneg a b j), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (vw_nonneg a b j)
  calc |Real.exp E - 1| ≤ 2 * |E| := hexp
    _ ≤ 2 * (8 * (r : ℝ) * (B : ℝ) ^ 2 / (d : ℝ)) := by gcongr
    _ = _ := by ring

/-- `tcoef` is the sum of the vacancy weights. -/
lemma tcoef_eq_sum_vw (n L : ℕ) (a b : Fin r → ℕ)
    (hs : ∑ p, a p + ∑ p, b p = 2 * n + 2 * L) (ha : ∀ p, 2 * L ≤ a p) :
    tcoef r L (fun p => (a p : ℤ) - (b p : ℤ))
      = ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n, vw a b j := by
  rw [tcoef_eq_sum, sum_reindex r n L a b hs ha (vw a b) (fun j hj => vw_eq_zero hj)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_piAntidiag] at hk
  by_cases hP : ∀ p, (k (p, true) : ℤ) - (k (p, false) : ℤ) = (a p : ℤ) - (b p : ℤ)
  · simp only [hP, implies_true, ↓reduceIte]
    have hk_le : ∀ p, k (p, true) ≤ a p := fun p =>
      (hk.1 ▸ Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (p, true))).trans (ha p)
    have hle : ∀ p, a p - k (p, true) ≤ a p ∧ a p - k (p, true) ≤ b p := by
      intro p
      have h1 := hk_le p
      have h2 := hP p
      omega
    rw [vw_of_le hle,
      Fintype.prod_prod_type (fun X : Fin r × Bool => (((k X).factorial : ℝ))⁻¹)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have h1 := hk_le p
    have h2 := hP p
    rw [Fintype.prod_bool, show a p - (a p - k (p, true)) = k (p, true) by omega,
      show b p - (a p - k (p, true)) = k (p, false) by omega]
  · simp only [hP, ↓reduceIte]

lemma tcoef_le (L : ℕ) (w : Fin r → ℤ) : tcoef r L w ≤ ((2 * r : ℕ) : ℝ) ^ (2 * L) := by
  unfold tcoef
  have h1 : ((Finset.univ.filter fun f : Fin (2 * L) → Fin r × Bool =>
      ∑ i, charge (f i) = w).card : ℝ) ≤ ((2 * r : ℕ) : ℝ) ^ (2 * L) := by
    have h2 : (Finset.univ.filter fun f : Fin (2 * L) → Fin r × Bool =>
        ∑ i, charge (f i) = w).card ≤ (2 * r) ^ (2 * L) := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp [mul_comm]
    exact_mod_cast h2
  have h3 : (1 : ℝ) ≤ ((2 * L).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  calc _ ≤ ((Finset.univ.filter fun f : Fin (2 * L) → Fin r × Bool =>
        ∑ i, charge (f i) = w).card : ℝ) := div_le_self (Nat.cast_nonneg _) h3
    _ ≤ _ := h1

/-- **Lemma 5.7(ii), arithmetic core.** -/
theorem asymp_core (L h d n B : ℕ) (a b : Fin r → ℕ) (hd : 1 ≤ d) (hB : 2 * B ≤ d)
    (hBd : 8 * r * B ^ 2 ≤ d) (hdr : d * r = n + L + h)
    (hs : ∑ p, a p + ∑ p, b p = 2 * n + 2 * L)
    (haB : ∀ p, d + 2 * L ≤ a p + B ∧ a p ≤ d + B) (hbB : ∀ p, d ≤ b p + B ∧ b p ≤ d + B)
    (ha : ∀ p, 2 * L ≤ a p) :
    |(d : ℝ) ^ h * (∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n, ew a b j)
          / normZ d r L - tcoef r L (fun p => (a p : ℤ) - (b p : ℤ))|
      ≤ 16 * (r : ℝ) * (B : ℝ) ^ 2 * ((2 * r : ℕ) : ℝ) ^ (2 * L) / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have htc := tcoef_eq_sum_vw n L a b hs ha
  have hterm : ∀ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n,
      |(d : ℝ) ^ h * ew a b j / normZ d r L - vw a b j|
        ≤ (16 * (r : ℝ) * (B : ℝ) ^ 2 / (d : ℝ)) * vw a b j := by
    intro j hj
    rw [Finset.mem_piAntidiag] at hj
    by_cases hle : ∀ p, j p ≤ a p ∧ j p ≤ b p
    · -- the vacancies of one class are at most `2L`
      have hvac : ∑ p, (a p - j p) + ∑ p, (b p - j p) + 2 * ∑ p, j p
          = ∑ p, a p + ∑ p, b p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by
          have := hle p
          omega
      rw [hj.1, hs] at hvac
      have hjB : ∀ p, d ≤ j p + B ∧ j p ≤ d + B := by
        intro p
        have h1 : a p - j p ≤ ∑ q, (a q - j q) :=
          Finset.single_le_sum (f := fun q => a q - j q) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ p)
        have h2 := haB p
        have h3 := hle p
        omega
      exact term_bound L h d n B a b j hd hB hBd hdr hs hj.1 hle
        (fun p => ⟨by have := haB p; omega, (haB p).2⟩) hbB hjB
    · have hex : ∃ p, a p < j p ∨ b p < j p := by
        by_contra hcon
        refine hle fun p => ?_
        by_contra hp
        exact hcon ⟨p, by omega⟩
      rw [ew_eq_zero hex, vw_eq_zero hex]
      simp
  have hsplit : (d : ℝ) ^ h * (∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n,
        ew a b j) / normZ d r L - tcoef r L (fun p => (a p : ℤ) - (b p : ℤ))
      = ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n,
          ((d : ℝ) ^ h * ew a b j / normZ d r L - vw a b j) := by
    rw [htc, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, ← htc]
  have h1 := tcoef_le L (fun p => (a p : ℤ) - (b p : ℤ))
  calc (16 * (r : ℝ) * (B : ℝ) ^ 2 / (d : ℝ)) * tcoef r L (fun p => (a p : ℤ) - (b p : ℤ))
      ≤ (16 * (r : ℝ) * (B : ℝ) ^ 2 / (d : ℝ)) * ((2 * r : ℕ) : ℝ) ^ (2 * L) := by gcongr
    _ = _ := by ring

end Terms

end Residual

end Fixed

end UpperMatching
