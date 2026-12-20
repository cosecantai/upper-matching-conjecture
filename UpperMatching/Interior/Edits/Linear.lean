import UpperMatching.Interior.Edits.Block
import UpperMatching.Interior.Bernoulli

/-!
# Lemma 4.9, steps 3 and 4: the terms with one changed edge

`proof.md`, lines 493–513, equations (C.14) and (C.15).

Write `b = ∏_{i < d} (1 + λ_i z)` for the block polynomial, `b_i` for the product without the
factor `i`, and `b_{ik}` for the product without the factors `i ≠ k`.  With `K_{a,b}` the
matching polynomial of the complete bipartite graph:

* `theta_kPoly_left`, `theta_kPoly_right`: `a K_{a-1,b} = (a - z d/dz) K_{a,b}` and the same on
  the other side;
* `theta_lin`: `(|s| - z d/dz) ∏_{j ∈ s} (1 + λ_j z) = ∑_{i ∈ s} ∏_{j ∈ s - i} (1 + λ_j z)`;
* `Q3_eq`: `d² (K_{d-1,d-1} b - K_{d-1,d}²) = z ∑_i λ_i b_i²`;
* `Q2_eq`: `d² (d-1) (K_{d-1,d-1} - K_{d-2,d}) = z ∑_{i ≠ k} λ_k b_{ik}`.

The two polynomials `L3 d r = z b^{r-2} (K_{d-1,d-1} b - K_{d-1,d}²)` and
`L2 d r = z b^{r-1} (K_{d-1,d-1} - K_{d-2,d})` are the contributions to `F_H - F_G` of an added
edge between two blocks, resp. inside one side of a block, paired with a removed edge.  By the
two identities they are combinations with positive coefficients of the polynomials (C.15),
`z² F_H(z) / ((1 + λ z)(1 + λ' z))`.

* `eval_L3`, `eval_L2`: equation (C.14), `L(x)/F_H(x) = x V / d²`, resp.
  `x (g q - V) / (d² (d - 1))`;
* `Dom`: a polynomial `P` with `P(x) ≥ 0` and `|P(x e^{it}) - P(x) φ(t)| ≤ P(x) β`; the property
  is stable under sums and positive multiples;
* `dom_component`: a polynomial (C.15) is dominated with
  `β = ((1 - p) + (1 - p')) |e^{it} - 1| · |φ_R(t)|`;
* `dom_L3`, `dom_L2`: the two contributions are dominated with
  `β = min(2, 2g) |e^{it} - 1| exp(-2 (V_H - 1/2) sin²(t/2))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical Real

namespace UpperMatching

namespace Edits

/-! ### The operator `n - z d/dz` -/

section Theta

variable {R : Type*} [CommRing R]

/-- `Θ_n P = n P - X P'`: it multiplies the coefficient of `X^j` by `n - j`. -/
noncomputable def theta (n : ℕ) (P : R[X]) : R[X] := C (n : R) * P - X * derivative P

lemma coeff_theta (n : ℕ) (P : R[X]) (j : ℕ) :
    (theta n P).coeff j = ((n : R) - j) * P.coeff j := by
  rw [theta, coeff_sub, coeff_C_mul]
  rcases j with _ | j
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma theta_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (P : R[X]) :
    (theta n P).map f = theta n (P.map f) := by
  simp [theta, Polynomial.derivative_map]

lemma theta_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → R[X]) :
    theta n (∑ i ∈ s, f i) = ∑ i ∈ s, theta n (f i) := by
  simp [theta, Finset.mul_sum, Finset.sum_sub_distrib, derivative_sum]

lemma theta_C_mul (n : ℕ) (c : R) (P : R[X]) : theta n (C c * P) = C c * theta n P := by
  simp only [theta, derivative_C_mul]
  ring

lemma theta_succ (n : ℕ) (P : R[X]) : theta (n + 1) P = P + theta n P := by
  simp only [theta, Nat.cast_add, Nat.cast_one, C_add, C_1]
  ring

end Theta

lemma sub_mul_choose (a j : ℕ) :
    ((a : ℚ) - j) * (a.choose j : ℚ) = a * ((a - 1).choose j : ℚ) := by
  rcases a with _ | a
  · rcases j with _ | j <;> simp
  · rw [Nat.add_sub_cancel]
    rcases le_or_gt j (a + 1) with hj | hj
    · have h := Nat.choose_mul_succ_eq a j
      have h' : (a.choose j : ℚ) * ((a : ℚ) + 1) = ((a + 1).choose j : ℚ) * ((a : ℚ) + 1 - j) := by
        have h2 : (((a + 1 - j : ℕ) : ℚ)) = (a : ℚ) + 1 - j := by
          rw [Nat.cast_sub hj]; push_cast; ring
        rw [← h2]
        exact_mod_cast h
      push_cast
      linear_combination -h'
    · rw [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- `(a - z d/dz) K_{a,b} = a K_{a-1,b}`. -/
lemma theta_kPoly_left (a b : ℕ) : theta a (kPoly a b) = C (a : ℚ) * kPoly (a - 1) b := by
  ext j
  rw [coeff_theta, coeff_C_mul, kPoly_coeff, kPoly_coeff]
  linear_combination ((b.choose j : ℚ) * (j.factorial : ℚ)) * sub_mul_choose a j

/-- `(b - z d/dz) K_{a,b} = b K_{a,b-1}`. -/
lemma theta_kPoly_right (a b : ℕ) : theta b (kPoly a b) = C (b : ℚ) * kPoly a (b - 1) := by
  rw [kPoly_comm a b, kPoly_comm a (b - 1)]
  exact theta_kPoly_left b a

lemma theta_kR_left (a b : ℕ) : theta a (kR a b) = C (a : ℝ) * kR (a - 1) b := by
  rw [kR, ← theta_map, theta_kPoly_left, Polynomial.map_mul, Polynomial.map_C, kR]
  simp

lemma theta_kR_right (a b : ℕ) : theta b (kR a b) = C (b : ℝ) * kR a (b - 1) := by
  rw [kR, ← theta_map, theta_kPoly_right, Polynomial.map_mul, Polynomial.map_C, kR]
  simp

/-! ### Products of linear factors -/

section Lin

variable {ι : Type*} [DecidableEq ι] (l : ι → ℝ)

/-- `∏_{j ∈ s} (1 + λ_j X)`. -/
noncomputable def lin (s : Finset ι) : ℝ[X] := ∏ j ∈ s, (1 + C (l j) * X)

lemma lin_erase {s : Finset ι} {i : ι} (hi : i ∈ s) :
    (1 + C (l i) * X) * lin l (s.erase i) = lin l s :=
  Finset.mul_prod_erase s (fun j => (1 + C (l j) * X : ℝ[X])) hi

/-- `(|s| - z d/dz) ∏_{j ∈ s} (1 + λ_j z) = ∑_{i ∈ s} ∏_{j ∈ s - i} (1 + λ_j z)`. -/
lemma theta_lin (s : Finset ι) : theta s.card (lin l s) = ∑ i ∈ s, lin l (s.erase i) := by
  have h1 : C ((s.card : ℕ) : ℝ) * lin l s
      = ∑ i ∈ s, (1 + C (l i) * X) * lin l (s.erase i) := by
    rw [Finset.sum_congr rfl (fun i hi => lin_erase l hi), Finset.sum_const, nsmul_eq_mul]
    simp
  rw [theta, h1, lin, derivative_prod_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lin, derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
    zero_mul, zero_add, mul_one]
  ring

end Lin

/-! ### The two identities behind (C.15) -/

section Identities

variable {d : ℕ} (l : Fin d → ℝ)

/-- The block polynomial without the factor `i`. -/
noncomputable def bi (i : Fin d) : ℝ[X] := lin l (Finset.univ.erase i)

/-- The block polynomial without the factors `i` and `k`. -/
noncomputable def bik (i k : Fin d) : ℝ[X] := lin l ((Finset.univ.erase i).erase k)

lemma lin_univ_eq (i : Fin d) : lin l Finset.univ = (1 + C (l i) * X) * bi l i :=
  (lin_erase l (Finset.mem_univ i)).symm

lemma bi_eq {i k : Fin d} (hk : k ∈ Finset.univ.erase i) :
    bi l i = (1 + C (l k) * X) * bik l i k :=
  (lin_erase l hk).symm

lemma bi_mul_bi {i k : Fin d} (hk : k ∈ Finset.univ.erase i) :
    bi l i * bi l k = lin l Finset.univ * bik l i k := by
  rw [bi_eq l hk, lin_univ_eq l k]
  ring

variable (hb : blockR d = lin l Finset.univ)

include hb

lemma I1 : C (d : ℝ) * kR (d - 1) d = ∑ i, bi l i := by
  rw [← theta_kR_left, kR_self, hb]
  have h := theta_lin l (Finset.univ : Finset (Fin d))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma I3 : C (d : ℝ) * (C ((d - 1 : ℕ) : ℝ) * kR (d - 2) d)
    = ∑ i, ∑ k ∈ Finset.univ.erase i, bik l i k := by
  have h1 : C ((d - 1 : ℕ) : ℝ) * kR (d - 2) d = theta (d - 1) (kR (d - 1) d) := by
    rw [theta_kR_left]
    rfl
  rw [h1, ← theta_C_mul, I1 l hb, theta_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := theta_lin l (Finset.univ.erase i)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma I2 : C (d : ℝ) * (C (d : ℝ) * kR (d - 1) (d - 1))
    = ∑ i, bi l i + ∑ i, ∑ k ∈ Finset.univ.erase i, bik l i k := by
  rw [← theta_kR_right, ← theta_C_mul, I1 l hb, theta_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : d = d - 1 + 1 := by have := i.pos; omega
  have h := theta_lin l (Finset.univ.erase i)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
  have h' : theta (d - 1) (bi l i) = ∑ k ∈ Finset.univ.erase i, bik l i k := h
  rw [← h']
  exact (congrArg (fun n => theta n (bi l i)) hd).trans (theta_succ _ _)

/-- `d² (K_{d-1,d-1} b - K_{d-1,d}²) = z ∑_i λ_i b_i²`. -/
lemma Q3_eq : C (d : ℝ) * C (d : ℝ) * (kR (d - 1) (d - 1) * blockR d - kR (d - 1) d ^ 2)
    = X * ∑ i, C (l i) * bi l i ^ 2 := by
  have hsq : (∑ i, bi l i) ^ 2
      = ∑ i, (bi l i ^ 2 + ∑ k ∈ Finset.univ.erase i, blockR d * bik l i k) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mul_add, sq, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [bi_mul_bi l hk, hb]
  have h1 : C (d : ℝ) * C (d : ℝ) * (kR (d - 1) (d - 1) * blockR d - kR (d - 1) d ^ 2)
      = (C (d : ℝ) * (C (d : ℝ) * kR (d - 1) (d - 1))) * blockR d
        - (C (d : ℝ) * kR (d - 1) d) ^ 2 := by ring
  rw [h1, I1 l hb, I2 l hb, hsq, Finset.mul_sum, add_mul, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ => mul_comm (bik l i k) (blockR d))]
  have h2 : blockR d = (1 + C (l i) * X) * bi l i := by rw [hb]; exact lin_univ_eq l i
  have h3 : bi l i * blockR d - bi l i ^ 2 = X * (C (l i) * bi l i ^ 2) := by
    rw [h2]; ring
  rw [← h3]
  ring

/-- `d² (d-1) (K_{d-1,d-1} - K_{d-2,d}) = z ∑_{i ≠ k} λ_k b_{ik}`. -/
lemma Q2_eq : C (d : ℝ) * C (d : ℝ) * C ((d - 1 : ℕ) : ℝ) * (kR (d - 1) (d - 1) - kR (d - 2) d)
    = X * ∑ i, ∑ k ∈ Finset.univ.erase i, C (l k) * bik l i k := by
  have h1 : C (d : ℝ) * C (d : ℝ) * C ((d - 1 : ℕ) : ℝ) * (kR (d - 1) (d - 1) - kR (d - 2) d)
      = C ((d - 1 : ℕ) : ℝ) * (C (d : ℝ) * (C (d : ℝ) * kR (d - 1) (d - 1)))
        - C (d : ℝ) * (C (d : ℝ) * (C ((d - 1 : ℕ) : ℝ) * kR (d - 2) d)) := by ring
  rw [h1, I2 l hb, I3 l hb, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : ((d : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
    have := i.pos
    rw [Nat.cast_sub (by omega)]
    simp
  have hc : C ((d - 1 : ℕ) : ℝ) * bi l i
      = ∑ k ∈ Finset.univ.erase i, (1 + C (l k) * X) * bik l i k := by
    rw [Finset.sum_congr rfl (fun k hk => (bi_eq l hk).symm), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp
  rw [hc, hd, C_add, C_1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Identities

/-! ### Values on a circle -/

lemma circleValue_add (P Q : ℝ[X]) (x t : ℝ) :
    circleValue (P + Q) x t = circleValue P x t + circleValue Q x t := by
  simp [circleValue]

lemma circleValue_sub (P Q : ℝ[X]) (x t : ℝ) :
    circleValue (P - Q) x t = circleValue P x t - circleValue Q x t := by
  simp [circleValue]

lemma circleValue_C (c x t : ℝ) : circleValue (C c) x t = (c : ℂ) := by
  simp [circleValue]

lemma circleValue_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x t : ℝ) :
    circleValue (∑ i ∈ s, f i) x t = ∑ i ∈ s, circleValue (f i) x t := by
  simp [circleValue, Polynomial.map_sum, Polynomial.eval_finsetSum]

lemma circleValue_X_pow (n : ℕ) (x t : ℝ) :
    circleValue (X ^ n) x t = ((x : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ n := by
  simp [circleValue]

/-- At `t = 0` the value on the circle is the value at the real point. -/
lemma circleValue_zero_right (P : ℝ[X]) (x : ℝ) : circleValue P x 0 = ((P.eval x : ℝ) : ℂ) := by
  have h : ((x : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) = algebraMap ℝ ℂ x := by simp
  rw [circleValue, h, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rfl

lemma norm_exp_I (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma circleValue_eq_mul_pchar {P : ℝ[X]} {x : ℝ} (hP : P.eval x ≠ 0) (t : ℝ) :
    circleValue P x t = ((P.eval x : ℝ) : ℂ) * pchar P x t := by
  have h : ((P.eval x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP
  rw [pchar]
  field_simp

/-! ### Dominated polynomials -/

section Dom

variable {F P Q : ℝ[X]} {x t β : ℝ}

/-- `P(x) ≥ 0` and `|P(x e^{it}) - P(x) φ_F(x, t)| ≤ P(x) β`. -/
def Dom (F : ℝ[X]) (x t β : ℝ) (P : ℝ[X]) : Prop :=
  0 ≤ P.eval x ∧ ‖circleValue P x t - ((P.eval x : ℝ) : ℂ) * pchar F x t‖ ≤ P.eval x * β

lemma Dom.zero : Dom F x t β 0 := by
  simp [Dom, circleValue]

lemma Dom.add (hP : Dom F x t β P) (hQ : Dom F x t β Q) : Dom F x t β (P + Q) := by
  refine ⟨by rw [eval_add]; exact add_nonneg hP.1 hQ.1, ?_⟩
  rw [circleValue_add, eval_add]
  have h : circleValue P x t + circleValue Q x t
        - ((P.eval x + Q.eval x : ℝ) : ℂ) * pchar F x t
      = (circleValue P x t - ((P.eval x : ℝ) : ℂ) * pchar F x t)
        + (circleValue Q x t - ((Q.eval x : ℝ) : ℂ) * pchar F x t) := by
    push_cast; ring
  rw [h]
  calc _ ≤ ‖circleValue P x t - ((P.eval x : ℝ) : ℂ) * pchar F x t‖
        + ‖circleValue Q x t - ((Q.eval x : ℝ) : ℂ) * pchar F x t‖ := norm_add_le _ _
    _ ≤ P.eval x * β + Q.eval x * β := add_le_add hP.2 hQ.2
    _ = (P.eval x + Q.eval x) * β := by ring

lemma Dom.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (h : ∀ i ∈ s, Dom F x t β (f i)) :
    Dom F x t β (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Dom F x t β) (fun _ _ => Dom.add) Dom.zero h

lemma Dom.C_mul {c : ℝ} (hc : 0 ≤ c) (hP : Dom F x t β P) : Dom F x t β (C c * P) := by
  refine ⟨by rw [eval_mul, eval_C]; exact mul_nonneg hc hP.1, ?_⟩
  rw [Bernoulli.circleValue_mul, circleValue_C, eval_mul, eval_C]
  have h : (c : ℂ) * circleValue P x t - ((c * P.eval x : ℝ) : ℂ) * pchar F x t
      = (c : ℂ) * (circleValue P x t - ((P.eval x : ℝ) : ℂ) * pchar F x t) := by
    push_cast; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hP.2 hc

lemma Dom.of_C_mul {c : ℝ} (hc : 0 < c) (h : Dom F x t β (C c * P)) : Dom F x t β P := by
  have h1 : P = C c⁻¹ * (C c * P) := by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc.ne', C_1, one_mul]
  rw [h1]
  exact h.C_mul (inv_nonneg.mpr hc.le)

end Dom

/-- `exp(-2 v sin²(t/2))`, the bound (C.3) for a law of variance `v`. -/
noncomputable def gauss (v t : ℝ) : ℝ := Real.exp (-2 * v * Real.sin (t / 2) ^ 2)

lemma gauss_pos (v t : ℝ) : 0 < gauss v t := Real.exp_pos _

lemma gauss_le_one {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : gauss v t ≤ 1 := by
  rw [gauss, Real.exp_le_one_iff]
  have h2 : 0 ≤ Real.sin (t / 2) ^ 2 := sq_nonneg _
  nlinarith

lemma gauss_mul (v v' t : ℝ) : gauss v t * gauss v' t = gauss (v + v') t := by
  rw [gauss, gauss, gauss, ← Real.exp_add]
  congr 1
  ring

lemma gauss_pow (v t : ℝ) (n : ℕ) : gauss v t ^ n = gauss (n * v) t := by
  rw [gauss, gauss, ← Real.exp_nat_mul]
  congr 1
  ring

lemma gauss_anti {v v' : ℝ} (h : v ≤ v') (t : ℝ) : gauss v' t ≤ gauss v t := by
  rw [gauss, gauss]
  refine Real.exp_le_exp.mpr ?_
  have h2 : 0 ≤ Real.sin (t / 2) ^ 2 := sq_nonneg _
  nlinarith

/-- **A polynomial (C.15) is dominated** (`proof.md`, lines 515–519): if
`F = (1 + a z)(1 + a' z) R(z)`, then `z² R(z)`, normalised by its value at `x`, differs from
`φ_F` on the circle by at most `((1 - p) + (1 - p')) |e^{it} - 1| |φ_R|`. -/
lemma dom_component {F R : ℝ[X]} {x t a a' E κ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hF : F = (1 + C a * X) * (1 + C a' * X) * R) (hR : 0 < R.eval x)
    (hRb : ‖pchar R x t‖ ≤ E)
    (hκ : (1 - Bernoulli.prob a x) + (1 - Bernoulli.prob a' x) ≤ κ) :
    Dom F x t (κ * ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ * E) (X ^ 2 * R) := by
  set w : ℂ := Complex.exp (Complex.I * (t : ℂ)) with hw
  have hw1 : ‖w‖ = 1 := norm_exp_I t
  set p : ℝ := Bernoulli.prob a x with hp
  set p' : ℝ := Bernoulli.prob a' x with hp'
  have hp0 : 0 ≤ p := Bernoulli.prob_nonneg ha hx
  have hp1 : p ≤ 1 := Bernoulli.prob_le_one ha hx
  have hp0' : 0 ≤ p' := Bernoulli.prob_nonneg ha' hx
  have hp1' : p' ≤ 1 := Bernoulli.prob_le_one ha' hx
  have hE : 0 ≤ E := (norm_nonneg _).trans hRb
  have hev : (X ^ 2 * R).eval x = x ^ 2 * R.eval x := by simp
  have hF' : pchar F x t
      = (1 - (p : ℂ) + (p : ℂ) * w) * (1 - (p' : ℂ) + (p' : ℂ) * w) * pchar R x t := by
    rw [hF, Bernoulli.pchar_mul, Bernoulli.pchar_mul,
      Bernoulli.pchar_linear (Bernoulli.one_add_pos ha hx).ne',
      Bernoulli.pchar_linear (Bernoulli.one_add_pos ha' hx).ne']
  have hcv : circleValue (X ^ 2 * R) x t
      = ((x : ℂ) * w) ^ 2 * (((R.eval x : ℝ) : ℂ) * pchar R x t) := by
    rw [Bernoulli.circleValue_mul, circleValue_X_pow, circleValue_eq_mul_pchar hR.ne']
  have hkey : circleValue (X ^ 2 * R) x t - (((X ^ 2 * R).eval x : ℝ) : ℂ) * pchar F x t
      = ((x ^ 2 * R.eval x : ℝ) : ℂ) * (pchar R x t
          * (w * ((1 - (p' : ℂ)) * (w - 1))
            + (1 - (p' : ℂ) + (p' : ℂ) * w) * ((1 - (p : ℂ)) * (w - 1)))) := by
    rw [hcv, hev, hF']
    push_cast
    ring
  have hψ : ‖1 - (p' : ℂ) + (p' : ℂ) * w‖ ≤ 1 := by
    have h1 : ‖(1 - (p' : ℂ))‖ = 1 - p' := by
      have : (1 - (p' : ℂ)) = ((1 - p' : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h2 : ‖(p' : ℂ) * w‖ = p' := by
      rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0']
    calc ‖1 - (p' : ℂ) + (p' : ℂ) * w‖ ≤ ‖(1 - (p' : ℂ))‖ + ‖(p' : ℂ) * w‖ := norm_add_le _ _
      _ = 1 := by rw [h1, h2]; ring
  have hone : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ‖(1 - (c : ℂ)) * (w - 1)‖ = (1 - c) * ‖w - 1‖ := by
    intro c _ hc1
    have : (1 - (c : ℂ)) = ((1 - c : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hdiff : ‖w * ((1 - (p' : ℂ)) * (w - 1))
      + (1 - (p' : ℂ) + (p' : ℂ) * w) * ((1 - (p : ℂ)) * (w - 1))‖ ≤ κ * ‖w - 1‖ := by
    have hn : 0 ≤ ‖w - 1‖ := norm_nonneg _
    calc _ ≤ ‖w * ((1 - (p' : ℂ)) * (w - 1))‖
          + ‖(1 - (p' : ℂ) + (p' : ℂ) * w) * ((1 - (p : ℂ)) * (w - 1))‖ := norm_add_le _ _
      _ ≤ (1 - p') * ‖w - 1‖ + 1 * ((1 - p) * ‖w - 1‖) := by
          rw [norm_mul, hw1, one_mul, hone p' hp0' hp1', norm_mul, hone p hp0 hp1]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hψ
            (mul_nonneg (by linarith) hn))
      _ = ((1 - p) + (1 - p')) * ‖w - 1‖ := by ring
      _ ≤ κ * ‖w - 1‖ := mul_le_mul_of_nonneg_right hκ hn
  have hnn : 0 ≤ x ^ 2 * R.eval x := mul_nonneg (sq_nonneg x) hR.le
  refine ⟨by rw [hev]; exact hnn, ?_⟩
  rw [hkey, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, hev, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ hnn
  calc ‖pchar R x t‖ * ‖w * ((1 - (p' : ℂ)) * (w - 1))
        + (1 - (p' : ℂ) + (p' : ℂ) * w) * ((1 - (p : ℂ)) * (w - 1))‖
      ≤ E * (κ * ‖w - 1‖) := mul_le_mul hRb hdiff (norm_nonneg _) hE
    _ = κ * ‖w - 1‖ * E := by ring

end Edits

end UpperMatching
