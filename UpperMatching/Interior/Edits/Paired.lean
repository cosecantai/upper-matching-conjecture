import UpperMatching.Interior.Edits.Linear

/-!
# Lemma 4.9, steps 3 and 4: the two paired contributions

`proof.md`, lines 493–519.  For an added edge `e` of `G` (not in the labelled copy `H`) paired
with a removed edge, the contribution to `F_H - F_G` is `z (F_{H - f} - F_{H - e})` with `f` an
edge of `H`.  According to the position of `e` it is one of the polynomials

* `L3 d r = z b^{r-2} (K_{d-1,d-1} b - K_{d-1,d}²)` (`e` between two blocks),
* `L2 d r = z b^{r-1} (K_{d-1,d-1} - K_{d-2,d})` (`e` inside one side of a block).

Results:

* `eval_L3`, `eval_L2`: equation (C.14), with `g = d - q`:
  `L3(x) / F_H(x) = x V / d²` and `L2(x) / F_H(x) = x (g q - V) / (d² (d - 1))`;
* `dom_L3`, `dom_L2`: both are dominated (`Edits.Dom`) with
  `β(t) = min(2, 2g) · |e^{it} - 1| · min(1, exp(-2 (V_H - 1/2) sin²(t/2)))`, by the decompositions
  (C.15) into the polynomials `z² F_H(z) / ((1 + λ z)(1 + λ' z))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical Real

namespace UpperMatching

namespace Edits

/-- The contribution of an added edge between two blocks, paired with a removed edge. -/
noncomputable def L3 (d r : ℕ) : ℝ[X] :=
  X * blockR d ^ (r - 2) * (kR (d - 1) (d - 1) * blockR d - kR (d - 1) d ^ 2)

/-- The contribution of an added edge inside one side of a block, paired with a removed edge. -/
noncomputable def L2 (d r : ℕ) : ℝ[X] :=
  X * blockR d ^ (r - 1) * (kR (d - 1) (d - 1) - kR (d - 2) d)

/-- The normalised value of `L3` at `x`: `x V / d²`. -/
noncomputable def eta3 (d : ℕ) (x : ℝ) : ℝ := x * pvar (blockR d) x / (d : ℝ) ^ 2

/-- The normalised value of `L2` at `x`: `x (g q - V) / (d² (d - 1))`. -/
noncomputable def eta2 (d : ℕ) (x : ℝ) : ℝ :=
  x * (((d : ℝ) - pmean (blockR d) x) * pmean (blockR d) x - pvar (blockR d) x)
    / ((d : ℝ) ^ 2 * ((d : ℝ) - 1))

/-- The bound for the distance, on the circle, between a normalised paired contribution and the
characteristic function of the benchmark. -/
noncomputable def beta (d r : ℕ) (x t : ℝ) : ℝ :=
  min 2 (2 * ((d : ℝ) - pmean (blockR d) x)) * ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖
    * min 1 (gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t)

/-! ### The values at `x` (equation (C.14)) -/

lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

lemma eval_theta (n : ℕ) (P : ℝ[X]) (x : ℝ) :
    (theta n P).eval x = n * P.eval x - x * (derivative P).eval x := by
  simp [theta]

lemma eval_derivative_theta (n : ℕ) (P : ℝ[X]) (x : ℝ) :
    (derivative (theta n P)).eval x
      = n * (derivative P).eval x
        - ((derivative P).eval x + x * (derivative (derivative P)).eval x) := by
  simp [theta, derivative_mul]

/-- The free probabilities of the block: `K_{d-1,d}/b = g/d`, `K_{d-1,d-1}/b = (g² + V)/d²`,
`K_{d-2,d}/b = (g² - g + V)/(d (d-1))`. -/
lemma block_vals {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    (d : ℝ) * kx (d - 1) d x = ((d : ℝ) - pmean (blockR d) x) * (blockR d).eval x ∧
    (d : ℝ) ^ 2 * kx (d - 1) (d - 1) x
      = (((d : ℝ) - pmean (blockR d) x) ^ 2 + pvar (blockR d) x) * (blockR d).eval x ∧
    (d : ℝ) * ((d : ℝ) - 1) * kx (d - 2) d x
      = (((d : ℝ) - pmean (blockR d) x) ^ 2 - ((d : ℝ) - pmean (blockR d) x)
          + pvar (blockR d) x) * (blockR d).eval x := by
  have hB0 : 0 < (blockR d).eval x := Inst.blockR_eval_pos d hx.le
  set B0 := (blockR d).eval x with hB0def
  set B1 := (derivative (blockR d)).eval x with hB1def
  set B2 := (derivative (derivative (blockR d))).eval x with hB2def
  have hq : x * B1 = pmean (blockR d) x * B0 := by
    rw [pmean, ← hB0def, ← hB1def]
    field_simp
  have hV : x ^ 2 * B2 = (pvar (blockR d) x - pmean (blockR d) x + pmean (blockR d) x ^ 2) * B0 := by
    rw [pvar, ← hB0def, ← hB2def]
    field_simp
    ring
  set q := pmean (blockR d) x
  set V := pvar (blockR d) x
  -- the three identities of polynomials
  have t1 : theta d (blockR d) = C (d : ℝ) * kR (d - 1) d := by
    rw [← kR_self]; exact theta_kR_left d d
  have t2 : theta d (kR (d - 1) d) = C (d : ℝ) * kR (d - 1) (d - 1) := theta_kR_right (d - 1) d
  have t3 : theta (d - 1) (kR (d - 1) d) = C ((d - 1 : ℕ) : ℝ) * kR (d - 2) d :=
    theta_kR_left (d - 1) d
  have e1 : (d : ℝ) * kx (d - 1) d x = d * B0 - x * B1 := by
    have h := congrArg (fun P : ℝ[X] => P.eval x) t1
    simp only [eval_theta, eval_mul, eval_C] at h
    exact h.symm
  have e2 : (d : ℝ) * (derivative (kR (d - 1) d)).eval x = d * B1 - (B1 + x * B2) := by
    have h := congrArg (fun P : ℝ[X] => (derivative P).eval x) t1
    simp only [eval_derivative_theta, derivative_C_mul, eval_mul, eval_C] at h
    exact h.symm
  have e3 : (d : ℝ) * kx (d - 1) (d - 1) x
      = d * kx (d - 1) d x - x * (derivative (kR (d - 1) d)).eval x := by
    have h := congrArg (fun P : ℝ[X] => P.eval x) t2
    simp only [eval_theta, eval_mul, eval_C] at h
    exact h.symm
  have e4 : ((d : ℝ) - 1) * kx (d - 2) d x
      = ((d : ℝ) - 1) * kx (d - 1) d x - x * (derivative (kR (d - 1) d)).eval x := by
    have h := congrArg (fun P : ℝ[X] => P.eval x) t3
    simp only [eval_theta, eval_mul, eval_C] at h
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
    exact h.symm
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e1 - hq
  · linear_combination (d : ℝ) * e3 + (d : ℝ) * e1 - x * e2 - (2 * (d : ℝ) - 1) * hq + hV
  · linear_combination (d : ℝ) * e4 + ((d : ℝ) - 1) * e1 - x * e2 - (2 * (d : ℝ) - 2) * hq + hV

/-- Equation (C.14), an added edge between two blocks: `L3(x) = (x V / d²) F_H(x)`. -/
theorem eval_L3 {d r : ℕ} (hd : 0 < d) (hr : 2 ≤ r) {x : ℝ} (hx : 0 < x) :
    (L3 d r).eval x = eta3 d x * (blockR d).eval x ^ r := by
  obtain ⟨h1, h2, -⟩ := block_vals hd hx
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hpow : (blockR d).eval x ^ r = (blockR d).eval x ^ (r - 2) * (blockR d).eval x ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hev : (L3 d r).eval x = x * (blockR d).eval x ^ (r - 2)
      * (kx (d - 1) (d - 1) x * (blockR d).eval x - kx (d - 1) d x ^ 2) := by
    simp [L3, kx]
  rw [hev, eta3, hpow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hd')]
  linear_combination (x * (blockR d).eval x ^ (r - 2) * (blockR d).eval x) * h2
    - (x * (blockR d).eval x ^ (r - 2)
        * ((d : ℝ) * kx (d - 1) d x + ((d : ℝ) - pmean (blockR d) x) * (blockR d).eval x)) * h1

/-- Equation (C.14), an added edge inside one side of a block:
`L2(x) = (x (g q - V) / (d² (d - 1))) F_H(x)`. -/
theorem eval_L2 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    (L2 d r).eval x = eta2 d x * (blockR d).eval x ^ r := by
  obtain ⟨-, h2, h3⟩ := block_vals (by omega : 0 < d) hx
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : (blockR d).eval x ^ r = (blockR d).eval x ^ (r - 1) * (blockR d).eval x := by
    rw [← pow_succ]; congr 1; omega
  have hev : (L2 d r).eval x = x * (blockR d).eval x ^ (r - 1)
      * (kx (d - 1) (d - 1) x - kx (d - 2) d x) := by
    simp [L2, kx]
  rw [hev, eta2, hpow, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd') hd1)]
  linear_combination (x * (blockR d).eval x ^ (r - 1)) * (((d : ℝ) - 1) * h2 - (d : ℝ) * h3)

/-! ### The decompositions (C.15) and the domination -/

section Factor

variable {d : ℕ} {l : Fin d → ℝ} (hl : ∀ i, 0 < l i) (hb : blockR d = lin l Finset.univ)
  {x : ℝ} (hx : 0 < x)

include hl hb hx

lemma pmean_block : pmean (blockR d) x = ∑ i, Bernoulli.prob (l i) x := by
  rw [hb, lin]
  exact Bernoulli.pmean_prod_linear (fun i _ => (hl i).le) hx.le

lemma pvar_block :
    pvar (blockR d) x = ∑ i, Bernoulli.prob (l i) x * (1 - Bernoulli.prob (l i) x) := by
  rw [hb, lin]
  exact Bernoulli.pvar_prod_linear (fun i _ => (hl i).le) hx.le

lemma one_sub_prob_le (i : Fin d) :
    1 - Bernoulli.prob (l i) x ≤ (d : ℝ) - pmean (blockR d) x := by
  have h : (d : ℝ) - ∑ i, Bernoulli.prob (l i) x = ∑ i : Fin d, (1 - Bernoulli.prob (l i) x) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [pmean_block hl hb hx, h]
  exact Finset.single_le_sum (f := fun i : Fin d => 1 - Bernoulli.prob (l i) x)
    (fun j _ => sub_nonneg.mpr (Bernoulli.prob_le_one (hl j).le hx.le)) (Finset.mem_univ i)

lemma kappa_le (i k : Fin d) :
    (1 - Bernoulli.prob (l i) x) + (1 - Bernoulli.prob (l k) x)
      ≤ min 2 (2 * ((d : ℝ) - pmean (blockR d) x)) := by
  refine le_min ?_ ?_
  · have h1 := Bernoulli.prob_nonneg (hl i).le hx.le
    have h2 := Bernoulli.prob_nonneg (hl k).le hx.le
    linarith
  · have h1 := one_sub_prob_le hl hb hx i
    have h2 := one_sub_prob_le hl hb hx k
    linarith

lemma norm_pchar_lin_le (s : Finset (Fin d)) (t : ℝ) :
    ‖pchar (lin l s) x t‖
      ≤ gauss (∑ j ∈ s, Bernoulli.prob (l j) x * (1 - Bernoulli.prob (l j) x)) t := by
  have h := Bernoulli.norm_pchar_prod_linear_le (s := s) (l := l) (fun i _ => (hl i).le) hx.le t
  rw [Bernoulli.pvar_prod_linear (fun i _ => (hl i).le) hx.le] at h
  exact h

lemma var_le_quarter (i : Fin d) :
    Bernoulli.prob (l i) x * (1 - Bernoulli.prob (l i) x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Bernoulli.prob (l i) x - 1 / 2)]

lemma norm_pchar_bi_le (i : Fin d) (t : ℝ) :
    ‖pchar (bi l i) x t‖ ≤ gauss (pvar (blockR d) x - 1 / 4) t := by
  refine (norm_pchar_lin_le hl hb hx _ t).trans (gauss_anti ?_ t)
  rw [pvar_block hl hb hx, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have := var_le_quarter hl hb hx i
  linarith

lemma norm_pchar_bik_le {i k : Fin d} (hk : k ∈ Finset.univ.erase i) (t : ℝ) :
    ‖pchar (bik l i k) x t‖ ≤ gauss (pvar (blockR d) x - 1 / 2) t := by
  refine (norm_pchar_lin_le hl hb hx _ t).trans (gauss_anti ?_ t)
  rw [pvar_block hl hb hx, Finset.sum_erase_eq_sub hk,
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have h1 := var_le_quarter hl hb hx i
  have h2 := var_le_quarter hl hb hx k
  linarith

lemma norm_pchar_block_le (t : ℝ) : ‖pchar (blockR d) x t‖ ≤ gauss (pvar (blockR d) x) t :=
  (Bernoulli.factored_blockR d).norm_pchar_le hx.le t

lemma norm_pchar_lin_le_one (s : Finset (Fin d)) (t : ℝ) : ‖pchar (lin l s) x t‖ ≤ 1 :=
  (norm_pchar_lin_le hl hb hx s t).trans (gauss_le_one (Finset.sum_nonneg fun j _ =>
    mul_nonneg (Bernoulli.prob_nonneg (hl j).le hx.le)
      (sub_nonneg.mpr (Bernoulli.prob_le_one (hl j).le hx.le))) t)

lemma norm_pchar_block_le_one (t : ℝ) : ‖pchar (blockR d) x t‖ ≤ 1 :=
  (norm_pchar_block_le hl hb hx t).trans
    (gauss_le_one ((Bernoulli.factored_blockR d).pvar_nonneg hx.le) t)

lemma eval_bi_pos (i : Fin d) : 0 < (bi l i).eval x :=
  Bernoulli.eval_prod_linear_pos (fun j _ => (hl j).le) hx.le

lemma eval_bik_pos (i k : Fin d) : 0 < (bik l i k).eval x :=
  Bernoulli.eval_prod_linear_pos (fun j _ => (hl j).le) hx.le

/-- A component (C.15) of `L3`: two copies of the factor `1 + λ_i z`, from two blocks, are
omitted. -/
lemma dom_T3 {r : ℕ} (hr : 2 ≤ r) (i : Fin d) (t : ℝ) :
    Dom (blockR d ^ r) x t (beta d r x t) (X ^ 2 * (blockR d ^ (r - 2) * bi l i ^ 2)) := by
  have hB0 : 0 < (blockR d).eval x := Inst.blockR_eval_pos d hx.le
  refine dom_component hx.le (hl i).le (hl i).le ?_ ?_ ?_ (kappa_le hl hb hx i i)
  · have h2 : blockR d = (1 + C (l i) * X) * bi l i := by rw [hb]; exact lin_univ_eq l i
    have hpow : blockR d ^ r = blockR d ^ (r - 2) * blockR d ^ 2 := by
      rw [← pow_add]; congr 1; omega
    calc blockR d ^ r = blockR d ^ (r - 2) * ((1 + C (l i) * X) * bi l i) ^ 2 := by
          rw [← h2, hpow]
      _ = _ := by ring
  · rw [eval_mul, eval_pow, eval_pow]
    exact mul_pos (pow_pos hB0 _) (pow_pos (eval_bi_pos hl hb hx i) _)
  · rw [Bernoulli.pchar_mul, Bernoulli.pchar_pow, Bernoulli.pchar_pow, norm_mul, norm_pow,
      norm_pow]
    refine le_min (mul_le_one_aux (pow_le_one₀ (norm_nonneg _) (norm_pchar_block_le_one hl hb hx t))
      (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (norm_pchar_lin_le_one hl hb hx _ t))) ?_
    have h1 := norm_pchar_block_le hl hb hx t
    have h2 := norm_pchar_bi_le hl hb hx i t
    have hr' : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub hr]; simp
    calc ‖pchar (blockR d) x t‖ ^ (r - 2) * ‖pchar (bi l i) x t‖ ^ 2
        ≤ gauss (pvar (blockR d) x) t ^ (r - 2) * gauss (pvar (blockR d) x - 1 / 4) t ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            (pow_le_pow_left₀ (norm_nonneg _) h2 _) (pow_nonneg (norm_nonneg _) _)
            (pow_nonneg (gauss_pos _ _).le _)
      _ = gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t := by
          rw [gauss_pow, gauss_pow, gauss_mul, hr']
          congr 1
          push_cast
          ring

/-- A component (C.15) of `L2`: the factors `1 + λ_i z` and `1 + λ_k z` of one block are
omitted. -/
lemma dom_T2 {r : ℕ} (hr : 1 ≤ r) {i k : Fin d} (hk : k ∈ Finset.univ.erase i) (t : ℝ) :
    Dom (blockR d ^ r) x t (beta d r x t) (X ^ 2 * (blockR d ^ (r - 1) * bik l i k)) := by
  have hB0 : 0 < (blockR d).eval x := Inst.blockR_eval_pos d hx.le
  refine dom_component hx.le (hl i).le (hl k).le ?_ ?_ ?_ (kappa_le hl hb hx i k)
  · have h2 : blockR d = (1 + C (l i) * X) * ((1 + C (l k) * X) * bik l i k) := by
      rw [hb, lin_univ_eq l i, bi_eq l hk]
    have hpow : blockR d ^ r = blockR d ^ (r - 1) * blockR d := by
      rw [← pow_succ]; congr 1; omega
    calc blockR d ^ r
        = blockR d ^ (r - 1) * ((1 + C (l i) * X) * ((1 + C (l k) * X) * bik l i k)) := by
          rw [← h2, hpow]
      _ = _ := by ring
  · rw [eval_mul, eval_pow]
    exact mul_pos (pow_pos hB0 _) (eval_bik_pos hl hb hx i k)
  · rw [Bernoulli.pchar_mul, Bernoulli.pchar_pow, norm_mul, norm_pow]
    refine le_min (mul_le_one_aux (pow_le_one₀ (norm_nonneg _) (norm_pchar_block_le_one hl hb hx t))
      (norm_nonneg _) (norm_pchar_lin_le_one hl hb hx _ t)) ?_
    have h1 := norm_pchar_block_le hl hb hx t
    have h2 := norm_pchar_bik_le hl hb hx hk t
    have hr' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]; simp
    calc ‖pchar (blockR d) x t‖ ^ (r - 1) * ‖pchar (bik l i k) x t‖
        ≤ gauss (pvar (blockR d) x) t ^ (r - 1) * gauss (pvar (blockR d) x - 1 / 2) t :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) h2 (norm_nonneg _)
            (pow_nonneg (gauss_pos _ _).le _)
      _ = gauss ((r : ℝ) * pvar (blockR d) x - 1 / 2) t := by
          rw [gauss_pow, gauss_mul, hr']
          congr 1
          ring

end Factor

/-- **(C.15) for an added edge between two blocks**: `L3` is dominated. -/
theorem dom_L3 {d r : ℕ} (hd : 0 < d) (hr : 2 ≤ r) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Dom (blockR d ^ r) x t (beta d r x t) (L3 d r) := by
  obtain ⟨l, hl, hb⟩ := exists_factor_blockR d
  have hb' : blockR d = lin l Finset.univ := hb
  have hpos : (0 : ℝ) < (d : ℝ) * d := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  refine Dom.of_C_mul hpos ?_
  have hexp : C ((d : ℝ) * d) * L3 d r
      = ∑ i, C (l i) * (X ^ 2 * (blockR d ^ (r - 2) * bi l i ^ 2)) := by
    rw [L3, C_mul]
    calc C (d : ℝ) * C (d : ℝ)
          * (X * blockR d ^ (r - 2) * (kR (d - 1) (d - 1) * blockR d - kR (d - 1) d ^ 2))
        = X * blockR d ^ (r - 2)
          * (C (d : ℝ) * C (d : ℝ) * (kR (d - 1) (d - 1) * blockR d - kR (d - 1) d ^ 2)) := by
          ring
      _ = X * blockR d ^ (r - 2) * (X * ∑ i, C (l i) * bi l i ^ 2) := by rw [Q3_eq l hb']
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  exact Dom.sum _ _ fun i _ => (dom_T3 (fun i => (hl i).1) hb' hx hr i t).C_mul (hl i).1.le

/-- **(C.15) for an added edge inside one side of a block**: `L2` is dominated. -/
theorem dom_L2 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Dom (blockR d ^ r) x t (beta d r x t) (L2 d r) := by
  obtain ⟨l, hl, hb⟩ := exists_factor_blockR d
  have hb' : blockR d = lin l Finset.univ := hb
  have hpos : (0 : ℝ) < (d : ℝ) * d * ((d - 1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine Dom.of_C_mul hpos ?_
  have hexp : C ((d : ℝ) * d * ((d - 1 : ℕ) : ℝ)) * L2 d r
      = ∑ i, ∑ k ∈ Finset.univ.erase i,
          C (l k) * (X ^ 2 * (blockR d ^ (r - 1) * bik l i k)) := by
    rw [L2, C_mul, C_mul]
    calc C (d : ℝ) * C (d : ℝ) * C ((d - 1 : ℕ) : ℝ)
          * (X * blockR d ^ (r - 1) * (kR (d - 1) (d - 1) - kR (d - 2) d))
        = X * blockR d ^ (r - 1) * (C (d : ℝ) * C (d : ℝ) * C ((d - 1 : ℕ) : ℝ)
            * (kR (d - 1) (d - 1) - kR (d - 2) d)) := by ring
      _ = X * blockR d ^ (r - 1)
            * (X * ∑ i, ∑ k ∈ Finset.univ.erase i, C (l k) * bik l i k) := by
          rw [Q2_eq l hb']
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  rw [hexp]
  exact Dom.sum _ _ fun i _ => Dom.sum _ _ fun k hk =>
    (dom_T2 (fun i => (hl i).1) hb' hx hr hk t).C_mul (hl k).1.le

end Edits

end UpperMatching
