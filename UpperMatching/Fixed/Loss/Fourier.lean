import UpperMatching.Fixed.Statements

/-!
# Lemma 6.7, part (a): the vacancy coefficients as averages over a finite torus

`proof.md`, lines 771–779 and 812 (`⟨T(z) z^{-w}⟩`, `T ≥ 0`, the open box of line 825).

The source integrates over the torus `[-π, π]^r`.  Here the integral is replaced by the average
over the finite grid of the points `z_j = exp (2π i k_j / M)`, `k ∈ {0, …, M-1}^r`, which
computes the same coefficients as soon as `M` exceeds the range of the exponents (no measure
theory is needed, and positivity of `T` is used pointwise exactly as in the source).

* `chi θ n = exp (i ∑_j θ_j n_j)`, the character `z^n` at the point of angles `θ`;
* `sum_grid_chi`: orthogonality on the grid, `∑_k χ_k(n) = M^r [n = 0]` for `|n_j| < M`;
* `Tfun L θ = (∑_j 2 cos θ_j)^{2L} / (2L)!`, the function `T` of the source, real and
  nonnegative (`Tfun_nonneg`), equal to `∑_f χ(∑_i q(f_i)) / (2L)!` over the words `f` of
  length `2L` (`Tfun_eq_sum_chi`);
* `tcoef_eq_avg`: `tcoef r L w = M^{-r} ∑_k T(θ_k) χ_k(-w)` when `|w_j| + 2L < M`;
* the box of line 825: `box r m` is the set of grid points (for `M = 24 r m`) with
  `(3j+1) m ≤ k_j < (3j+2) m`; it has `m^r` elements (`card_box`); on it the angles satisfy
  `InBox` (`inBox_ang`), hence `T ≥ 1/(2L)!` (`Tfun_ge_of_inBox`) and
  `Re z^{q(x)+q(y)} ≤ 1 - τ` for every pair of classes `x, y` that are not partners
  (`chi_re_le_of_inBox`), with `τ = tau r = 1 - cos (π/(6r)) > 0`;
* `sum_mul_le_of_box`: the final summation, a uniform bound improved on the box.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Loss

section Characters

open Real

variable {r : ℕ}

/-- The phase `∑_j θ_j n_j`. -/
noncomputable def phase (θ : Fin r → ℝ) (n : Fin r → ℤ) : ℝ := ∑ j, θ j * (n j : ℝ)

/-- The character `z^n = exp (i ∑_j θ_j n_j)` at the point `z_j = exp (i θ_j)`. -/
noncomputable def chi (θ : Fin r → ℝ) (n : Fin r → ℤ) : ℂ :=
  Complex.exp ((phase θ n : ℂ) * Complex.I)

lemma phase_zero (θ : Fin r → ℝ) : phase θ 0 = 0 := by
  simp [phase]

lemma phase_add (θ : Fin r → ℝ) (n n' : Fin r → ℤ) :
    phase θ (n + n') = phase θ n + phase θ n' := by
  unfold phase
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply]
  push_cast
  ring

lemma phase_charge (θ : Fin r → ℝ) (x : Fin r × Bool) :
    phase θ (charge x) = (if x.2 then 1 else -1) * θ x.1 := by
  unfold phase charge
  have h : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      θ j * (((if x.1 = j then (if x.2 then 1 else -1) else 0 : ℤ)) : ℝ)
        = if x.1 = j then (if x.2 then 1 else -1) * θ j else 0 := by
    intro j _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp

lemma chi_zero (θ : Fin r → ℝ) : chi θ 0 = 1 := by
  simp [chi, phase_zero]

lemma chi_add (θ : Fin r → ℝ) (n n' : Fin r → ℤ) : chi θ (n + n') = chi θ n * chi θ n' := by
  unfold chi
  rw [phase_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma chi_sum {ι : Type*} (θ : Fin r → ℝ) (s : Finset ι) (f : ι → Fin r → ℤ) :
    chi θ (∑ i ∈ s, f i) = ∏ i ∈ s, chi θ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma norm_chi (θ : Fin r → ℝ) (n : Fin r → ℤ) : ‖chi θ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma chi_re (θ : Fin r → ℝ) (n : Fin r → ℤ) : (chi θ n).re = Real.cos (phase θ n) :=
  Complex.exp_ofReal_mul_I_re _

/-! ### The grid -/

/-- The angles `θ_j = 2π k_j / M` of the grid point `k`. -/
noncomputable def ang (M : ℕ) (k : Fin r → ℕ) : Fin r → ℝ := fun j => 2 * π * (k j : ℝ) / M

/-- The grid `{0, …, M-1}^r`. -/
def grid (r M : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => Finset.range M

lemma card_grid (r M : ℕ) : (grid r M).card = M ^ r := by
  rw [grid, Fintype.card_piFinset]
  simp

lemma chi_ang (M : ℕ) (k : Fin r → ℕ) (n : Fin r → ℤ) :
    chi (ang M k) n
      = ∏ j, Complex.exp (((2 * π * (n j : ℝ) / M : ℝ) : ℂ) * Complex.I) ^ (k j) := by
  unfold chi phase ang
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The sum of the powers of an `M`-th root of unity. -/
lemma sum_range_root {M : ℕ} (hM : 0 < M) (n : ℤ) (hn : |n| < M) :
    ∑ k ∈ Finset.range M, Complex.exp (((2 * π * (n : ℝ) / M : ℝ) : ℂ) * Complex.I) ^ k
      = if n = 0 then (M : ℂ) else 0 := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM'
  split_ifs with h
  · subst h
    simp
  · have h1 : Complex.exp (((2 * π * (n : ℝ) / M : ℝ) : ℂ) * Complex.I) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2 : 2 * π * (n : ℝ) / M = m * (2 * π) := by
        have h3 := congrArg Complex.im hm
        simpa using h3
      have h3 : (n : ℝ) = m * M := by
        have hpi : (2 * π) ≠ 0 := by positivity
        rw [div_eq_iff hM'] at h2
        have h4 : (2 * π) * (n : ℝ) = (2 * π) * (m * M) := by
          rw [h2]
          ring
        exact mul_left_cancel₀ hpi h4
      have h4 : n = m * M := by exact_mod_cast h3
      have h5 : (M : ℤ) ∣ n := ⟨m, by rw [h4, mul_comm]⟩
      exact h (Int.eq_zero_of_abs_lt_dvd h5 hn)
    have h2 : Complex.exp (((2 * π * (n : ℝ) / M : ℝ) : ℂ) * Complex.I) ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have h3 : (M : ℂ) * ((((2 * π * (n : ℝ) / M : ℝ)) : ℂ) * Complex.I)
          = n * (2 * π * Complex.I) := by
        push_cast
        field_simp
      rw [h3]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/-- **Orthogonality of the characters on the grid.** -/
lemma sum_grid_chi {M : ℕ} (hM : 0 < M) (n : Fin r → ℤ) (hn : ∀ j, |n j| < M) :
    ∑ k ∈ grid r M, chi (ang M k) n = if n = 0 then (M : ℂ) ^ r else 0 := by
  rw [Finset.sum_congr rfl fun k _ => chi_ang M k n]
  unfold grid
  rw [← Finset.prod_univ_sum (fun _ => Finset.range M)
    (fun j k => Complex.exp (((2 * π * (n j : ℝ) / M : ℝ) : ℂ) * Complex.I) ^ k)]
  rw [Finset.prod_congr rfl fun j _ => sum_range_root hM (n j) (hn j)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra hc
      exact h (funext fun j => by_contra fun hj => hc ⟨j, hj⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-! ### The function `T` -/

/-- `T(z) = (∑_j (z_j + z_j⁻¹))^{2L} / (2L)!` at the point of angles `θ`. -/
noncomputable def Tfun (L : ℕ) (θ : Fin r → ℝ) : ℝ :=
  (∑ j, 2 * Real.cos (θ j)) ^ (2 * L) / ((2 * L).factorial : ℝ)

/-- `T ≥ 0` on the torus, because its exponent is even. -/
lemma Tfun_nonneg (L : ℕ) (θ : Fin r → ℝ) : 0 ≤ Tfun L θ := by
  unfold Tfun
  rw [pow_mul]
  positivity

lemma sum_chi_charge (θ : Fin r → ℝ) :
    ∑ x : Fin r × Bool, chi θ (charge x) = ((∑ j, 2 * Real.cos (θ j) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, chi, chi, phase_charge, phase_charge]
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos]
  push_cast
  ring_nf

/-- `T` is the generating function of the words of length `2L` by total charge. -/
lemma Tfun_eq_sum_chi (L : ℕ) (θ : Fin r → ℝ) :
    (Tfun L θ : ℂ) = (∑ f : Fin (2 * L) → Fin r × Bool, chi θ (∑ i, charge (f i)))
      / ((2 * L).factorial : ℂ) := by
  rw [Tfun, Complex.ofReal_div, Complex.ofReal_pow, ← sum_chi_charge, Fintype.sum_pow,
    Complex.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun f _ => (chi_sum θ Finset.univ fun i => charge (f i)).symm

lemma abs_charge_le (x : Fin r × Bool) (j : Fin r) : |charge x j| ≤ 1 := by
  unfold charge
  split_ifs <;> simp

lemma abs_sum_charge_le {ι : Type*} (s : Finset ι) (f : ι → Fin r × Bool) (j : Fin r) :
    |(∑ i ∈ s, charge (f i)) j| ≤ s.card := by
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s, |charge (f i) j| ≤ ∑ _i ∈ s, (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => abs_charge_le _ _
    _ = s.card := by simp

/-- **The vacancy coefficient as an average over the grid**: `tcoef r L w = ⟨T z^{-w}⟩`. -/
theorem tcoef_eq_avg {L M : ℕ} (hM : 0 < M) (w : Fin r → ℤ) (hw : ∀ j, |w j| + 2 * L < M) :
    (tcoef r L w : ℂ)
      = ((M : ℂ) ^ r)⁻¹ * ∑ k ∈ grid r M, (Tfun L (ang M k) : ℂ) * chi (ang M k) (-w) := by
  have h1 : ∀ k ∈ grid r M, (Tfun L (ang M k) : ℂ) * chi (ang M k) (-w)
      = (∑ f : Fin (2 * L) → Fin r × Bool, chi (ang M k) (∑ i, charge (f i) - w))
        / ((2 * L).factorial : ℂ) := by
    intro k _
    rw [Tfun_eq_sum_chi, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [sub_eq_add_neg, chi_add]
  have h2 : ∀ f : Fin (2 * L) → Fin r × Bool,
      ∑ k ∈ grid r M, chi (ang M k) (∑ i, charge (f i) - w)
        = if ∑ i, charge (f i) = w then (M : ℂ) ^ r else 0 := by
    intro f
    rw [sum_grid_chi hM]
    · simp only [sub_eq_zero]
    · intro j
      have e1 := abs_sum_charge_le Finset.univ f j
      rw [Finset.card_univ, Fintype.card_fin] at e1
      have e2 := hw j
      have e3 : |(∑ i, charge (f i) - w) j| ≤ |(∑ i, charge (f i)) j| + |w j| := by
        rw [Pi.sub_apply]
        exact abs_sub _ _
      push_cast at e1
      linarith
  have hMr : (M : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_comm,
    Finset.sum_congr rfl fun f _ => h2 f, ← Finset.sum_filter, Finset.sum_const, tcoef]
  rw [nsmul_eq_mul]
  push_cast
  field_simp

/-- `c_0 = ⟨T⟩` as an average over the grid. -/
theorem tcoef_zero_eq_avg {L M : ℕ} (hM : 2 * L < M) :
    tcoef r L 0 = ((M : ℝ) ^ r)⁻¹ * ∑ k ∈ grid r M, Tfun L (ang M k) := by
  have h := tcoef_eq_avg (r := r) (L := L) (M := M) (by omega) 0 (fun j => by
    rw [Pi.zero_apply, abs_zero, zero_add]
    exact_mod_cast hM)
  rw [Finset.sum_congr rfl fun k _ => by rw [neg_zero, chi_zero, mul_one]] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  rfl

/-! ### The box -/

/-- The grid points with `(3j+1) m ≤ k_j < (3j+2) m` (for the grid with `M = 24 r m`). -/
def box (r m : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun j : Fin r => Finset.Ico ((3 * (j : ℕ) + 1) * m) ((3 * (j : ℕ) + 2) * m)

lemma box_subset_grid (r m : ℕ) : box r m ⊆ grid r (24 * r * m) := by
  intro k hk
  rw [box, Fintype.mem_piFinset] at hk
  rw [grid, Fintype.mem_piFinset]
  intro j
  have h := hk j
  rw [Finset.mem_Ico] at h
  rw [Finset.mem_range]
  have hj := j.isLt
  calc k j < (3 * (j : ℕ) + 2) * m := h.2
    _ ≤ 24 * r * m := Nat.mul_le_mul_right _ (by omega)

lemma card_box (r m : ℕ) : (box r m).card = m ^ r := by
  rw [box, Fintype.card_piFinset]
  have h : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      (Finset.Ico ((3 * (j : ℕ) + 1) * m) ((3 * (j : ℕ) + 2) * m)).card = m := by
    intro j _
    rw [Nat.card_Ico]
    have : (3 * (j : ℕ) + 2) * m = (3 * (j : ℕ) + 1) * m + m := by ring
    omega
  rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The angles are in the box of the source: `θ_j ∈ [(3j+1) ρ, (3j+2) ρ]`, `ρ = π/(12r)`
(small, positive, strictly increasing angles). -/
def InBox (r : ℕ) (θ : Fin r → ℝ) : Prop :=
  ∀ j : Fin r, (3 * (j : ℝ) + 1) * (π / (12 * r)) ≤ θ j
    ∧ θ j ≤ (3 * (j : ℝ) + 2) * (π / (12 * r))

lemma inBox_ang {m : ℕ} (hr : 0 < r) (hm : 0 < m) {k : Fin r → ℕ} (hk : k ∈ box r m) :
    InBox r (ang (24 * r * m) k) := by
  intro j
  rw [box, Fintype.mem_piFinset] at hk
  have h := hk j
  rw [Finset.mem_Ico] at h
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (3 * (j : ℝ) + 1) * m ≤ (k j : ℝ) := by exact_mod_cast h.1
  have h2 : (k j : ℝ) ≤ (3 * (j : ℝ) + 2) * m := by exact_mod_cast h.2.le
  have hρ : 0 ≤ π / (12 * r) := by positivity
  have e : ang (24 * r * m) k j = ((k j : ℝ) / m) * (π / (12 * r)) := by
    unfold ang
    push_cast
    field_simp
    ring
  rw [e]
  constructor
  · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hm').mpr h1) hρ
  · exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hm').mpr h2) hρ

/-- On the box every angle is in `[ρ, (3r-1) ρ] ⊆ (0, π/4]`. -/
lemma inBox_bounds (hr : 0 < r) {θ : Fin r → ℝ} (h : InBox r θ) (j : Fin r) :
    π / (12 * r) ≤ θ j ∧ θ j ≤ (3 * (r : ℝ) - 1) * (π / (12 * r)) := by
  have hρ : 0 ≤ π / (12 * r) := by positivity
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : (j : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  constructor
  · refine le_trans ?_ (h j).1
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 3 * (j : ℝ) + 1) hρ
    linarith
  · refine le_trans (h j).2 ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hρ

/-- `T ≥ 1/(2L)!` on the box. -/
lemma Tfun_ge_of_inBox (hr : 0 < r) (L : ℕ) {θ : Fin r → ℝ} (h : InBox r θ) :
    1 / ((2 * L).factorial : ℝ) ≤ Tfun L θ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hcos : ∀ j : Fin r, 1 ≤ 2 * Real.cos (θ j) := by
    intro j
    obtain ⟨h1, h2⟩ := inBox_bounds hr h j
    have hρ : 0 < π / (12 * r) := by positivity
    have h3 : (3 * (r : ℝ) - 1) * (π / (12 * r)) ≤ 1 := by
      have e : (3 * (r : ℝ) - 1) * (π / (12 * r)) = π / 4 - π / (12 * r) := by
        field_simp
        ring
      rw [e]
      have := Real.pi_le_four
      linarith
    have h4 : 0 ≤ θ j := hρ.le.trans h1
    have h5 : θ j ≤ 1 := h2.trans h3
    have h6 := Real.one_sub_sq_div_two_le_cos (x := θ j)
    have h7 : θ j ^ 2 ≤ 1 := by nlinarith
    linarith
  have hsum : (1 : ℝ) ≤ ∑ j : Fin r, 2 * Real.cos (θ j) := by
    calc (1 : ℝ) ≤ r := hr1
      _ = ∑ _j : Fin r, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin r, 2 * Real.cos (θ j) := Finset.sum_le_sum fun j _ => hcos j
  unfold Tfun
  exact div_le_div_of_nonneg_right (one_le_pow₀ hsum) (by positivity)

/-- The constant `τ` of the source: `Re z^q ≤ 1 - τ` on the box for the charges of the added
edges. -/
noncomputable def tau (r : ℕ) : ℝ := 1 - Real.cos (π / (6 * r))

lemma tau_pos (hr : 0 < r) : 0 < tau r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 < π / (6 * r) := by positivity
  have h2 : π / (6 * r) ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h2 h1
  rw [Real.cos_zero] at h3
  unfold tau
  linarith

lemma tau_le_one (hr : 0 < r) : tau r ≤ 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 ≤ π / (6 * r) := by positivity
  have h2 : π / (6 * r) ≤ π / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have h3 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h2
  unfold tau
  linarith

/-- On the box, `Re z^{q(x) + q(y)} ≤ 1 - τ` for two classes that are not partners: the charge
is `±2e_j` or `±e_j ± e_l` with `j ≠ l`, and the angle `|∑ θ_j q_j|` lies in
`[2ρ, π/2]`. -/
lemma chi_re_le_of_inBox (hr : 0 < r) {θ : Fin r → ℝ} (h : InBox r θ) (x y : Fin r × Bool)
    (hxy : y ≠ partner x) : (chi θ (charge x + charge y)).re ≤ 1 - tau r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hρ : 0 < π / (12 * r) := by positivity
  have e2 : π / (6 * r) = 2 * (π / (12 * r)) := by
    field_simp
    ring
  have e3 : (3 * (r : ℝ) - 1) * (π / (12 * r)) = π / 4 - π / (12 * r) := by
    field_simp
    ring
  obtain ⟨a1, a2⟩ := inBox_bounds hr h x.1
  obtain ⟨b1, b2⟩ := inBox_bounds hr h y.1
  rw [e3] at a2 b2
  have hpi := Real.pi_pos
  -- the key bound on the phase
  have key : 2 * (π / (12 * r)) ≤ |phase θ (charge x + charge y)|
      ∧ |phase θ (charge x + charge y)| ≤ π := by
    rw [phase_add, phase_charge, phase_charge]
    obtain ⟨j, b⟩ := x
    obtain ⟨l, b'⟩ := y
    simp only at a1 a2 b1 b2 ⊢
    have hdiff : b ≠ b' → 2 * (π / (12 * r)) ≤ |θ j - θ l| := by
      intro hb
      have hjl : j ≠ l := by
        rintro rfl
        apply hxy
        simp only [partner, Prod.mk.injEq, true_and]
        cases b <;> cases b' <;> simp_all
      rcases lt_or_gt_of_ne hjl with hlt | hgt
      · have h1 : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hlt
        have h2 := (h j).2
        have h3 := (h l).1
        have h4 := mul_le_mul_of_nonneg_right h1 hρ.le
        rw [abs_sub_comm, le_abs]
        left
        nlinarith
      · have h1 : (l : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        have h2 := (h l).2
        have h3 := (h j).1
        have h4 := mul_le_mul_of_nonneg_right h1 hρ.le
        rw [le_abs]
        left
        nlinarith
    cases b <;> cases b'
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · rw [le_abs]
        right
        linarith
      · rw [abs_le]
        constructor <;> linarith
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      have hd := hdiff (by simp)
      constructor
      · rw [show -1 * θ j + 1 * θ l = -(θ j - θ l) by ring, abs_neg]
        exact hd
      · rw [abs_le]
        constructor <;> linarith
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      have hd := hdiff (by simp)
      constructor
      · rw [show 1 * θ j + -1 * θ l = θ j - θ l by ring]
        exact hd
      · rw [abs_le]
        constructor <;> linarith
    · simp only [ite_true]
      constructor
      · rw [le_abs]
        left
        linarith
      · rw [abs_le]
        constructor <;> linarith
  rw [chi_re, ← Real.cos_abs]
  have h5 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ 2 * (π / (12 * r)))
    key.2 key.1
  unfold tau
  rw [e2]
  linarith

end Characters

/-- **The final summation.**  A weight `T ≥ 0` on a finite set `G`, at least `t₀` on a subset
`Bx`; a function `F ≤ U` on `G` and `F ≤ Ub ≤ U` on `Bx`. -/
lemma sum_mul_le_of_box {ι : Type*} (G Bx : Finset ι) (hB : Bx ⊆ G) (T F : ι → ℝ)
    (U Ub t₀ : ℝ) (hT : ∀ k ∈ G, 0 ≤ T k) (hT0 : ∀ k ∈ Bx, t₀ ≤ T k)
    (hF : ∀ k ∈ G, F k ≤ U) (hFb : ∀ k ∈ Bx, F k ≤ Ub) (hU : Ub ≤ U) :
    ∑ k ∈ G, T k * F k ≤ U * ∑ k ∈ G, T k - (U - Ub) * (t₀ * Bx.card) := by
  have h1 : ∑ k ∈ G \ Bx, T k * F k ≤ U * ∑ k ∈ G \ Bx, T k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := (Finset.mem_sdiff.mp hk).1
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left (hF k hk') (hT k hk')
  have h2 : ∑ k ∈ Bx, T k * F k ≤ Ub * ∑ k ∈ Bx, T k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mul_comm Ub]
    exact mul_le_mul_of_nonneg_left (hFb k hk) (hT k (hB hk))
  have h3 : t₀ * Bx.card ≤ ∑ k ∈ Bx, T k := by
    calc t₀ * Bx.card = ∑ _k ∈ Bx, t₀ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Bx, T k := Finset.sum_le_sum hT0
  have h4 := Finset.sum_sdiff hB (f := fun k => T k * F k)
  have h5 := Finset.sum_sdiff hB (f := T)
  have h6 : (U - Ub) * (t₀ * Bx.card) ≤ (U - Ub) * ∑ k ∈ Bx, T k :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  rw [← h4, ← h5, mul_add]
  nlinarith

end Loss

end Fixed

end UpperMatching
