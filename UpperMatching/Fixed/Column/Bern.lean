import UpperMatching.Fixed.Statements

/-!
# Lemma 6.3, part (a): a moment toolkit for `bernE`

`bernE p F` is the expectation of `F R` when each element of `W` is retained in `R` independently
with probability `p`.  This file contains what the proof of `RevealColumnBound` needs about it
(`proof.md` lines 672–676):

* `bernE_split`: conditioning on one coordinate; `Indep a F` (`F` does not depend on whether
  `a ∈ R`) and `bernE_indep`: `𝔼 [g(η_a) F] = (p g(1) + (1 - p) g(0)) 𝔼 F`;
* `bernE_exp_le`: `𝔼 exp (∑_{h ∈ S} c_h ξ_h) ≤ exp (∑_{h ∈ S} c_h²)` for `|c_h| ≤ 1`, where
  `ξ_h = η_h - p` are the centred indicators;
* `bernE_moment`: `𝔼 (∑_{h ∈ S} c_h ξ_h)^{2a} ≤ 2 e (2a)! N^a` when `N ≥ 1`
  (the source expands and discards the products with a singleton index; here the bound comes
  from the exponential moment); the hypothesis is `∑_{h ∈ S} c_h² ≤ N`;
* `bernE_eta_mul_sq_sum`: `𝔼 [η_k (∑_{h ≠ k} c_h ξ_h)²] = p · p (1 - p) ∑_{h ≠ k} c_h²`;
* `bernE_quad_sq_le`: the second moment of a quadratic form `∑_{i ≠ h} a_{ih} ξ_i ξ_h`
  (the "singleton rule" of the source, line 678).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Column

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Indicators -/

/-- `η_h = 1_{h ∈ R}`. -/
noncomputable def eta (R : Finset W) (h : W) : ℝ := if h ∈ R then 1 else 0

/-- `ξ_h = η_h - p`. -/
noncomputable def xi (p : ℝ) (R : Finset W) (h : W) : ℝ := eta R h - p

lemma eta_nonneg (R : Finset W) (h : W) : 0 ≤ eta R h := by
  unfold eta
  split_ifs <;> norm_num

lemma eta_le_one (R : Finset W) (h : W) : eta R h ≤ 1 := by
  unfold eta
  split_ifs <;> norm_num

lemma eta_of_mem {R : Finset W} {h : W} (hh : h ∈ R) : eta R h = 1 := by
  simp [eta, hh]

lemma eta_of_notMem {R : Finset W} {h : W} (hh : h ∉ R) : eta R h = 0 := by
  simp [eta, hh]

lemma eta_eq_xi_add (p : ℝ) (R : Finset W) (h : W) : eta R h = xi p R h + p := by
  unfold xi
  ring

lemma abs_xi_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset W) (h : W) :
    |xi p R h| ≤ 1 := by
  unfold xi eta
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma xi_sq_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset W) (h : W) :
    xi p R h ^ 2 ≤ 1 := by
  have := abs_xi_le_one hp0 hp1 R h
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) this

/-! ### Linearity and positivity of `bernE` -/

lemma bernE_sum {ι : Type*} (s : Finset ι) (p : ℝ) (F : ι → Finset W → ℝ) :
    bernE p (fun R => ∑ i ∈ s, F i R) = ∑ i ∈ s, bernE p (F i) := by
  unfold bernE
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun R _ => Finset.mul_sum _ _ _

lemma bernE_sub (p : ℝ) (F F' : Finset W → ℝ) :
    bernE p (fun R => F R - F' R) = bernE p F - bernE p F' := by
  unfold bernE
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun R _ => by ring

lemma bernE_mul_const (p c : ℝ) (F : Finset W → ℝ) :
    bernE p (fun R => F R * c) = bernE p F * c := by
  unfold bernE
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun R _ => by ring

lemma bernE_div_const (p c : ℝ) (F : Finset W → ℝ) :
    bernE p (fun R => F R / c) = bernE p F / c := by
  simp only [div_eq_mul_inv]
  exact bernE_mul_const p c⁻¹ F

lemma bernE_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {F : Finset W → ℝ} (h : ∀ R, 0 ≤ F R) :
    0 ≤ bernE p F := by
  have := bernE_mono hp0 hp1 (F := fun _ => (0 : ℝ)) (F' := F) h
  rwa [bernE_const] at this

lemma bernE_le_const {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {F : Finset W → ℝ} {c : ℝ}
    (h : ∀ R, F R ≤ c) : bernE p F ≤ c := by
  have := bernE_mono hp0 hp1 (F := F) (F' := fun _ => c) h
  rwa [bernE_const] at this

/-! ### Conditioning on one coordinate -/

lemma bernE_split (p : ℝ) (a : W) (F : Finset W → ℝ) :
    bernE p F = ∑ R ∈ ((Finset.univ : Finset W).erase a).powerset,
      p ^ R.card * (1 - p) ^ (Fintype.card W - 1 - R.card)
        * (p * F (insert a R) + (1 - p) * F R) := by
  unfold bernE
  have hu : (Finset.univ : Finset W).powerset
      = ((Finset.univ : Finset W).erase a).powerset
        ∪ ((Finset.univ : Finset W).erase a).powerset.image (insert a) := by
    rw [← Finset.powerset_insert, Finset.insert_erase (Finset.mem_univ a)]
  have hmem : ∀ R ∈ ((Finset.univ : Finset W).erase a).powerset, a ∉ R := by
    intro R hR h
    simpa using Finset.mem_powerset.mp hR h
  rw [hu, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun R hR => ?_
    have haR : a ∉ R := hmem R hR
    have hc : R.card < Fintype.card W := Finset.card_lt_univ_of_notMem haR
    rw [Finset.card_insert_of_notMem haR]
    have e1 : Fintype.card W - R.card = (Fintype.card W - 1 - R.card) + 1 := by omega
    have e2 : Fintype.card W - (R.card + 1) = Fintype.card W - 1 - R.card := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring
  · intro R hR R' hR' h
    have h' := congrArg (fun s => s.erase a) h
    simpa [Finset.erase_insert (hmem R hR), Finset.erase_insert (hmem R' hR')] using h'
  · rw [Finset.disjoint_left]
    intro R hR hR'
    obtain ⟨R', hR'', rfl⟩ := Finset.mem_image.mp hR'
    exact hmem _ hR (Finset.mem_insert_self a R')

/-- `F` does not depend on whether `a` is retained. -/
def Indep (a : W) (F : Finset W → ℝ) : Prop := ∀ R, F (insert a R) = F (R.erase a)

lemma bernE_indep (p : ℝ) (a : W) (g : ℝ → ℝ) {F : Finset W → ℝ} (hF : Indep a F) :
    bernE p (fun R => g (eta R a) * F R) = (p * g 1 + (1 - p) * g 0) * bernE p F := by
  rw [bernE_split p a, bernE_split p a F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  have haR : a ∉ R := fun h => by simpa using Finset.mem_powerset.mp hR h
  have h1 : F (insert a R) = F R := by rw [hF R, Finset.erase_eq_of_notMem haR]
  rw [h1, eta_of_mem (Finset.mem_insert_self a R), eta_of_notMem haR]
  ring

lemma indep_const (a : W) (c : ℝ) : Indep a (fun _ : Finset W => c) := fun _ => rfl

lemma indep_eta {a h : W} (hne : h ≠ a) : Indep a (fun R : Finset W => eta R h) := by
  intro R
  simp [eta, hne]

lemma indep_xi (p : ℝ) {a h : W} (hne : h ≠ a) : Indep a (fun R : Finset W => xi p R h) := by
  intro R
  simp [xi, eta, hne]

lemma Indep.mul {a : W} {F G : Finset W → ℝ} (hF : Indep a F) (hG : Indep a G) :
    Indep a (fun R => F R * G R) := fun R => by
  show F _ * G _ = F _ * G _
  rw [hF R, hG R]

lemma Indep.comp {a : W} {F : Finset W → ℝ} (hF : Indep a F) (g : ℝ → ℝ) :
    Indep a (fun R => g (F R)) := fun R => by
  show g (F _) = g (F _)
  rw [hF R]

lemma indep_sum {ι : Type*} {a : W} (s : Finset ι) {F : ι → Finset W → ℝ}
    (hF : ∀ i ∈ s, Indep a (F i)) : Indep a (fun R => ∑ i ∈ s, F i R) := fun R =>
  Finset.sum_congr rfl fun i hi => hF i hi R

lemma bernE_xi_mul (p : ℝ) (a : W) {F : Finset W → ℝ} (hF : Indep a F) :
    bernE p (fun R => xi p R a * F R) = 0 := by
  have h : bernE p (fun R => xi p R a * F R) = (p * (1 - p) + (1 - p) * (0 - p)) * bernE p F :=
    bernE_indep p a (fun e => e - p) hF
  rw [h]
  ring

lemma bernE_xi_sq_mul (p : ℝ) (a : W) {F : Finset W → ℝ} (hF : Indep a F) :
    bernE p (fun R => xi p R a ^ 2 * F R) = p * (1 - p) * bernE p F := by
  have h : bernE p (fun R => xi p R a ^ 2 * F R)
      = (p * (1 - p) ^ 2 + (1 - p) * (0 - p) ^ 2) * bernE p F :=
    bernE_indep p a (fun e => (e - p) ^ 2) hF
  rw [h]
  ring

lemma bernE_eta_mul (p : ℝ) (a : W) {F : Finset W → ℝ} (hF : Indep a F) :
    bernE p (fun R => eta R a * F R) = p * bernE p F := by
  have h : bernE p (fun R => eta R a * F R) = (p * 1 + (1 - p) * 0) * bernE p F :=
    bernE_indep p a (fun e => e) hF
  rw [h]
  ring

/-! ### Exponential moments and even moments of a sum of centred indicators -/

lemma single_mgf {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : |s| ≤ 1) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) ≤ Real.exp (s ^ 2) := by
  have hy1 : |s * (1 - p)| ≤ 1 := by
    rw [abs_mul]
    have : |1 - p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |s| * |1 - p| ≤ 1 * 1 := mul_le_mul hs this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hy2 : |s * (0 - p)| ≤ 1 := by
    rw [abs_mul]
    have : |0 - p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |s| * |0 - p| ≤ 1 * 1 := mul_le_mul hs this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have e1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy1)).2
  have e2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy2)).2
  have hq : 0 ≤ 1 - p := by linarith
  calc p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p))
      ≤ p * (1 + s * (1 - p) + (s * (1 - p)) ^ 2)
        + (1 - p) * (1 + s * (0 - p) + (s * (0 - p)) ^ 2) := by
        gcongr <;> linarith
    _ = 1 + s ^ 2 * (p * (1 - p)) := by ring
    _ ≤ 1 + s ^ 2 := by
        have : p * (1 - p) ≤ 1 := by nlinarith
        nlinarith [sq_nonneg s]
    _ ≤ Real.exp (s ^ 2) := by linarith [Real.add_one_le_exp (s ^ 2)]

lemma bernE_exp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : W → ℝ) (S : Finset W)
    (hc : ∀ h ∈ S, |c h| ≤ 1) :
    bernE p (fun R => Real.exp (∑ h ∈ S, c h * xi p R h)) ≤ Real.exp (∑ h ∈ S, c h ^ 2) := by
  induction S using Finset.induction_on with
  | empty => simp [bernE_const]
  | insert a S ha ih =>
    have hind : Indep a (fun R : Finset W => Real.exp (∑ h ∈ S, c h * xi p R h)) := by
      refine Indep.comp (indep_sum S fun h hh => ?_) Real.exp
      exact Indep.mul (indep_const a (c h)) (indep_xi p (fun e => ha (e ▸ hh)))
    have e : (fun R : Finset W => Real.exp (∑ h ∈ insert a S, c h * xi p R h))
        = fun R => (fun e => Real.exp (c a * (e - p))) (eta R a)
            * Real.exp (∑ h ∈ S, c h * xi p R h) := by
      funext R
      rw [Finset.sum_insert ha, Real.exp_add]
      rfl
    have h2 : bernE p (fun R => (fun e => Real.exp (c a * (e - p))) (eta R a)
          * Real.exp (∑ h ∈ S, c h * xi p R h))
        = (p * Real.exp (c a * (1 - p)) + (1 - p) * Real.exp (c a * (0 - p)))
          * bernE p (fun R => Real.exp (∑ h ∈ S, c h * xi p R h)) :=
      bernE_indep p a (fun e => Real.exp (c a * (e - p))) hind
    rw [e, h2, Finset.sum_insert ha, Real.exp_add]
    refine mul_le_mul ?_ (ih fun h hh => hc h (Finset.mem_insert_of_mem hh))
      (bernE_nonneg hp0 hp1 fun R => (Real.exp_pos _).le) (Real.exp_pos _).le
    exact single_mgf hp0 hp1 (hc a (Finset.mem_insert_self a S))

lemma pow_le_factorial_mul_exp (y : ℝ) (a : ℕ) :
    y ^ (2 * a) ≤ ((2 * a).factorial : ℝ) * (Real.exp y + Real.exp (-y)) := by
  have h1 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) (2 * a)
  have hf : (0 : ℝ) < ((2 * a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h1
  have h2 : |y| ^ (2 * a) = y ^ (2 * a) := by
    rw [pow_mul, pow_mul, sq_abs]
  have h3 : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
    rcases abs_cases y with h | h
    · rw [h.1]; linarith [Real.exp_pos (-y)]
    · rw [h.1]; linarith [Real.exp_pos y]
  rw [h2] at h1
  calc y ^ (2 * a) ≤ Real.exp |y| * ((2 * a).factorial : ℝ) := h1
    _ ≤ (Real.exp y + Real.exp (-y)) * ((2 * a).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right h3 hf.le
    _ = _ := mul_comm _ _

/-- The constant of the moment bound of order `2a`. -/
noncomputable def Kmom (a : ℕ) : ℝ := 2 * Real.exp 1 * ((2 * a).factorial : ℝ)

lemma Kmom_pos (a : ℕ) : 0 < Kmom a := by
  unfold Kmom
  have : (0 : ℝ) < ((2 * a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have := Real.exp_pos 1
  positivity

/-- Even moments of a sum of centred indicators with coefficients in `[-1, 1]` and
`∑_{h ∈ S} c_h² ≤ N`, `N ≥ 1`: `𝔼 (∑_{h ∈ S} c_h ξ_h)^{2a} ≤ 2 e (2a)! N^a`. -/
lemma bernE_moment {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : W → ℝ) (S : Finset W)
    (hc : ∀ h ∈ S, |c h| ≤ 1) {N : ℝ} (hN : 1 ≤ N) (hS : ∑ h ∈ S, c h ^ 2 ≤ N) (a : ℕ) :
    bernE p (fun R => (∑ h ∈ S, c h * xi p R h) ^ (2 * a)) ≤ Kmom a * N ^ a := by
  have hN0 : 0 < N := by linarith
  set t : ℝ := (Real.sqrt N)⁻¹ with ht
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have ht0 : 0 < t := inv_pos.mpr hsq
  have ht2 : t ^ 2 = N⁻¹ := by
    rw [ht, inv_pow, Real.sq_sqrt hN0.le]
  have ht1 : t ≤ 1 := by
    rw [ht]
    apply inv_le_one_of_one_le₀
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hN
  have hf : (0 : ℝ) < ((2 * a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  -- the two exponential moments
  have hexp : ∀ s : ℝ, |s| = t →
      bernE p (fun R => Real.exp (s * ∑ h ∈ S, c h * xi p R h)) ≤ Real.exp 1 := by
    intro s hs
    have hcs : ∀ h ∈ S, |s * c h| ≤ 1 := by
      intro h hh
      rw [abs_mul, hs]
      calc t * |c h| ≤ 1 * 1 := mul_le_mul ht1 (hc h hh) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h1 := bernE_exp_le hp0 hp1 (fun h => s * c h) S hcs
    have e : (fun R : Finset W => Real.exp (s * ∑ h ∈ S, c h * xi p R h))
        = fun R => Real.exp (∑ h ∈ S, s * c h * xi p R h) := by
      funext R
      rw [Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun h _ => by ring)
    rw [e]
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    calc ∑ h ∈ S, (s * c h) ^ 2 = N⁻¹ * ∑ h ∈ S, c h ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [mul_pow, ← sq_abs s, hs, ht2]
      _ ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hN0.le)
      _ = 1 := inv_mul_cancel₀ hN0.ne'
  have hpt : ∀ R : Finset W, (∑ h ∈ S, c h * xi p R h) ^ (2 * a)
      ≤ N ^ a * ((2 * a).factorial : ℝ) * Real.exp (t * ∑ h ∈ S, c h * xi p R h)
        + N ^ a * ((2 * a).factorial : ℝ) * Real.exp (-t * ∑ h ∈ S, c h * xi p R h) := by
    intro R
    set X := ∑ h ∈ S, c h * xi p R h
    have h1 := pow_le_factorial_mul_exp (t * X) a
    have h2 : (t * X) ^ (2 * a) = (N ^ a)⁻¹ * X ^ (2 * a) := by
      rw [mul_pow, pow_mul t, ht2, inv_pow]
    rw [h2] at h1
    have hNa : 0 < N ^ a := pow_pos hN0 a
    have h3 : X ^ (2 * a) = N ^ a * ((N ^ a)⁻¹ * X ^ (2 * a)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hNa.ne', one_mul]
    rw [h3]
    calc N ^ a * ((N ^ a)⁻¹ * X ^ (2 * a))
        ≤ N ^ a * (((2 * a).factorial : ℝ) * (Real.exp (t * X) + Real.exp (-(t * X)))) :=
          mul_le_mul_of_nonneg_left h1 hNa.le
      _ = _ := by rw [neg_mul]; ring
  refine (bernE_mono hp0 hp1 hpt).trans ?_
  rw [bernE_add, bernE_const_mul, bernE_const_mul]
  have h1 := hexp t (abs_of_pos ht0)
  have h2 := hexp (-t) (by rw [abs_neg, abs_of_pos ht0])
  have hc0 : 0 ≤ N ^ a * ((2 * a).factorial : ℝ) := by positivity
  unfold Kmom
  nlinarith [mul_le_mul_of_nonneg_left h1 hc0, mul_le_mul_of_nonneg_left h2 hc0]

/-! ### Second moments -/

/-- `𝔼 [η_k (∑_{h ≠ k} c_h ξ_h)²] = p · p (1 - p) ∑_{h ≠ k} c_h²`. -/
lemma bernE_eta_mul_sq_sum (p : ℝ) (k : W) (c : W → ℝ) :
    bernE p (fun R => eta R k * (∑ h ∈ (Finset.univ : Finset W).erase k, c h * xi p R h) ^ 2)
      = p * (p * (1 - p)) * ∑ h ∈ (Finset.univ : Finset W).erase k, c h ^ 2 := by
  set S := (Finset.univ : Finset W).erase k with hS
  have e : (fun R : Finset W => eta R k * (∑ h ∈ S, c h * xi p R h) ^ 2)
      = fun R => ∑ h ∈ S, ∑ h' ∈ S, c h * c h' * (eta R k * (xi p R h * xi p R h')) := by
    funext R
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h' _ => by ring
  rw [e, bernE_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhk : h ≠ k := Finset.ne_of_mem_erase hh
  rw [bernE_sum, Finset.sum_eq_single h]
  · rw [bernE_const_mul]
    have e2 : (fun R : Finset W => eta R k * (xi p R h * xi p R h))
        = fun R => eta R k * (fun R => xi p R h ^ 2 * (fun _ => (1 : ℝ)) R) R := by
      funext R
      ring
    have hi : Indep k (fun R : Finset W => xi p R h ^ 2 * (fun _ => (1 : ℝ)) R) :=
      Indep.mul (Indep.comp (indep_xi p hhk) (fun x => x ^ 2)) (indep_const k 1)
    rw [e2, bernE_eta_mul p k hi, bernE_xi_sq_mul p h (indep_const h 1), bernE_const]
    ring
  · intro h' hh' hne
    have hh'k : h' ≠ k := Finset.ne_of_mem_erase hh'
    rw [bernE_const_mul]
    have e2 : (fun R : Finset W => eta R k * (xi p R h * xi p R h'))
        = fun R => xi p R h * (fun R => eta R k * xi p R h') R := by
      funext R
      ring
    have hi : Indep h (fun R : Finset W => eta R k * xi p R h') :=
      Indep.mul (indep_eta (Ne.symm hhk)) (indep_xi p hne)
    rw [e2, bernE_xi_mul p h hi, mul_zero]
  · intro hn
    exact absurd hh hn

/-- The fourth mixed moments of centred indicators: a product `ξ_i ξ_h ξ_{i'} ξ_{h'}` with
`i ≠ h`, `i' ≠ h'` has mean zero unless `{i, h} = {i', h'}`. -/
lemma bernE_four_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {i h i' h' : W} (hih : i ≠ h)
    (_hih' : i' ≠ h') :
    bernE p (fun R => xi p R i * xi p R h * (xi p R i' * xi p R h'))
      ≤ (if i = i' ∧ h = h' then 1 else 0) + (if i = h' ∧ h = i' then 1 else 0) := by
  have hrhs : (0 : ℝ) ≤ (if i = i' ∧ h = h' then 1 else 0) + (if i = h' ∧ h = i' then 1 else 0) := by
    split_ifs <;> norm_num
  have hle1 : bernE p (fun R => xi p R i * xi p R h * (xi p R i' * xi p R h')) ≤ 1 := by
    refine bernE_le_const hp0 hp1 fun R => ?_
    have a1 := abs_xi_le_one hp0 hp1 R i
    have a2 := abs_xi_le_one hp0 hp1 R h
    have a3 := abs_xi_le_one hp0 hp1 R i'
    have a4 := abs_xi_le_one hp0 hp1 R h'
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have b1 : |xi p R i| * |xi p R h| ≤ 1 := by
      calc |xi p R i| * |xi p R h| ≤ 1 * 1 := mul_le_mul a1 a2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have b2 : |xi p R i'| * |xi p R h'| ≤ 1 := by
      calc |xi p R i'| * |xi p R h'| ≤ 1 * 1 := mul_le_mul a3 a4 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |xi p R i| * |xi p R h| * (|xi p R i'| * |xi p R h'|) ≤ 1 * 1 :=
          mul_le_mul b1 b2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  by_cases hi : i = i' ∨ i = h'
  · by_cases hh : h = i' ∨ h = h'
    · rcases hi with hi | hi <;> rcases hh with hh | hh
      · exact absurd (hi.trans hh.symm) hih
      · rw [ite_eq_left (⟨hi, hh⟩ : i = i' ∧ h = h')]
        split_ifs <;> linarith
      · rw [ite_eq_left (⟨hi, hh⟩ : i = h' ∧ h = i')]
        split_ifs <;> linarith
      · exact absurd (hi.trans hh.symm) hih
    · push Not at hh
      have e2 : (fun R : Finset W => xi p R i * xi p R h * (xi p R i' * xi p R h'))
          = fun R => xi p R h * (fun R => xi p R i * (xi p R i' * xi p R h')) R := by
        funext R
        ring
      have hind : Indep h (fun R : Finset W => xi p R i * (xi p R i' * xi p R h')) :=
        Indep.mul (indep_xi p hih) (Indep.mul (indep_xi p (Ne.symm hh.1))
          (indep_xi p (Ne.symm hh.2)))
      rw [e2, bernE_xi_mul p h hind]
      exact hrhs
  · push Not at hi
    have e2 : (fun R : Finset W => xi p R i * xi p R h * (xi p R i' * xi p R h'))
        = fun R => xi p R i * (fun R => xi p R h * (xi p R i' * xi p R h')) R := by
      funext R
      ring
    have hind : Indep i (fun R : Finset W => xi p R h * (xi p R i' * xi p R h')) :=
      Indep.mul (indep_xi p (Ne.symm hih)) (Indep.mul (indep_xi p (Ne.symm hi.1))
        (indep_xi p (Ne.symm hi.2)))
    rw [e2, bernE_xi_mul p i hind]
    exact hrhs

/-- The second moment of a quadratic form in the centred indicators with nonnegative
coefficients and zero diagonal. -/
lemma bernE_quad_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : W → W → ℝ)
    (ha0 : ∀ i h, 0 ≤ a i h) (hdiag : ∀ i, a i i = 0) :
    bernE p (fun R => (∑ i, ∑ h, a i h * (xi p R i * xi p R h)) ^ 2)
      ≤ ∑ i, ∑ h, (a i h ^ 2 + a i h * a h i) := by
  have e : (fun R : Finset W => (∑ i, ∑ h, a i h * (xi p R i * xi p R h)) ^ 2)
      = fun R => ∑ i, ∑ h, ∑ i', ∑ h', a i h * a i' h'
          * (xi p R i * xi p R h * (xi p R i' * xi p R h')) := by
    funext R
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr rfl fun i' _ => ?_
    exact Finset.sum_congr rfl fun h' _ => by ring
  rw [e, bernE_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [bernE_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [bernE_sum]
  have key : ∀ i' h', bernE p (fun R => a i h * a i' h'
        * (xi p R i * xi p R h * (xi p R i' * xi p R h')))
      ≤ a i h * a i' h' * ((if i = i' ∧ h = h' then 1 else 0)
          + (if i = h' ∧ h = i' then 1 else 0)) := by
    intro i' h'
    rw [bernE_const_mul]
    by_cases h1 : i = h
    · rw [h1, hdiag]
      simp
    by_cases h2 : i' = h'
    · rw [h2, hdiag]
      simp
    exact mul_le_mul_of_nonneg_left (bernE_four_le hp0 hp1 h1 h2)
      (mul_nonneg (ha0 _ _) (ha0 _ _))
  calc ∑ i', bernE p (fun R => ∑ h', a i h * a i' h'
          * (xi p R i * xi p R h * (xi p R i' * xi p R h')))
      = ∑ i', ∑ h', bernE p (fun R => a i h * a i' h'
          * (xi p R i * xi p R h * (xi p R i' * xi p R h'))) :=
        Finset.sum_congr rfl fun i' _ => bernE_sum _ _ _
    _ ≤ ∑ i', ∑ h', a i h * a i' h' * ((if i = i' ∧ h = h' then 1 else 0)
          + (if i = h' ∧ h = i' then 1 else 0)) :=
        Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun h' _ => key i' h'
    _ = a i h ^ 2 + a i h * a h i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single i, Finset.sum_eq_single h]
          · simp [sq]
          · intro h' _ hne
            simp [Ne.symm hne]
          · simp
          · intro i' _ hne
            refine Finset.sum_eq_zero fun h' _ => ?_
            simp [Ne.symm hne]
          · simp
        · rw [Finset.sum_eq_single h, Finset.sum_eq_single i]
          · simp
          · intro h' _ hne
            simp [Ne.symm hne]
          · simp
          · intro i' _ hne
            refine Finset.sum_eq_zero fun h' _ => ?_
            simp [Ne.symm hne]
          · simp

end Column

end Fixed

end UpperMatching
