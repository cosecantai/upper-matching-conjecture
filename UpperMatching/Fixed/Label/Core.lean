import UpperMatching.Fixed.Label.Linear
import UpperMatching.Fixed.Label.Mode
import UpperMatching.Fixed.Label.Slope

/-!
# Section 6.3 (Lemma 6.4): the lower bound for `J(p)` from one near-unit mode

`proof.md` 711–727.  The three ingredients

* `two_mul_card_small_lt` (most witnesses have a large slope),
* `bernE_labelV_le` (`𝔼 V ≤ 2 p X + O_p(1)`),
* `bernE_labelD_sub_le` (`D` is a linear statistic up to `O_p(1)` in mean),

are combined with the label cost `𝔼|D| ≤ C₁ (√(J 𝔼V) + J)`:

* `revealE_abs_labelD_ge`: `𝔼|D| ≥ √(p (1 - p) s₀) / 4 - O_p(1)` when at least half of the
  witnesses have slope at least `s₀` (second and fourth moments of the linear statistic);
* `final_numeric`: the scalar inequality giving `J ≥ 1 / (5184 C₁²)`;
* `revealJ_ge_of_mode`: the bound `J(p) ≥ 1 / (5184 C₁²)` for all `p ∈ [p₀, 1/2]`, with explicit
  thresholds (`errConst`, `varConst`, `energyThreshold`).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label

section Core

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

lemma revealE_eq (Ω : Finset (Equiv.Perm W)) (p : ℝ) (F : Equiv.Perm W → Finset W → ℝ) :
    revealE Ω p F = ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, bernE p (F σ) := by
  unfold revealE
  rw [bernE_const_mul, Reveal.bernE_sum]

lemma revealE_le_of_forall {Ω : Finset (Equiv.Perm W)} (hne : Ω.Nonempty) {p : ℝ}
    {F : Equiv.Perm W → Finset W → ℝ} {c : ℝ} (h : ∀ σ ∈ Ω, bernE p (F σ) ≤ c) :
    revealE Ω p F ≤ c := by
  have hc : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hne
  rw [revealE_eq, inv_mul_le_iff₀ hc]
  calc ∑ σ ∈ Ω, bernE p (F σ) ≤ ∑ _σ ∈ Ω, c := Finset.sum_le_sum h
    _ = (Ω.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The first absolute moment of the linear statistic for a witness of large slope. -/
lemma bernE_abs_lin_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : W → ℝ} (hc : ∀ h, |c h| ≤ 2)
    {s₀ : ℝ} (hs₀ : 4 ≤ p * (1 - p) * s₀) (hS : s₀ ≤ ∑ h, c h ^ 2) :
    Real.sqrt (p * (1 - p) * s₀) / 2 ≤ bernE p (fun R => |lin p c Finset.univ R|) := by
  have hv : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  set m := p * (1 - p) * ∑ h, c h ^ 2 with hm
  have hm4 : 4 ≤ m := hs₀.trans (mul_le_mul_of_nonneg_left hS hv)
  have h2 : bernE p (fun R => lin p c Finset.univ R ^ 2) = m := bernE_lin_sq p c Finset.univ
  have hc4 : ∑ h, c h ^ 4 ≤ 4 * ∑ h, c h ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    have h1 := abs_le.1 (hc h)
    have h3 : c h ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (c h)]
  have h4 : bernE p (fun R => lin p c Finset.univ R ^ 4) ≤ 4 * m ^ 2 := by
    refine (bernE_lin_four_le hp0 hp1 c Finset.univ).trans ?_
    have h5 := mul_le_mul_of_nonneg_left hc4 hv
    have h6 : p * (1 - p) * (4 * ∑ h, c h ^ 2) = 4 * m := by rw [hm]; ring
    nlinarith
  have h7 := bernE_abs_ge_half_sqrt hp0 hp1 (lin p c Finset.univ) (by linarith) h2 h4
  refine le_trans ?_ h7
  have : Real.sqrt (p * (1 - p) * s₀) ≤ Real.sqrt m :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS hv)
  linarith

/-- `𝔼|D| ≥ √(p (1 - p) s₀) / 4 - O_p(1)` when at least half of the witnesses have slope at
least `s₀`. -/
theorem revealE_abs_labelD_ge {Ω : Finset (Equiv.Perm W)} (hne : Ω.Nonempty)
    (hΩ : Ω ⊆ suppPerms H) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {d C κ : ℕ}
    (hpd : 1 ≤ p * (d : ℝ)) (hCd : 4 * C ≤ d) (hC2 : C ^ 2 ≤ d)
    (hcard : Fintype.card W ≤ κ * d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    {f a b : W → ℝ} (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1) (hb1 : ∀ j, |b j| ≤ 1)
    (haf : ∀ i, (H.degree i : ℝ) * a i = ∑ j ∈ H.neighborFinset i, f j) {β₁ β₂ : ℝ}
    (hβ : 0 ≤ β₁) (hb : ∀ j, |∑ i ∈ H.neighborFinset j, a i - (d : ℝ) * b j| ≤ β₁)
    (hsum : |∑ i, a i - ∑ j, f j| ≤ β₂) {s₀ : ℝ} (hs₀ : 4 ≤ p * (1 - p) * s₀)
    (hhalf : Ω.card ≤ 2 * (Ω.filter fun σ => s₀ ≤ ∑ i, (a i - b (σ i)) ^ 2).card) :
    Real.sqrt (p * (1 - p) * s₀) / 4
        - (β₂ + (κ : ℝ) * ((C : ℝ) + β₁) + 10 * (κ : ℝ) / p + Real.sqrt (8 * (κ : ℝ))
          + 2048 * (κ : ℝ) / p ^ 2)
      ≤ revealE Ω p (fun σ R => |labelD H σ R f|) := by
  set Err := β₂ + (κ : ℝ) * ((C : ℝ) + β₁) + 10 * (κ : ℝ) / p + Real.sqrt (8 * (κ : ℝ))
          + 2048 * (κ : ℝ) / p ^ 2 with hErr
  set r := Real.sqrt (p * (1 - p) * s₀) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hcpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hne
  have hc2 : ∀ σ : Equiv.Perm W, ∀ h, |a h - b (σ h)| ≤ 2 := by
    intro σ h
    have h1 := abs_le.1 (ha h)
    have h2 := abs_le.1 (hb1 (σ h))
    rw [abs_le]
    constructor <;> linarith
  -- each witness
  have key : ∀ σ ∈ Ω, (if s₀ ≤ ∑ i, (a i - b (σ i)) ^ 2 then r / 2 else 0) - Err
      ≤ bernE p (fun R => |labelD H σ R f|) := by
    intro σ hσ
    have h1 := bernE_labelD_sub_le H hp0 hp1 hpd hCd hC2 hcard hdeg (hΩ hσ) hf ha haf hβ hb hsum
    have h2 : bernE p (fun R => |lin p (fun h => a h - b (σ h)) Finset.univ R|)
        ≤ bernE p (fun R => |labelD H σ R f|)
          + bernE p (fun R => |labelD H σ R f
              - lin p (fun h => a h - b (σ h)) Finset.univ R|) := by
      rw [← bernE_add]
      refine bernE_mono hp0.le hp1 fun R => ?_
      have h3 := abs_sub_abs_le_abs_sub (lin p (fun h => a h - b (σ h)) Finset.univ R)
        (labelD H σ R f)
      rw [abs_sub_comm] at h3
      linarith
    have h4 : (if s₀ ≤ ∑ i, (a i - b (σ i)) ^ 2 then r / 2 else 0)
        ≤ bernE p (fun R => |lin p (fun h => a h - b (σ h)) Finset.univ R|) := by
      split_ifs with hS
      · exact bernE_abs_lin_ge hp0.le hp1 (hc2 σ) hs₀ hS
      · exact bernE_nonneg hp0.le hp1 fun R => abs_nonneg _
    linarith
  rw [revealE_eq, le_inv_mul_iff₀ hcpos]
  have h5 : ∑ σ ∈ Ω, ((if s₀ ≤ ∑ i, (a i - b (σ i)) ^ 2 then r / 2 else 0) - Err)
      ≤ ∑ σ ∈ Ω, bernE p (fun R => |labelD H σ R f|) := Finset.sum_le_sum key
  refine le_trans ?_ h5
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have h6 : (Ω.card : ℝ) ≤ 2 * ((Ω.filter fun σ => s₀ ≤ ∑ i, (a i - b (σ i)) ^ 2).card : ℝ) := by
    exact_mod_cast hhalf
  nlinarith

/-- The scalar inequality at the end of the proof of Lemma 6.4. -/
lemma final_numeric {J EV LD t C₁ : ℝ} (hJ : 0 ≤ J) (hC : 1 ≤ C₁) (ht : 1 ≤ t)
    (hEV : EV ≤ 4 * t ^ 2) (hLD : t / 24 ≤ LD)
    (hcost : LD ≤ C₁ * (Real.sqrt (J * EV) + J)) : 1 / (5184 * C₁ ^ 2) ≤ J := by
  by_contra hcon
  rw [not_le] at hcon
  set s := Real.sqrt J with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = J := Real.sq_sqrt hJ
  have hC0 : 0 < C₁ := by linarith
  have hs1 : s < 1 / (72 * C₁) := by
    rw [hs, Real.sqrt_lt' (by positivity)]
    have e : (1 / (72 * C₁)) ^ 2 = 1 / (5184 * C₁ ^ 2) := by
      field_simp
      ring
    rw [e]
    exact hcon
  have h1 : Real.sqrt (J * EV) ≤ 2 * s * t := by
    rw [Real.sqrt_le_left (by positivity)]
    calc J * EV ≤ J * (4 * t ^ 2) := mul_le_mul_of_nonneg_left hEV hJ
      _ = (2 * s * t) ^ 2 := by rw [← hss]; ring
  have h2 : C₁ * s < 1 / 72 := by
    have h := mul_lt_mul_of_pos_left hs1 hC0
    have e : C₁ * (1 / (72 * C₁)) = 1 / 72 := by
      field_simp
    linarith
  have h3 : s ≤ 1 := by
    have : 1 / (72 * C₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have h4 : J ≤ s * t := by
    rw [← hss]
    nlinarith
  have h5 : C₁ * (Real.sqrt (J * EV) + J) ≤ C₁ * (3 * s * t) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0.le
  have h6 : C₁ * (3 * s * t) < t / 24 := by
    have h7 : C₁ * s * t < 1 / 72 * t := mul_lt_mul_of_pos_right h2 (by linarith)
    linarith
  linarith

/-! ### The constants -/

/-- The bound for `𝔼|D - linear statistic|` on `[p₀, 1/2]`. -/
noncomputable def errConst (κ C : ℕ) (p₀ : ℝ) : ℝ :=
  3 * (κ : ℝ) * (C : ℝ) + (κ : ℝ) * ((C : ℝ) + 2 * (C : ℝ)) + 10 * (κ : ℝ) / p₀
    + Real.sqrt (8 * (κ : ℝ)) + 2048 * (κ : ℝ) / p₀ ^ 2

/-- The additive constant in the bound for `𝔼 V` on `[p₀, 1/2]`. -/
noncomputable def varConst (κ : ℕ) (p₀ : ℝ) : ℝ := 8 * (κ : ℝ) + 4096 * (κ : ℝ) / p₀ ^ 2

/-- The size of `∑ P_{ij} (f_j - a_i)²` above which the argument applies. -/
noncomputable def energyThreshold (κ C : ℕ) (B p₀ : ℝ) : ℝ :=
  1536 * (|B| + 1) + 32 / p₀ + 576 * errConst κ C p₀ ^ 2 / p₀ + varConst κ p₀ / p₀

lemma errConst_nonneg (κ C : ℕ) {p₀ : ℝ} (hp₀ : 0 < p₀) : 0 ≤ errConst κ C p₀ := by
  unfold errConst
  have := Real.sqrt_nonneg (8 * (κ : ℝ))
  positivity

lemma varConst_nonneg (κ : ℕ) {p₀ : ℝ} (hp₀ : 0 < p₀) : 0 ≤ varConst κ p₀ := by
  unfold varConst
  positivity

end Core

end Label

end Fixed

end UpperMatching
