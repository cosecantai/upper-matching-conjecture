import UpperMatching.Fixed.Label.Setup

/-!
# Section 6.3 (Lemma 6.4): the linearization of `D`, second estimate of (D.7)

For a supported permutation `σ`, labels `|f_j| ≤ 1`, row averages `a_i = ∑_j P_{ij} f_j` and any
`b` with `∑_{i ∼ j} a_i = d b_j + O(1)`:

`D = ∑_h ξ_h (a_h - b_{σ h}) + E`, `𝔼 |E| = O_p(1)`   (`bernE_labelD_sub_le`),

uniformly in `σ` (`proof.md` 713, 719–725).  With `Z_i = ∑_{h ∈ N_i} (f_{σ h} - a_i) ξ_h`:

`D = ∑_i η_i (a_i - f_{σ i}) + ∑_i η_i Z_i / s_i`   (`labelD_eq_zed`),
`η_i / s_i = 1/d + ξ_i / (p d) + η_i (1 / s_i - 1 / (p d))`.

The error terms are a bounded constant, a linear form with coefficients `O(1/d)`, the quadratic
form `∑_i ξ_i Z_i / (p d)` (second moment, `bernE_quad_sq_le`) and
`∑_i η_i Z_i (1 / s_i - 1 / (p d))` (Cauchy–Schwarz off the bad event of row `i`, Markov with
fourth moments on it).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label

section Linear

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- `Z_i = ∑_{h ∈ N_i} (f_{σ h} - a_i) ξ_h`. -/
noncomputable def zed (p : ℝ) (σ : Equiv.Perm W) (f a : W → ℝ) (i : W) (R : Finset W) : ℝ :=
  lin p (fun h => f (σ h) - a i) (Reveal.nbrRows H σ i) R

lemma zed_eq (p : ℝ) (σ : Equiv.Perm W) {f a : W → ℝ}
    (haf : ∀ i, (H.degree i : ℝ) * a i = ∑ j ∈ H.neighborFinset i, f j) (i : W)
    (R : Finset W) :
    zed H p σ f a i R
      = ∑ h ∈ R ∩ Reveal.nbrRows H σ i, f (σ h) - (revealS H σ R i : ℝ) * a i := by
  unfold zed lin
  have h1 : ∀ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) * xi p R h
      = eta R h * f (σ h) - eta R h * a i - p * (f (σ h) - a i) := fun h _ => by
    rw [eta_eq p R h]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← sum_inter_eq_sum_eta, ← Finset.sum_mul, ← revealS_cast, ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_nbrRows H σ i f, Finset.sum_const, Reveal.card_nbrRows,
    nsmul_eq_mul, ← haf i]
  ring

lemma labelD_eq_zed (p : ℝ) {σ : Equiv.Perm W} (hσ : σ ∈ suppPerms H) {f a : W → ℝ}
    (haf : ∀ i, (H.degree i : ℝ) * a i = ∑ j ∈ H.neighborFinset i, f j) (R : Finset W) :
    labelD H σ R f
      = ∑ i, eta R i * (a i - f (σ i))
        + ∑ i, eta R i * ((revealS H σ R i : ℝ))⁻¹ * zed H p σ f a i R := by
  unfold labelD
  rw [sum_eq_sum_eta, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · have hs := one_le_revealS H hσ hi
    have hs0 : (revealS H σ R i : ℝ) ≠ 0 := by linarith
    rw [labelG_eq, zed_eq H p σ haf]
    field_simp
    ring
  · have he : eta R i = 0 := by simp [eta, hi]
    rw [he]
    ring

lemma neighbor_sum_eq (j : W) (φ : W → ℝ) :
    ∑ i, (if H.Adj i j then φ i else 0) = ∑ i ∈ H.neighborFinset j, φ i := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]

lemma sum_zed (p : ℝ) (σ : Equiv.Perm W) (f a : W → ℝ) (R : Finset W) :
    ∑ i, zed H p σ f a i R
      = ∑ h, xi p R h * ((H.degree (σ h) : ℝ) * f (σ h)
          - ∑ i ∈ H.neighborFinset (σ h), a i) := by
  unfold zed lin
  have h1 : ∀ i, ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) * xi p R h
      = ∑ h, if H.Adj i (σ h) then (f (σ h) - a i) * xi p R h else 0 := by
    intro i
    unfold Reveal.nbrRows
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [neighbor_sum_eq H (σ h) (fun i => (f (σ h) - a i) * xi p R h), ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul]
  ring

/-- The coefficients of the linear error term. -/
noncomputable def errc (d : ℕ) (σ : Equiv.Perm W) (f a b : W → ℝ) (h : W) : ℝ :=
  ((H.degree (σ h) : ℝ) / (d : ℝ) - 1) * f (σ h)
    - (∑ i ∈ H.neighborFinset (σ h), a i - (d : ℝ) * b (σ h)) / (d : ℝ)

/-- The decomposition of `D` into the linear statistic and four error terms. -/
lemma labelD_sub_eq {p : ℝ} (hp : p ≠ 0) {d : ℕ} (hd : (d : ℝ) ≠ 0) {σ : Equiv.Perm W}
    (hσ : σ ∈ suppPerms H) {f a : W → ℝ} (b : W → ℝ)
    (haf : ∀ i, (H.degree i : ℝ) * a i = ∑ j ∈ H.neighborFinset i, f j) (R : Finset W) :
    labelD H σ R f - lin p (fun h => a h - b (σ h)) Finset.univ R
      = p * (∑ i, a i - ∑ j, f j) + lin p (errc H d σ f a b) Finset.univ R
        + (p * (d : ℝ))⁻¹ * ∑ i, xi p R i * zed H p σ f a i R
        + ∑ i, eta R i * zed H p σ f a i R
            * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹) := by
  rw [labelD_eq_zed H p hσ haf R]
  have t1 : ∑ i, eta R i * (a i - f (σ i))
      = ∑ i, (a i - f (σ i)) * xi p R i + p * (∑ i, a i - ∑ j, f j) := by
    rw [← Equiv.sum_comp σ f, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eta_eq p R i]
    ring
  have t2 : ∑ i, eta R i * ((revealS H σ R i : ℝ))⁻¹ * zed H p σ f a i R
      = ((d : ℝ))⁻¹ * ∑ i, zed H p σ f a i R
        + (p * (d : ℝ))⁻¹ * ∑ i, xi p R i * zed H p σ f a i R
        + ∑ i, eta R i * zed H p σ f a i R
            * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eta_eq p R i]
    field_simp
    ring
  have t3 : lin p (errc H d σ f a b) Finset.univ R
      = ∑ i, (a i - f (σ i)) * xi p R i + ((d : ℝ))⁻¹ * ∑ i, zed H p σ f a i R
        - lin p (fun h => a h - b (σ h)) Finset.univ R := by
    rw [sum_zed]
    unfold lin
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold errc
    field_simp
    ring
  rw [t1, t2, t3]
  ring

/-! ### Moments of `Z_i` and `s_i` -/

lemma abs_sub_le_two {f a : W → ℝ} (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1) (j i : W) :
    |f j - a i| ≤ 2 := by
  have h1 := abs_le.1 (hf j)
  have h2 := abs_le.1 (ha i)
  rw [abs_le]
  constructor <;> linarith

lemma abs_zed_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d C : ℕ}
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (σ : Equiv.Perm W) {f a : W → ℝ}
    (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1) (i : W) (R : Finset W) :
    |zed H p σ f a i R| ≤ 2 * (d : ℝ) := by
  unfold zed
  refine (abs_lin_le hp0 hp1 _ _ R).trans ?_
  have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
  calc ∑ h ∈ Reveal.nbrRows H σ i, |f (σ h) - a i|
      ≤ ∑ h ∈ Reveal.nbrRows H σ i, (2 : ℝ) :=
        Finset.sum_le_sum fun h _ => abs_sub_le_two hf ha (σ h) i
    _ = 2 * (H.degree i : ℝ) := by
      rw [Finset.sum_const, Reveal.card_nbrRows, nsmul_eq_mul]
      ring
    _ ≤ 2 * (d : ℝ) := by linarith

lemma bernE_zed_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d C : ℕ}
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (σ : Equiv.Perm W) {f a : W → ℝ}
    (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1) (i : W) :
    bernE p (fun R => zed H p σ f a i R ^ 2) ≤ 4 * (p * (d : ℝ)) := by
  unfold zed
  rw [bernE_lin_sq]
  have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
  have h1 : ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2 ≤ 4 * (d : ℝ) := by
    calc ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
        ≤ ∑ h ∈ Reveal.nbrRows H σ i, (4 : ℝ) := Finset.sum_le_sum fun h _ => by
          have := abs_le.1 (abs_sub_le_two hf ha (σ h) i)
          nlinarith
      _ = 4 * (H.degree i : ℝ) := by
        rw [Finset.sum_const, Reveal.card_nbrRows, nsmul_eq_mul]
        ring
      _ ≤ 4 * (d : ℝ) := by linarith
  have h0 : 0 ≤ ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2 :=
    Finset.sum_nonneg fun h _ => sq_nonneg _
  have hv : p * (1 - p) ≤ p := by nlinarith
  have hv0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  calc p * (1 - p) * ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
      ≤ p * ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2 :=
        mul_le_mul_of_nonneg_right hv h0
    _ ≤ p * (4 * (d : ℝ)) := mul_le_mul_of_nonneg_left h1 hp0
    _ = 4 * (p * (d : ℝ)) := by ring

lemma bernE_revealS_sub_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d C : ℕ}
    (hC2 : C ^ 2 ≤ d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (σ : Equiv.Perm W) (i : W) :
    bernE p (fun R => ((revealS H σ R i : ℝ) - p * (d : ℝ)) ^ 2) ≤ 4 * (p * (d : ℝ)) := by
  have hdi : (d : ℝ) ≤ (H.degree i : ℝ) + C := by exact_mod_cast (hdeg i).1
  have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
  have hC2' : (C : ℝ) ^ 2 ≤ d := by exact_mod_cast hC2
  have hdi0 : (0 : ℝ) ≤ (H.degree i : ℝ) := Nat.cast_nonneg _
  have h1 : bernE p (fun R => ((revealS H σ R i : ℝ) - p * (d : ℝ)) ^ 2)
      ≤ bernE p (fun R => 2 * lin p (fun _ => 1) (Reveal.nbrRows H σ i) R ^ 2
          + 2 * (p * ((d : ℝ) - (H.degree i : ℝ))) ^ 2) := by
    refine bernE_mono hp0 hp1 fun R => ?_
    rw [revealS_eq_lin H p σ R i]
    nlinarith [sq_nonneg (lin p (fun _ => 1) (Reveal.nbrRows H σ i) R
      + p * ((d : ℝ) - (H.degree i : ℝ)))]
  refine h1.trans ?_
  rw [bernE_add, bernE_const_mul, bernE_const, bernE_lin_sq]
  simp only [one_pow, Finset.sum_const, Reveal.card_nbrRows, nsmul_eq_mul, mul_one]
  have hv : p * (1 - p) ≤ p := by nlinarith
  have h2 : p * (1 - p) * (H.degree i : ℝ) ≤ p * (d : ℝ) :=
    (mul_le_mul_of_nonneg_right hv hdi0).trans (mul_le_mul_of_nonneg_left hdi' hp0)
  have h3 : ((d : ℝ) - (H.degree i : ℝ)) ^ 2 ≤ (C : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : (p * ((d : ℝ) - (H.degree i : ℝ))) ^ 2 ≤ p * (d : ℝ) := by
    rw [mul_pow]
    have h5 : p ^ 2 ≤ p := by nlinarith
    exact mul_le_mul h5 (h3.trans hC2') (sq_nonneg _) hp0
  linarith

/-- The error from replacing `1 / s_i` by `1 / (p d)`, pointwise. -/
lemma eta_zed_inv_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {d C : ℕ} (hpd : 1 ≤ p * (d : ℝ))
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) {σ : Equiv.Perm W}
    (hσ : σ ∈ suppPerms H) {f a : W → ℝ} (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1)
    (i : W) (R : Finset W) :
    |eta R i * zed H p σ f a i R * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹)|
      ≤ 2 / (p * (d : ℝ)) ^ 2
          * (|zed H p σ f a i R| * |(revealS H σ R i : ℝ) - p * (d : ℝ)|)
        + 2 * (d : ℝ) * bad H p d σ i R := by
  have hpd0 : 0 < p * (d : ℝ) := by linarith
  have hZ := abs_zed_le H hp0.le hp1 hdeg σ hf ha i R
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hnn : 0 ≤ 2 / (p * (d : ℝ)) ^ 2
      * (|zed H p σ f a i R| * |(revealS H σ R i : ℝ) - p * (d : ℝ)|) := by positivity
  by_cases hi : i ∈ R
  · have hs := one_le_revealS H hσ hi
    have hs0 : (0 : ℝ) < (revealS H σ R i : ℝ) := by linarith
    have he : eta R i = 1 := by simp [eta, hi]
    rw [he, one_mul, abs_mul]
    unfold bad
    split_ifs with hb
    · have h1 : ((revealS H σ R i : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
      have h2 : (p * (d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpd
      have h3 : 0 < ((revealS H σ R i : ℝ))⁻¹ := inv_pos.2 hs0
      have h4 : 0 < (p * (d : ℝ))⁻¹ := inv_pos.2 hpd0
      have h5 : |((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have h6 := mul_le_mul hZ h5 (abs_nonneg _) (by positivity)
      linarith
    · rw [not_lt] at hb
      have h1 : ((revealS H σ R i : ℝ))⁻¹ ≤ 2 / (p * (d : ℝ)) := by
        rw [inv_le_comm₀ hs0 (by positivity), inv_div]
        exact hb
      have e1 : ((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹
          = (p * (d : ℝ) - (revealS H σ R i : ℝ))
            * (((revealS H σ R i : ℝ))⁻¹ * (p * (d : ℝ))⁻¹) := by
        have hdne : (d : ℝ) ≠ 0 := by
          rintro h0
          rw [h0] at hpd0
          simp at hpd0
        field_simp
      have h2 : |((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹|
          ≤ |(revealS H σ R i : ℝ) - p * (d : ℝ)| * (2 / (p * (d : ℝ)) ^ 2) := by
        rw [e1, abs_mul, abs_sub_comm,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((revealS H σ R i : ℝ))⁻¹ * (p * (d : ℝ))⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ((revealS H σ R i : ℝ))⁻¹ * (p * (d : ℝ))⁻¹
            ≤ 2 / (p * (d : ℝ)) * (p * (d : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 / (p * (d : ℝ)) ^ 2 := by
            field_simp
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (zed H p σ f a i R))
      simp only [mul_zero, add_zero]
      refine h3.trans (le_of_eq ?_)
      ring
  · have he : eta R i = 0 := by simp [eta, hi]
    rw [he]
    simp only [zero_mul, abs_zero]
    have := bad_nonneg H p d σ i R
    positivity

lemma bernE_eta_zed_inv_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {d C : ℕ}
    (hpd : 1 ≤ p * (d : ℝ)) (hCd : 4 * C ≤ d) (hC2 : C ^ 2 ≤ d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) {σ : Equiv.Perm W}
    (hσ : σ ∈ suppPerms H) {f a : W → ℝ} (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1)
    (i : W) :
    bernE p (fun R =>
        |eta R i * zed H p σ f a i R * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹)|)
      ≤ 8 / (p * (d : ℝ)) + 2048 / (p ^ 2 * (d : ℝ)) := by
  have hpd0 : 0 < p * (d : ℝ) := by linarith
  have hd0 : (0 : ℝ) < d := by
    by_contra hc
    have : (d : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at hpd0
    simp at hpd0
  have h1 := bernE_mono hp0.le hp1 (eta_zed_inv_le H hp0 hp1 hpd hdeg hσ hf ha i)
  refine h1.trans ?_
  rw [bernE_add, bernE_const_mul, bernE_const_mul]
  have h2 := bernE_abs_mul_le_sqrt hp0.le hp1 (zed H p σ f a i)
    (fun R => (revealS H σ R i : ℝ) - p * (d : ℝ))
  have h3 := bernE_zed_sq_le H hp0.le hp1 hdeg σ hf ha i
  have h4 := bernE_revealS_sub_sq_le H hp0.le hp1 hC2 hdeg σ i
  have h5 : Real.sqrt (bernE p (fun R => zed H p σ f a i R ^ 2)
      * bernE p (fun R => ((revealS H σ R i : ℝ) - p * (d : ℝ)) ^ 2)) ≤ 4 * (p * (d : ℝ)) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h6 : 0 ≤ bernE p (fun R => ((revealS H σ R i : ℝ) - p * (d : ℝ)) ^ 2) :=
      bernE_nonneg hp0.le hp1 fun R => sq_nonneg _
    calc bernE p (fun R => zed H p σ f a i R ^ 2)
          * bernE p (fun R => ((revealS H σ R i : ℝ) - p * (d : ℝ)) ^ 2)
        ≤ 4 * (p * (d : ℝ)) * (4 * (p * (d : ℝ))) :=
          mul_le_mul h3 h4 h6 (by positivity)
      _ = (4 * (p * (d : ℝ))) ^ 2 := by ring
  have h7 := bernE_bad_le H hp0 hp1 hpd hCd hdeg σ i
  have h8 : 2 / (p * (d : ℝ)) ^ 2 * bernE p (fun R =>
      |zed H p σ f a i R| * |(revealS H σ R i : ℝ) - p * (d : ℝ)|)
      ≤ 2 / (p * (d : ℝ)) ^ 2 * (4 * (p * (d : ℝ))) :=
    mul_le_mul_of_nonneg_left (h2.trans h5) (by positivity)
  have h9 : 2 * (d : ℝ) * bernE p (bad H p d σ i) ≤ 2 * (d : ℝ) * (1024 / (p * (d : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have e1 : 2 / (p * (d : ℝ)) ^ 2 * (4 * (p * (d : ℝ))) = 8 / (p * (d : ℝ)) := by
    field_simp
    ring
  have e2 : 2 * (d : ℝ) * (1024 / (p * (d : ℝ)) ^ 2) = 2048 / (p ^ 2 * (d : ℝ)) := by
    field_simp
    ring
  linarith

/-! ### The quadratic form `∑_i ξ_i Z_i` -/

/-- The off-diagonal coefficients of `∑_i ξ_i Z_i`. -/
noncomputable def offc (σ : Equiv.Perm W) (f a : W → ℝ) (i h : W) : ℝ :=
  if h ∈ Reveal.nbrRows H σ i ∧ h ≠ i then f (σ h) - a i else 0

lemma offc_self (σ : Equiv.Perm W) (f a : W → ℝ) (i : W) : offc H σ f a i i = 0 := by
  simp [offc]

lemma xi_mul_zed (p : ℝ) {σ : Equiv.Perm W} (hσ : σ ∈ suppPerms H) (f a : W → ℝ) (i : W)
    (R : Finset W) :
    xi p R i * zed H p σ f a i R
      = ∑ h, offc H σ f a i h * (xi p R i * xi p R h) + (f (σ i) - a i) * xi p R i ^ 2 := by
  have hi : i ∈ Reveal.nbrRows H σ i := Reveal.self_mem_nbrRows H (mem_suppPerms.1 hσ) i
  unfold zed lin
  rw [← Finset.add_sum_erase _ _ hi]
  have h1 : ∑ h, offc H σ f a i h * (xi p R i * xi p R h)
      = ∑ h ∈ (Reveal.nbrRows H σ i).erase i, (f (σ h) - a i) * (xi p R i * xi p R h) := by
    unfold offc
    have h2 : ∀ h, (if h ∈ Reveal.nbrRows H σ i ∧ h ≠ i then f (σ h) - a i else 0)
          * (xi p R i * xi p R h)
        = if h ∈ (Reveal.nbrRows H σ i).erase i then (f (σ h) - a i) * (xi p R i * xi p R h)
          else 0 := by
      intro h
      by_cases hh : h ∈ Reveal.nbrRows H σ i ∧ h ≠ i
      · simp only [hh, Finset.mem_erase, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      · have hh' : h ∉ (Reveal.nbrRows H σ i).erase i := fun hc =>
          hh ⟨(Finset.mem_erase.1 hc).2, (Finset.mem_erase.1 hc).1⟩
        simp only [hh, hh', ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl fun h _ => h2 h, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp
  rw [h1, mul_add, Finset.mul_sum]
  have h3 : ∀ h ∈ (Reveal.nbrRows H σ i).erase i,
      xi p R i * ((f (σ h) - a i) * xi p R h) = (f (σ h) - a i) * (xi p R i * xi p R h) :=
    fun h _ => by ring
  rw [Finset.sum_congr rfl h3]
  ring

lemma sum_xi_mul_zed (p : ℝ) {σ : Equiv.Perm W} (hσ : σ ∈ suppPerms H) (f a : W → ℝ)
    (R : Finset W) :
    ∑ i, xi p R i * zed H p σ f a i R
      = quad p (offc H σ f a) Finset.univ R + ∑ i, (f (σ i) - a i) * xi p R i ^ 2 := by
  unfold quad
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => xi_mul_zed H p hσ f a i R

lemma sum_offc_sq_le {d C κ : ℕ} (hcard : Fintype.card W ≤ κ * d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) (σ : Equiv.Perm W) {f a : W → ℝ}
    (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1) :
    ∑ i, ∑ h, offc H σ f a i h ^ 2 ≤ 4 * (κ : ℝ) * (d : ℝ) ^ 2 := by
  have hn : (Fintype.card W : ℝ) ≤ (κ : ℝ) * d := by exact_mod_cast hcard
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h1 : ∀ i, ∑ h, offc H σ f a i h ^ 2 ≤ 4 * (d : ℝ) := by
    intro i
    have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
    calc ∑ h, offc H σ f a i h ^ 2
        ≤ ∑ h, (if h ∈ Reveal.nbrRows H σ i then (4 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun h _ => ?_
          unfold offc
          by_cases hh : h ∈ Reveal.nbrRows H σ i ∧ h ≠ i
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh.1)]
            have := abs_le.1 (abs_sub_le_two hf ha (σ h) i)
            nlinarith
          · simp only [hh, ↓reduceIte]
            split_ifs <;> norm_num
      _ = 4 * (H.degree i : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, Reveal.card_nbrRows, nsmul_eq_mul]
        ring
      _ ≤ 4 * (d : ℝ) := by linarith
  calc ∑ i, ∑ h, offc H σ f a i h ^ 2 ≤ ∑ _i : W, 4 * (d : ℝ) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (Fintype.card W : ℝ) * (4 * (d : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (κ : ℝ) * d * (4 * (d : ℝ)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 4 * (κ : ℝ) * (d : ℝ) ^ 2 := by ring

lemma bernE_abs_quad_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d C κ : ℕ}
    (hcard : Fintype.card W ≤ κ * d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (σ : Equiv.Perm W) {f a : W → ℝ} (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1) :
    bernE p (fun R => |quad p (offc H σ f a) Finset.univ R|)
      ≤ p * (d : ℝ) * Real.sqrt (8 * (κ : ℝ)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine (bernE_abs_le_sqrt hp0 hp1 _).trans ?_
  have h1 := bernE_quad_sq_le hp0 hp1 (offc H σ f a) (offc_self H σ f a) Finset.univ
  have h2 := sum_offc_sq_le H hcard hdeg σ hf ha
  have hv : p * (1 - p) ≤ p := by nlinarith
  have hv0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have h3 : (p * (1 - p)) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hv0 hv 2
  have h4 : bernE p (fun R => quad p (offc H σ f a) Finset.univ R ^ 2)
      ≤ (p * (d : ℝ)) ^ 2 * (8 * (κ : ℝ)) := by
    refine h1.trans ?_
    have h5 : 0 ≤ ∑ i, ∑ h, offc H σ f a i h ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun h _ => sq_nonneg _
    calc 2 * (p * (1 - p)) ^ 2 * ∑ i, ∑ h, offc H σ f a i h ^ 2
        ≤ 2 * p ^ 2 * (4 * (κ : ℝ) * (d : ℝ) ^ 2) :=
          mul_le_mul (by linarith) h2 h5 (by positivity)
      _ = (p * (d : ℝ)) ^ 2 * (8 * (κ : ℝ)) := by ring
  calc Real.sqrt (bernE p (fun R => quad p (offc H σ f a) Finset.univ R ^ 2))
      ≤ Real.sqrt ((p * (d : ℝ)) ^ 2 * (8 * (κ : ℝ))) := Real.sqrt_le_sqrt h4
    _ = p * (d : ℝ) * Real.sqrt (8 * (κ : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-! ### The second estimate of (D.7) -/

lemma abs_errc_le {d C : ℕ} (hd : 0 < d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (σ : Equiv.Perm W) {f a b : W → ℝ} (hf : ∀ j, |f j| ≤ 1) {β₁ : ℝ}
    (hb : ∀ j, |∑ i ∈ H.neighborFinset j, a i - (d : ℝ) * b j| ≤ β₁) (h : W) :
    |errc H d σ f a b h| ≤ ((C : ℝ) + β₁) / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdi : (d : ℝ) ≤ (H.degree (σ h) : ℝ) + C := by exact_mod_cast (hdeg (σ h)).1
  have hdi' : (H.degree (σ h) : ℝ) ≤ d := by exact_mod_cast (hdeg (σ h)).2
  unfold errc
  have h1 : |((H.degree (σ h) : ℝ) / (d : ℝ) - 1) * f (σ h)| ≤ (C : ℝ) / (d : ℝ) := by
    rw [abs_mul]
    have h2 : |(H.degree (σ h) : ℝ) / (d : ℝ) - 1| ≤ (C : ℝ) / (d : ℝ) := by
      have e : (H.degree (σ h) : ℝ) / (d : ℝ) - 1 = ((H.degree (σ h) : ℝ) - d) / d := by
        field_simp
      rw [e, abs_div, abs_of_pos hd0]
      refine div_le_div_of_nonneg_right ?_ hd0.le
      rw [abs_le]
      constructor <;> linarith
    calc |(H.degree (σ h) : ℝ) / (d : ℝ) - 1| * |f (σ h)|
        ≤ (C : ℝ) / (d : ℝ) * 1 := mul_le_mul h2 (hf _) (abs_nonneg _) (by positivity)
      _ = (C : ℝ) / (d : ℝ) := mul_one _
  have h3 : |(∑ i ∈ H.neighborFinset (σ h), a i - (d : ℝ) * b (σ h)) / (d : ℝ)|
      ≤ β₁ / (d : ℝ) := by
    rw [abs_div, abs_of_pos hd0]
    exact div_le_div_of_nonneg_right (hb _) hd0.le
  calc |((H.degree (σ h) : ℝ) / (d : ℝ) - 1) * f (σ h)
        - (∑ i ∈ H.neighborFinset (σ h), a i - (d : ℝ) * b (σ h)) / (d : ℝ)|
      ≤ |((H.degree (σ h) : ℝ) / (d : ℝ) - 1) * f (σ h)|
        + |(∑ i ∈ H.neighborFinset (σ h), a i - (d : ℝ) * b (σ h)) / (d : ℝ)| := abs_sub _ _
    _ ≤ (C : ℝ) / (d : ℝ) + β₁ / (d : ℝ) := add_le_add h1 h3
    _ = ((C : ℝ) + β₁) / (d : ℝ) := by ring

/-- The second estimate of (D.7): `D = ∑_h ξ_h (a_h - b_{σ h}) + E` with `𝔼 |E| = O_p(1)`,
uniformly in the supported permutation `σ`. -/
theorem bernE_labelD_sub_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {d C κ : ℕ}
    (hpd : 1 ≤ p * (d : ℝ)) (hCd : 4 * C ≤ d) (hC2 : C ^ 2 ≤ d)
    (hcard : Fintype.card W ≤ κ * d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    {σ : Equiv.Perm W} (hσ : σ ∈ suppPerms H) {f a b : W → ℝ} (hf : ∀ j, |f j| ≤ 1)
    (ha : ∀ i, |a i| ≤ 1)
    (haf : ∀ i, (H.degree i : ℝ) * a i = ∑ j ∈ H.neighborFinset i, f j) {β₁ β₂ : ℝ}
    (hβ : 0 ≤ β₁) (hb : ∀ j, |∑ i ∈ H.neighborFinset j, a i - (d : ℝ) * b j| ≤ β₁)
    (hsum : |∑ i, a i - ∑ j, f j| ≤ β₂) :
    bernE p (fun R => |labelD H σ R f - lin p (fun h => a h - b (σ h)) Finset.univ R|)
      ≤ β₂ + (κ : ℝ) * ((C : ℝ) + β₁) + 10 * (κ : ℝ) / p + Real.sqrt (8 * (κ : ℝ))
        + 2048 * (κ : ℝ) / p ^ 2 := by
  have hpd0 : 0 < p * (d : ℝ) := by linarith
  have hd0 : (0 : ℝ) < d := by
    by_contra hc
    have : (d : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at hpd0
    simp at hpd0
  have hdpos : 0 < d := by exact_mod_cast hd0
  have hn : (Fintype.card W : ℝ) ≤ (κ : ℝ) * d := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) ≤ (Fintype.card W : ℝ) := Nat.cast_nonneg _
  have hβ₂ : 0 ≤ β₂ := (abs_nonneg _).trans hsum
  have hβ₁ : 0 ≤ (C : ℝ) + β₁ := add_nonneg (Nat.cast_nonneg _) hβ
  -- pointwise bound
  have pw : ∀ R : Finset W,
      |labelD H σ R f - lin p (fun h => a h - b (σ h)) Finset.univ R|
        ≤ (β₂ + (κ : ℝ) * ((C : ℝ) + β₁) + 2 * (κ : ℝ) / p)
          + ((p * (d : ℝ))⁻¹ * |quad p (offc H σ f a) Finset.univ R|
            + ∑ i, |eta R i * zed H p σ f a i R
                * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹)|) := by
    intro R
    rw [labelD_sub_eq H hp0.ne' hd0.ne' hσ b haf R, sum_xi_mul_zed H p hσ]
    have b1 : |p * (∑ i, a i - ∑ j, f j)| ≤ β₂ := by
      rw [abs_mul, abs_of_pos hp0]
      calc p * |∑ i, a i - ∑ j, f j| ≤ 1 * β₂ := mul_le_mul hp1 hsum (abs_nonneg _) (by norm_num)
        _ = β₂ := one_mul _
    have b2 : |lin p (errc H d σ f a b) Finset.univ R| ≤ (κ : ℝ) * ((C : ℝ) + β₁) := by
      refine (abs_lin_le hp0.le hp1 _ _ R).trans ?_
      calc ∑ h, |errc H d σ f a b h| ≤ ∑ _h : W, ((C : ℝ) + β₁) / (d : ℝ) :=
            Finset.sum_le_sum fun h _ => abs_errc_le H hdpos hdeg σ hf hb h
        _ = (Fintype.card W : ℝ) * (((C : ℝ) + β₁) / (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (κ : ℝ) * d * (((C : ℝ) + β₁) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (κ : ℝ) * ((C : ℝ) + β₁) := by
          field_simp
    have b3 : |∑ i, (f (σ i) - a i) * xi p R i ^ 2| ≤ 2 * (Fintype.card W : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |(f (σ i) - a i) * xi p R i ^ 2| ≤ ∑ _i : W, (2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have h1 := abs_sub_le_two hf ha (σ i) i
            have h2 : |xi p R i ^ 2| ≤ 1 := by
              rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _) (abs_xi_le hp0.le hp1 R i)
            calc |f (σ i) - a i| * |xi p R i ^ 2| ≤ 2 * 1 :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
              _ = 2 := mul_one _
        _ = 2 * (Fintype.card W : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have b4 : |(p * (d : ℝ))⁻¹ * (quad p (offc H σ f a) Finset.univ R
          + ∑ i, (f (σ i) - a i) * xi p R i ^ 2)|
        ≤ (p * (d : ℝ))⁻¹ * |quad p (offc H σ f a) Finset.univ R| + 2 * (κ : ℝ) / p := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hpd0)]
      have h1 := abs_add_le (quad p (offc H σ f a) Finset.univ R)
        (∑ i, (f (σ i) - a i) * xi p R i ^ 2)
      have h2 : (p * (d : ℝ))⁻¹ * (2 * (Fintype.card W : ℝ)) ≤ 2 * (κ : ℝ) / p := by
        rw [inv_mul_le_iff₀ hpd0]
        have e : p * (d : ℝ) * (2 * (κ : ℝ) / p) = 2 * ((κ : ℝ) * d) := by
          field_simp
        rw [e]
        linarith
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl b3))
        (inv_pos.2 hpd0).le
      rw [mul_add] at h3
      linarith
    have b5 : |∑ i, eta R i * zed H p σ f a i R
          * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹)|
        ≤ ∑ i, |eta R i * zed H p σ f a i R
            * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹)| :=
      Finset.abs_sum_le_sum_abs _ _
    have t1 := abs_add_le (p * (∑ i, a i - ∑ j, f j) + lin p (errc H d σ f a b) Finset.univ R
        + (p * (d : ℝ))⁻¹ * (quad p (offc H σ f a) Finset.univ R
          + ∑ i, (f (σ i) - a i) * xi p R i ^ 2))
      (∑ i, eta R i * zed H p σ f a i R * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹))
    have t2 := abs_add_le (p * (∑ i, a i - ∑ j, f j) + lin p (errc H d σ f a b) Finset.univ R)
      ((p * (d : ℝ))⁻¹ * (quad p (offc H σ f a) Finset.univ R
          + ∑ i, (f (σ i) - a i) * xi p R i ^ 2))
    have t3 := abs_add_le (p * (∑ i, a i - ∑ j, f j)) (lin p (errc H d σ f a b) Finset.univ R)
    linarith
  refine (bernE_mono hp0.le hp1 pw).trans ?_
  rw [bernE_add, bernE_const, bernE_add, bernE_const_mul, Reveal.bernE_sum]
  have q1 := bernE_abs_quad_le H hp0.le hp1 hcard hdeg σ hf ha
  have q2 : (p * (d : ℝ))⁻¹ * bernE p (fun R => |quad p (offc H σ f a) Finset.univ R|)
      ≤ Real.sqrt (8 * (κ : ℝ)) := by
    rw [inv_mul_le_iff₀ hpd0]
    exact q1
  have q3 : ∑ i, bernE p (fun R => |eta R i * zed H p σ f a i R
          * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹)|)
      ≤ 8 * (κ : ℝ) / p + 2048 * (κ : ℝ) / p ^ 2 := by
    calc ∑ i, bernE p (fun R => |eta R i * zed H p σ f a i R
            * (((revealS H σ R i : ℝ))⁻¹ - (p * (d : ℝ))⁻¹)|)
        ≤ ∑ _i : W, (8 / (p * (d : ℝ)) + 2048 / (p ^ 2 * (d : ℝ))) :=
          Finset.sum_le_sum fun i _ =>
            bernE_eta_zed_inv_le H hp0 hp1 hpd hCd hC2 hdeg hσ hf ha i
      _ = (Fintype.card W : ℝ) * (8 / (p * (d : ℝ)) + 2048 / (p ^ 2 * (d : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (κ : ℝ) * d * (8 / (p * (d : ℝ)) + 2048 / (p ^ 2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 8 * (κ : ℝ) / p + 2048 * (κ : ℝ) / p ^ 2 := by
        field_simp
  have e : 2 * (κ : ℝ) / p + 8 * (κ : ℝ) / p = 10 * (κ : ℝ) / p := by ring
  linarith

end Linear

end Label

end Fixed

end UpperMatching
