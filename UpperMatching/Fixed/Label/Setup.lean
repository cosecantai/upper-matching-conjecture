import UpperMatching.Fixed.Label.Moments

/-!
# Section 6.3 (Lemma 6.4): the reveal statistics for one permutation, and the bound for `𝔼 V`

For a fixed supported permutation `σ` the statistics of the reveal are functions of the set `R`
of retained rows.  With `N_i = nbrRows H σ i` (the rows `h` with `σ h` adjacent to `i`):

* `s_i = |R ∩ N_i| = ∑_{h ∈ N_i} η_h = ∑_{h ∈ N_i} ξ_h + p d_i` (`revealS_eq_lin`);
* `∑_{j ∈ σR} U_{ij} φ_j = s_i⁻¹ ∑_{h ∈ R ∩ N_i} φ_{σ h}` (`sum_image_revealU`);
* the bad event `s_i < p d / 2` has probability at most `1024 / (p d)²` (`bernE_bad_le`);
  only the fourth moment and Markov's inequality are used, and no union bound;
* `𝔼 V ≤ 2 p ∑_{ij} P_{ij} (f_j - a_i)² + 8 κ + 4096 κ / p²` (`bernE_labelV_le`), the first
  estimate of (D.7) (`proof.md` 713–717).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label

section Setup

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

lemma mem_nbrRows {σ : Equiv.Perm W} {i h : W} :
    h ∈ Reveal.nbrRows H σ i ↔ H.Adj i (σ h) := by
  simp [Reveal.nbrRows]

lemma image_nbrRows (σ : Equiv.Perm W) (i : W) :
    (Reveal.nbrRows H σ i).image σ = H.neighborFinset i := by
  ext j
  simp only [Finset.mem_image, mem_nbrRows, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hh
  · intro hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

lemma sum_nbrRows (σ : Equiv.Perm W) (i : W) (φ : W → ℝ) :
    ∑ h ∈ Reveal.nbrRows H σ i, φ (σ h) = ∑ j ∈ H.neighborFinset i, φ j := by
  rw [← image_nbrRows H σ i, Finset.sum_image (fun x _ y _ hxy => σ.injective hxy)]

lemma sum_inter_eq_sum_eta (R N : Finset W) (φ : W → ℝ) :
    ∑ h ∈ R ∩ N, φ h = ∑ h ∈ N, eta R h * φ h := by
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold eta
  split_ifs <;> simp

lemma sum_eq_sum_eta (R : Finset W) (φ : W → ℝ) : ∑ i ∈ R, φ i = ∑ i, eta R i * φ i := by
  have h := sum_inter_eq_sum_eta R Finset.univ φ
  rwa [Finset.inter_univ] at h

lemma revealS_cast (σ : Equiv.Perm W) (R : Finset W) (i : W) :
    (revealS H σ R i : ℝ) = ∑ h ∈ Reveal.nbrRows H σ i, eta R h := by
  rw [Reveal.revealS_eq_inter, Finset.cast_card, sum_inter_eq_sum_eta]
  simp

lemma revealS_eq_lin (p : ℝ) (σ : Equiv.Perm W) (R : Finset W) (i : W) :
    (revealS H σ R i : ℝ)
      = lin p (fun _ => 1) (Reveal.nbrRows H σ i) R + p * (H.degree i : ℝ) := by
  rw [revealS_cast]
  unfold lin
  rw [← Reveal.card_nbrRows H σ i, Finset.cast_card, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [eta_eq p]
  ring

lemma one_le_revealS {σ : Equiv.Perm W} (hσ : σ ∈ suppPerms H) {R : Finset W} {i : W}
    (hi : i ∈ R) : (1 : ℝ) ≤ (revealS H σ R i : ℝ) := by
  have h1 : 0 < revealS H σ R i := by
    rw [Reveal.revealS_eq_inter, Finset.card_pos]
    exact ⟨i, Finset.mem_inter.2 ⟨hi, Reveal.self_mem_nbrRows H (mem_suppPerms.1 hσ) i⟩⟩
  exact_mod_cast h1

lemma sum_image_revealU (σ : Equiv.Perm W) (R : Finset W) (i : W) (φ : W → ℝ) :
    ∑ j ∈ R.image σ, revealU H σ R i j * φ j
      = ((revealS H σ R i : ℝ))⁻¹ * ∑ h ∈ R ∩ Reveal.nbrRows H σ i, φ (σ h) := by
  rw [Finset.sum_image (fun x _ y _ hxy => σ.injective hxy), Finset.mul_sum,
    ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold revealU
  simp only [mem_nbrRows]
  split_ifs <;> simp

lemma labelG_eq (σ : Equiv.Perm W) (R : Finset W) (f : W → ℝ) (i : W) :
    labelG H σ R f i
      = ((revealS H σ R i : ℝ))⁻¹ * ∑ h ∈ R ∩ Reveal.nbrRows H σ i, f (σ h) :=
  sum_image_revealU H σ R i f

/-! ### The bad event -/

/-- The indicator of the event that row `i` has fewer than `p d / 2` available columns. -/
noncomputable def bad (p : ℝ) (d : ℕ) (σ : Equiv.Perm W) (i : W) (R : Finset W) : ℝ :=
  if (revealS H σ R i : ℝ) < p * (d : ℝ) / 2 then 1 else 0

lemma bad_nonneg (p : ℝ) (d : ℕ) (σ : Equiv.Perm W) (i : W) (R : Finset W) :
    0 ≤ bad H p d σ i R := by
  unfold bad
  split_ifs <;> norm_num

lemma bernE_bad_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {d C : ℕ} (hpd : 1 ≤ p * (d : ℝ))
    (hCd : 4 * C ≤ d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (σ : Equiv.Perm W) (i : W) :
    bernE p (bad H p d σ i) ≤ 1024 / (p * (d : ℝ)) ^ 2 := by
  have hpd0 : 0 < p * (d : ℝ) := by linarith
  have hdi : (d : ℝ) ≤ (H.degree i : ℝ) + C := by exact_mod_cast (hdeg i).1
  have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
  have hCd' : 4 * (C : ℝ) ≤ d := by exact_mod_cast hCd
  have hdi0 : (0 : ℝ) ≤ (H.degree i : ℝ) := Nat.cast_nonneg _
  have h1 := bernE_indicator_le hp0.le hp1 (lin p (fun _ => 1) (Reveal.nbrRows H σ i))
    (fun R => (revealS H σ R i : ℝ) < p * (d : ℝ) / 2) (t := p * (d : ℝ) / 4) (by positivity)
    (fun R hR => by
      have e := revealS_eq_lin H p σ R i
      have h3 : p * ((d : ℝ) - C) ≤ p * (H.degree i : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0.le
      have h4 : p * (C : ℝ) ≤ p * ((d : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0.le
      have h5 : lin p (fun _ => 1) (Reveal.nbrRows H σ i) R ≤ -(p * (d : ℝ) / 4) := by
        nlinarith
      exact le_trans (by linarith) (neg_le_abs _))
  refine le_trans h1 ?_
  have h2 := bernE_lin_four_le hp0.le hp1 (fun _ => (1 : ℝ)) (Reveal.nbrRows H σ i)
  simp only [one_pow, Finset.sum_const, Reveal.card_nbrRows, nsmul_eq_mul, mul_one] at h2
  have hv : p * (1 - p) * (H.degree i : ℝ) ≤ p * (d : ℝ) := by
    have : p * (1 - p) ≤ p := by nlinarith
    calc p * (1 - p) * (H.degree i : ℝ) ≤ p * (H.degree i : ℝ) :=
          mul_le_mul_of_nonneg_right this hdi0
      _ ≤ p * (d : ℝ) := mul_le_mul_of_nonneg_left hdi' hp0.le
  have hv0 : 0 ≤ p * (1 - p) * (H.degree i : ℝ) :=
    mul_nonneg (mul_nonneg hp0.le (by linarith)) hdi0
  have h3 : bernE p (fun R => lin p (fun _ => 1) (Reveal.nbrRows H σ i) R ^ 4)
      ≤ 4 * (p * (d : ℝ)) ^ 2 := by
    have h4 : (p * (1 - p) * (H.degree i : ℝ)) ^ 2 ≤ (p * (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hv0 hv 2
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : 4 * (p * (d : ℝ)) ^ 2 * (p * (d : ℝ)) ^ 2 = 1024 * (p * (d : ℝ) / 4) ^ 4 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (p * (d : ℝ)))]

/-- With `i` retained, `1 / s_i` is at most `2 / (p d)` off the bad event and at most one on
it. -/
lemma eta_mul_inv_revealS_le {p : ℝ} {d : ℕ} (hpd : 0 < p * (d : ℝ)) {σ : Equiv.Perm W}
    (hσ : σ ∈ suppPerms H) (R : Finset W) (i : W) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    eta R i * x * ((revealS H σ R i : ℝ))⁻¹
      ≤ eta R i * x * (2 / (p * (d : ℝ))) + bad H p d σ i R := by
  by_cases hi : i ∈ R
  · have hs := one_le_revealS H hσ hi
    have he : eta R i = 1 := by simp [eta, hi]
    rw [he, one_mul]
    unfold bad
    split_ifs with hb
    · have h1 : ((revealS H σ R i : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
      have h2 : x * ((revealS H σ R i : ℝ))⁻¹ ≤ 1 * 1 :=
        mul_le_mul hx1 h1 (by positivity) (by norm_num)
      have h3 : 0 ≤ x * (2 / (p * (d : ℝ))) := by positivity
      linarith
    · rw [not_lt] at hb
      have h1 : ((revealS H σ R i : ℝ))⁻¹ ≤ 2 / (p * (d : ℝ)) := by
        rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
        exact hb
      have := mul_le_mul_of_nonneg_left h1 hx0
      linarith
  · have he : eta R i = 0 := by simp [eta, hi]
    rw [he]
    simp only [zero_mul, zero_add]
    exact bad_nonneg H p d σ i R

/-! ### The bound for `𝔼 V` -/

/-- `∑_{ij} P_{ij} (f_j - a_i)²`. -/
noncomputable def energy (f a : W → ℝ) : ℝ :=
  ∑ i, ((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, (f j - a i) ^ 2

lemma sum_sub_mean_sq_le (T : Finset W) (F : W → ℝ) (a : ℝ) :
    ∑ h ∈ T, (F h - ((T.card : ℝ))⁻¹ * ∑ h ∈ T, F h) ^ 2 ≤ ∑ h ∈ T, (F h - a) ^ 2 := by
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · obtain rfl := Finset.card_eq_zero.1 h0
    rw [Finset.sum_empty, Finset.sum_empty]
  · set g := ((T.card : ℝ))⁻¹ * ∑ h ∈ T, F h with hg
    have hT : (T.card : ℝ) ≠ 0 := by positivity
    have hsum : ∑ h ∈ T, F h = (T.card : ℝ) * g := by
      rw [hg]
      field_simp
    have e : ∑ h ∈ T, (F h - a) ^ 2 - ∑ h ∈ T, (F h - g) ^ 2 = (T.card : ℝ) * (g - a) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ h ∈ T, (F h - a) ^ 2 - (F h - g) ^ 2
          = 2 * (g - a) * F h + (a ^ 2 - g ^ 2) := fun h _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
        Finset.sum_const, nsmul_eq_mul]
      ring
    have h2 : 0 ≤ (T.card : ℝ) * (g - a) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith

lemma labelV_le (σ : Equiv.Perm W) (R : Finset W) (f a : W → ℝ) :
    labelV H σ R f
      ≤ ∑ i, ∑ h ∈ Reveal.nbrRows H σ i,
          eta R i * eta R h * ((revealS H σ R i : ℝ))⁻¹ * (f (σ h) - a i) ^ 2 := by
  unfold labelV
  rw [sum_eq_sum_eta]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum_image_revealU H σ R i (fun j => (f j - labelG H σ R f i) ^ 2), labelG_eq,
    Reveal.revealS_eq_inter]
  have h1 := sum_sub_mean_sq_le (R ∩ Reveal.nbrRows H σ i) (fun h => f (σ h)) (a i)
  have h2 : (0 : ℝ) ≤ (((R ∩ Reveal.nbrRows H σ i).card : ℝ))⁻¹ := by positivity
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) (eta_nonneg R i)
  refine le_trans h3 (le_of_eq ?_)
  rw [sum_inter_eq_sum_eta, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

lemma bernE_eta_mul_eta_le (p : ℝ) (i h : W) :
    bernE p (fun R : Finset W => eta R i * eta R h) ≤ p * p + (if h = i then p else 0) := by
  by_cases hih : h = i
  · subst hih
    have e : (fun R : Finset W => eta R h * eta R h) = fun R => eta R h := by
      funext R
      unfold eta
      split_ifs <;> simp
    rw [e, bernE_eta]
    simp only [↓reduceIte]
    nlinarith [mul_self_nonneg p]
  · simp only [hih, ↓reduceIte, add_zero]
    exact le_of_eq (bernE_eta_mul_eta p (Ne.symm hih))

/-- The first estimate of (D.7): `𝔼 V ≤ 2 p ∑ P_{ij} (f_j - a_i)² + O_p(1)`. -/
theorem bernE_labelV_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {d C κ : ℕ}
    (hpd : 1 ≤ p * (d : ℝ)) (hCd : 4 * C ≤ d) (hcard : Fintype.card W ≤ κ * d)
    (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) {σ : Equiv.Perm W}
    (hσ : σ ∈ suppPerms H) {f a : W → ℝ} (hf : ∀ j, |f j| ≤ 1) (ha : ∀ i, |a i| ≤ 1) :
    bernE p (fun R => labelV H σ R f)
      ≤ 2 * p * energy H f a + 8 * (κ : ℝ) + 4096 * (κ : ℝ) / p ^ 2 := by
  have hpd0 : 0 < p * (d : ℝ) := by linarith
  have hd0 : (0 : ℝ) < d := by
    by_contra hc
    have : (d : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at hpd0
    simp at hpd0
  have hw4 : ∀ i h, (f (σ h) - a i) ^ 2 ≤ 4 := by
    intro i h
    have h1 := abs_le.1 (hf (σ h))
    have h2 := abs_le.1 (ha i)
    nlinarith
  have hw0 : ∀ i h, 0 ≤ (f (σ h) - a i) ^ 2 := fun i h => sq_nonneg _
  -- pointwise bound
  have step1 : bernE p (fun R => labelV H σ R f)
      ≤ bernE p (fun R => ∑ i, ∑ h ∈ Reveal.nbrRows H σ i,
          (2 / (p * (d : ℝ)) * (f (σ h) - a i) ^ 2 * (eta R i * eta R h)
            + (f (σ h) - a i) ^ 2 * bad H p d σ i R)) := by
    refine bernE_mono hp0.le hp1 fun R => (labelV_le H σ R f a).trans ?_
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => ?_
    have h1 := eta_mul_inv_revealS_le H hpd0 hσ R i (eta_nonneg R h) (eta_le_one R h)
    have h2 := mul_le_mul_of_nonneg_right h1 (hw0 i h)
    linarith
  -- expectation of each term
  have step2 : bernE p (fun R => ∑ i, ∑ h ∈ Reveal.nbrRows H σ i,
          (2 / (p * (d : ℝ)) * (f (σ h) - a i) ^ 2 * (eta R i * eta R h)
            + (f (σ h) - a i) ^ 2 * bad H p d σ i R))
      ≤ ∑ i, ∑ h ∈ Reveal.nbrRows H σ i,
          (2 / (p * (d : ℝ)) * (f (σ h) - a i) ^ 2 * (p * p + (if h = i then p else 0))
            + (f (σ h) - a i) ^ 2 * (1024 / (p * (d : ℝ)) ^ 2)) := by
    rw [Reveal.bernE_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Reveal.bernE_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [bernE_add, bernE_const_mul, bernE_const_mul]
    have h1 := bernE_eta_mul_eta_le p i h
    have h2 := bernE_bad_le H hp0 hp1 hpd hCd hdeg σ i
    have h3 : 0 ≤ 2 / (p * (d : ℝ)) * (f (σ h) - a i) ^ 2 := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_left h1 h3) (mul_le_mul_of_nonneg_left h2 (hw0 i h))
  -- the three sums
  have hn : (Fintype.card W : ℝ) ≤ (κ : ℝ) * d := by exact_mod_cast hcard
  have step3 : ∀ i, ∑ h ∈ Reveal.nbrRows H σ i,
          (2 / (p * (d : ℝ)) * (f (σ h) - a i) ^ 2 * (p * p + (if h = i then p else 0))
            + (f (σ h) - a i) ^ 2 * (1024 / (p * (d : ℝ)) ^ 2))
      ≤ 2 * p * (((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, (f j - a i) ^ 2)
        + 8 / (d : ℝ) + 4096 / (p ^ 2 * (d : ℝ)) := by
    intro i
    have hdi' : (H.degree i : ℝ) ≤ d := by exact_mod_cast (hdeg i).2
    have hS0 : 0 ≤ ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2 :=
      Finset.sum_nonneg fun h _ => hw0 i h
    have hS : ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
        ≤ 4 * (d : ℝ) := by
      calc ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
          ≤ ∑ h ∈ Reveal.nbrRows H σ i, (4 : ℝ) := Finset.sum_le_sum fun h _ => hw4 i h
        _ = 4 * (H.degree i : ℝ) := by
          rw [Finset.sum_const, Reveal.card_nbrRows, nsmul_eq_mul]
          ring
        _ ≤ 4 * (d : ℝ) := by linarith
    have hdiag : ∑ h ∈ Reveal.nbrRows H σ i,
        (if h = i then (f (σ h) - a i) ^ 2 else 0) ≤ 4 := by
      calc ∑ h ∈ Reveal.nbrRows H σ i, (if h = i then (f (σ h) - a i) ^ 2 else 0)
          ≤ ∑ h, (if h = i then (f (σ h) - a i) ^ 2 else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun h _ _ => by split_ifs <;> [exact hw0 i h; exact le_rfl])
        _ = (f (σ i) - a i) ^ 2 := by simp
        _ ≤ 4 := hw4 i i
    have e : ∑ h ∈ Reveal.nbrRows H σ i,
          (2 / (p * (d : ℝ)) * (f (σ h) - a i) ^ 2 * (p * p + (if h = i then p else 0))
            + (f (σ h) - a i) ^ 2 * (1024 / (p * (d : ℝ)) ^ 2))
        = (2 * p / (d : ℝ) + 1024 / (p * (d : ℝ)) ^ 2)
            * ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
          + 2 / (d : ℝ) * ∑ h ∈ Reveal.nbrRows H σ i,
              (if h = i then (f (σ h) - a i) ^ 2 else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs
      · field_simp
        ring
      · field_simp
        ring
    rw [e]
    have h1 : 2 * p / (d : ℝ) * ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
        ≤ 2 * p * (((H.degree i : ℝ))⁻¹ * ∑ j ∈ H.neighborFinset i, (f j - a i) ^ 2) := by
      rw [← sum_nbrRows H σ i (fun j => (f j - a i) ^ 2)]
      rcases Nat.eq_zero_or_pos (H.degree i) with h0 | h0
      · have hN : Reveal.nbrRows H σ i = ∅ := by
          rw [← Finset.card_eq_zero, Reveal.card_nbrRows, h0]
        rw [hN]
        simp
      · have hdi0 : (0 : ℝ) < (H.degree i : ℝ) := by exact_mod_cast h0
        have h2 : 1 / (d : ℝ) ≤ ((H.degree i : ℝ))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hdi0 hdi'
        have h3 := mul_le_mul_of_nonneg_right h2 hS0
        have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * p)
        calc 2 * p / (d : ℝ) * ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
            = 2 * p * (1 / (d : ℝ) * ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2) := by
              ring
          _ ≤ _ := h4
    have h5 : 1024 / (p * (d : ℝ)) ^ 2 * ∑ h ∈ Reveal.nbrRows H σ i, (f (σ h) - a i) ^ 2
        ≤ 4096 / (p ^ 2 * (d : ℝ)) := by
      have h6 := mul_le_mul_of_nonneg_left hS
        (by positivity : (0 : ℝ) ≤ 1024 / (p * (d : ℝ)) ^ 2)
      refine le_trans h6 (le_of_eq ?_)
      field_simp
      ring
    have h7 : 2 / (d : ℝ) * ∑ h ∈ Reveal.nbrRows H σ i,
        (if h = i then (f (σ h) - a i) ^ 2 else 0) ≤ 8 / (d : ℝ) := by
      have h8 := mul_le_mul_of_nonneg_left hdiag (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
      refine le_trans h8 (le_of_eq ?_)
      ring
    linarith
  refine step1.trans (step2.trans ((Finset.sum_le_sum fun i _ => step3 i).trans ?_))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  unfold energy
  have h1 : (Fintype.card W : ℝ) * (8 / (d : ℝ)) ≤ 8 * (κ : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hd0]
    nlinarith
  have h2 : (Fintype.card W : ℝ) * (4096 / (p ^ 2 * (d : ℝ))) ≤ 4096 * (κ : ℝ) / p ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hp2 : 0 < p ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hn hp2.le]
  linarith

end Setup

end Label

end Fixed

end UpperMatching
