import UpperMatching.Fixed.Reveal

/-!
# Section 6.1: the marginal bound (Lemma 6.2, (D.2))

This file proves `marginalBound : MarginalBound` (`proof.md` lines 645–648, proof 659–663):
`∑_{i,j} (M_ij - P_ij)² / (M_ij + P_ij) ≤ 32 B₀(Ω)` when all degrees are at least `4`.

## The route (that of the source)

Fix a row `i`, a column `j` and a retention probability `p ∈ [1/2, 1]`.  Put
`X = 1[i ∈ R, j ∈ σR] Q_ij` and `Y = 1[i ∈ R, j ∈ σR] U_ij`.

* `𝔼 X = p M_ij` (`revealE_X`): averaging `Q` over the conditional families.
* For a fixed supported `σ`, the set `D` of the rows sent to neighbours of `i` has `d_i` elements
  and contains `i`, and `s_i = |R ∩ D|`.  By exchangeability of the retained set
  (`bernE_map`), `𝔼_R 1[i ∈ R] / |R ∩ D| = β = (1 - (1 - p)^d) / d` (`card_mul_bernE_inv`) and
  `𝔼_R 1[i ∈ R, h ∈ R] / |R ∩ D| = γ = (p - β) / (d - 1)` for the other `h ∈ D`
  (`pred_mul_bernE_inv`).  Hence `𝔼 Y = (β - γ) M_ij + γ d P_ij` (`revealE_Y`).
* The Cauchy–Schwarz inequality `(𝔼 (X - Y))² ≤ 𝔼 [(X - Y)² / (X + Y)] 𝔼 (X + Y)`
  (`revealE_cs`) with `𝔼 (X - Y) = γ d (M_ij - P_ij)`, `γ d ≥ p / 2`, and
  `𝔼 (X + Y) ≤ 2 p (M_ij + P_ij)` gives `𝔼 [(X - Y)² / (X + Y)] ≥ (p / 8) (M - P)² / (M + P)`
  (`entry_bound`).
* Summing over `i, j` and using the second inequality of (D.1): `J(p) ≥ (p / 16) S` on
  `[1/2, 1]`; integrating `J(p) / p` over this interval gives `B₀ ≥ S / 32`.

The lemmas on `revealE` (`revealE_mono`, `revealE_cs`, linearity) are also used in
`UpperMatching/Fixed/LabelCost.lean`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Marginal

open Reveal

/-! ### The expectation `revealE` as a single weighted sum -/

section RevealE

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The probability of the set `R` of retained rows. -/
noncomputable def wt (p : ℝ) (R : Finset W) : ℝ :=
  p ^ R.card * (1 - p) ^ (Fintype.card W - R.card)

lemma wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset W) : 0 ≤ wt p R :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma revealE_eq_sum (Ω : Finset (Equiv.Perm W)) (p : ℝ) (F : Equiv.Perm W → Finset W → ℝ) :
    revealE Ω p F
      = ∑ x ∈ (Finset.univ : Finset (Finset W)) ×ˢ Ω,
          wt p x.1 * ((Ω.card : ℝ))⁻¹ * F x.2 x.1 := by
  unfold revealE
  rw [bernE_eq_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold wt
  ring

lemma revealE_eq_avg (Ω : Finset (Equiv.Perm W)) (p : ℝ) (F : Equiv.Perm W → Finset W → ℝ) :
    revealE Ω p F = ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, bernE p (F σ) := by
  unfold revealE
  rw [bernE_const_mul, bernE_sum]

lemma revealE_mono {Ω : Finset (Equiv.Perm W)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F F' : Equiv.Perm W → Finset W → ℝ} (h : ∀ σ ∈ Ω, ∀ R, F σ R ≤ F' σ R) :
    revealE Ω p F ≤ revealE Ω p F' := by
  rw [revealE_eq_sum, revealE_eq_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  exact mul_le_mul_of_nonneg_left (h _ (Finset.mem_product.1 hx).2 _)
    (mul_nonneg (wt_nonneg hp0 hp1 _) (by positivity))

lemma revealE_nonneg {Ω : Finset (Equiv.Perm W)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F : Equiv.Perm W → Finset W → ℝ} (h : ∀ σ ∈ Ω, ∀ R, 0 ≤ F σ R) :
    0 ≤ revealE Ω p F := by
  rw [revealE_eq_sum]
  refine Finset.sum_nonneg fun x hx => ?_
  exact mul_nonneg (mul_nonneg (wt_nonneg hp0 hp1 _) (by positivity))
    (h _ (Finset.mem_product.1 hx).2 _)

lemma revealE_add (Ω : Finset (Equiv.Perm W)) (p : ℝ) (F F' : Equiv.Perm W → Finset W → ℝ) :
    revealE Ω p (fun σ R => F σ R + F' σ R) = revealE Ω p F + revealE Ω p F' := by
  simp only [revealE_eq_sum, mul_add, Finset.sum_add_distrib]

lemma revealE_sub (Ω : Finset (Equiv.Perm W)) (p : ℝ) (F F' : Equiv.Perm W → Finset W → ℝ) :
    revealE Ω p (fun σ R => F σ R - F' σ R) = revealE Ω p F - revealE Ω p F' := by
  simp only [revealE_eq_sum, mul_sub, Finset.sum_sub_distrib]

lemma revealE_const_mul (Ω : Finset (Equiv.Perm W)) (p c : ℝ)
    (F : Equiv.Perm W → Finset W → ℝ) :
    revealE Ω p (fun σ R => c * F σ R) = c * revealE Ω p F := by
  simp only [revealE_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma revealE_sum {ι : Type*} (s : Finset ι) (Ω : Finset (Equiv.Perm W)) (p : ℝ)
    (F : ι → Equiv.Perm W → Finset W → ℝ) :
    revealE Ω p (fun σ R => ∑ a ∈ s, F a σ R) = ∑ a ∈ s, revealE Ω p (F a) := by
  simp only [revealE_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The Cauchy–Schwarz inequality for the expectation `revealE`. -/
lemma revealE_cs {Ω : Finset (Equiv.Perm W)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {r f g : Equiv.Perm W → Finset W → ℝ} (hf : ∀ σ ∈ Ω, ∀ R, 0 ≤ f σ R)
    (hg : ∀ σ ∈ Ω, ∀ R, 0 ≤ g σ R) (h : ∀ σ ∈ Ω, ∀ R, r σ R ^ 2 ≤ f σ R * g σ R) :
    revealE Ω p r ^ 2 ≤ revealE Ω p f * revealE Ω p g := by
  simp only [revealE_eq_sum]
  have hw : ∀ x : Finset W × Equiv.Perm W, 0 ≤ wt p x.1 * ((Ω.card : ℝ))⁻¹ := fun x =>
    mul_nonneg (wt_nonneg hp0 hp1 _) (by positivity)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · exact mul_nonneg (hw x) (hf _ (Finset.mem_product.1 hx).2 _)
  · exact mul_nonneg (hw x) (hg _ (Finset.mem_product.1 hx).2 _)
  · have h1 := h _ (Finset.mem_product.1 hx).2 x.1
    calc (wt p x.1 * ((Ω.card : ℝ))⁻¹ * r x.2 x.1) ^ 2
        = (wt p x.1 * ((Ω.card : ℝ))⁻¹) ^ 2 * r x.2 x.1 ^ 2 := by ring
      _ ≤ (wt p x.1 * ((Ω.card : ℝ))⁻¹) ^ 2 * (f x.2 x.1 * g x.2 x.1) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = wt p x.1 * ((Ω.card : ℝ))⁻¹ * f x.2 x.1
            * (wt p x.1 * ((Ω.card : ℝ))⁻¹ * g x.2 x.1) := by ring

end RevealE

/-! ### Independent retention: exchangeability and two expectations -/

section Bernoulli

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The law of the retained set is invariant under every permutation of the rows. -/
lemma bernE_map (p : ℝ) (π : Equiv.Perm W) (F : Finset W → ℝ) :
    bernE p (fun R => F (R.map π.toEmbedding)) = bernE p F := by
  rw [bernE_eq_sum, bernE_eq_sum]
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun R => ?_
  rw [Equiv.finsetCongr_apply, Finset.card_map]

/-- No row of `D` is retained with probability `(1 - p)^|D|`. -/
lemma bernE_inter_empty (p : ℝ) (D : Finset W) :
    bernE p (fun R => if R ∩ D = ∅ then 1 else 0) = (1 - p) ^ D.card := by
  have h := Finset.prod_add (fun x : W => if x ∈ D then 0 else p) (fun _ => 1 - p) Finset.univ
  have h1 : ∀ x : W, (if x ∈ D then 0 else p) + (1 - p) = if x ∈ D then 1 - p else 1 := by
    intro x
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun x _ => h1 x, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const] at h
  rw [h]
  unfold bernE
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.prod_const, Finset.card_univ_sdiff]
  beta_reduce
  split_ifs with hR
  · rw [Finset.prod_congr rfl (g := fun _ => p), Finset.prod_const, mul_one]
    intro x hx
    have hxD : x ∉ D := fun hxD =>
      Finset.notMem_empty x (hR ▸ Finset.mem_inter.2 ⟨hx, hxD⟩)
    simp [hxD]
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hR
    rw [Finset.mem_inter] at hx
    rw [Finset.prod_eq_zero hx.1 (by simp [hx.2])]
    ring

/-- A row is retained with probability `p`. -/
lemma bernE_mem (p : ℝ) (i : W) : bernE p (fun R => if i ∈ R then 1 else 0) = p := by
  have h1 : (fun R : Finset W => if i ∈ R then (1 : ℝ) else 0)
      = fun R => 1 - (if R ∩ {i} = ∅ then 1 else 0) := by
    funext R
    by_cases hi : i ∈ R
    · have : R ∩ {i} ≠ ∅ := fun h =>
        Finset.notMem_empty i (h ▸ Finset.mem_inter.2 ⟨hi, Finset.mem_singleton_self i⟩)
      simp [hi]
    · have : R ∩ {i} = ∅ := by
        rw [Finset.inter_singleton_of_notMem hi]
      simp [hi, this]
  rw [h1, bernE_sub, bernE_const, bernE_inter_empty, Finset.card_singleton]
  ring

/-- `β`: for `i ∈ D`, `|D| 𝔼 1[i ∈ R] / |R ∩ D| = ℙ(R ∩ D ≠ ∅) = 1 - (1 - p)^|D|`. -/
lemma card_mul_bernE_inv (p : ℝ) (D : Finset W) {i : W} (hi : i ∈ D) :
    (D.card : ℝ) * bernE p (fun R => if i ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)
      = 1 - (1 - p) ^ D.card := by
  have h1 : ∀ R : Finset W, ∑ h ∈ D, (if h ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)
      = 1 - (if R ∩ D = ∅ then 1 else 0) := by
    intro R
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.inter_comm D R]
    split_ifs with h
    · simp [h]
    · have h0 : ((R ∩ D).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 h))
      rw [mul_inv_cancel₀ h0, sub_zero]
  have h2 := bernE_sum D p (fun h R => if h ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)
  rw [Finset.sum_congr rfl fun h hh => bernE_swap p D hh hi (fun m => ((m : ℝ))⁻¹),
    Finset.sum_const, nsmul_eq_mul] at h2
  rw [← h2, funext h1, bernE_sub, bernE_const, bernE_inter_empty]

/-- `γ`: for `i ∈ D` and another row `h ∈ D`,
`(|D| - 1) 𝔼 1[i ∈ R, h ∈ R] / |R ∩ D| = p - 𝔼 1[i ∈ R] / |R ∩ D|`. -/
lemma pred_mul_bernE_inv (p : ℝ) (D : Finset W) {i h : W} (hi : i ∈ D) (hh : h ∈ D)
    (hne : h ≠ i) :
    ((D.card : ℝ) - 1)
        * bernE p (fun R => if i ∈ R ∧ h ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)
      = p - bernE p (fun R => if i ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0) := by
  -- exchangeability among the rows of `D` other than `i`
  have hswap : ∀ h' ∈ D.erase i,
      bernE p (fun R => if i ∈ R ∧ h' ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)
        = bernE p (fun R => if i ∈ R ∧ h ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0) := by
    intro h' hh'
    rw [Finset.mem_erase] at hh'
    rw [← bernE_map p (Equiv.swap h h')
      (fun R => if i ∈ R ∧ h' ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)]
    congr 1
    funext R
    have hD : D.map (Equiv.swap h h').toEmbedding = D := by
      ext x
      rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]
        exact ⟨fun _ => hh, fun _ => hh'.2⟩
      · rw [h2]
        exact ⟨fun _ => hh'.2, fun _ => hh⟩
      · exact Iff.rfl
    have e1 : i ∈ R.map (Equiv.swap h h').toEmbedding ↔ i ∈ R := by
      rw [Finset.mem_map_equiv, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne hne.symm hh'.1.symm]
    have e2 : h' ∈ R.map (Equiv.swap h h').toEmbedding ↔ h ∈ R := by
      rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
    have e3 : (R.map (Equiv.swap h h').toEmbedding ∩ D).card = (R ∩ D).card := by
      conv_lhs => rw [← hD]
      rw [← Finset.map_inter, Finset.card_map]
    rw [e3]
    simp only [e1, e2]
  have h1 : ∀ R : Finset W,
      ∑ h' ∈ D.erase i, (if i ∈ R ∧ h' ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)
        = (if i ∈ R then 1 else 0) - (if i ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0) := by
    intro R
    by_cases hiR : i ∈ R
    · simp only [hiR, true_and, ite_true]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
      have hmem : i ∈ R ∩ D := Finset.mem_inter.2 ⟨hiR, hi⟩
      have e : D.erase i ∩ R = (R ∩ D).erase i := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      have hpos : 0 < (R ∩ D).card := Finset.card_pos.2 ⟨i, hmem⟩
      rw [e, Finset.card_erase_of_mem hmem, Nat.cast_sub hpos, Nat.cast_one, sub_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hpos.ne'), one_mul]
    · simp [hiR]
  have h2 := bernE_sum (D.erase i) p
    (fun h' R => if i ∈ R ∧ h' ∈ R then ((R ∩ D).card : ℝ)⁻¹ else 0)
  rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
    Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩), Nat.cast_one, funext h1, bernE_sub,
    bernE_mem] at h2
  rw [← h2]

end Bernoulli

/-! ### One entry: the means of `Q_ij` and `U_ij` -/

section Entry

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- `X = 1[i ∈ R, j ∈ σR] Q_ij`. -/
noncomputable def entX (Ω : Finset (Equiv.Perm W)) (i j : W) (σ : Equiv.Perm W)
    (R : Finset W) : ℝ :=
  if i ∈ R ∧ j ∈ R.image σ then revealQ Ω σ R i j else 0

/-- `Y = 1[i ∈ R, j ∈ σR] U_ij`. -/
noncomputable def entY (i j : W) (σ : Equiv.Perm W) (R : Finset W) : ℝ :=
  if i ∈ R ∧ j ∈ R.image σ then revealU H σ R i j else 0

/-- `Z = 1[i ∈ R, j ∈ σR] (Q_ij - U_ij)² / (Q_ij + U_ij)`. -/
noncomputable def entZ (Ω : Finset (Equiv.Perm W)) (i j : W) (σ : Equiv.Perm W)
    (R : Finset W) : ℝ :=
  if i ∈ R ∧ j ∈ R.image σ then
    (revealQ Ω σ R i j - revealU H σ R i j) ^ 2 / (revealQ Ω σ R i j + revealU H σ R i j)
  else 0

lemma entX_nonneg (Ω : Finset (Equiv.Perm W)) (i j : W) (σ : Equiv.Perm W) (R : Finset W) :
    0 ≤ entX Ω i j σ R := by
  unfold entX
  split_ifs
  · exact revealQ_nonneg Ω σ R i j
  · exact le_rfl

lemma entY_nonneg (i j : W) (σ : Equiv.Perm W) (R : Finset W) : 0 ≤ entY H i j σ R := by
  unfold entY
  split_ifs
  · exact revealU_nonneg H σ R i j
  · exact le_rfl

lemma entZ_nonneg (Ω : Finset (Equiv.Perm W)) (i j : W) (σ : Equiv.Perm W) (R : Finset W) :
    0 ≤ entZ H Ω i j σ R := by
  unfold entZ
  split_ifs
  · exact div_nonneg (sq_nonneg _)
      (add_nonneg (revealQ_nonneg Ω σ R i j) (revealU_nonneg H σ R i j))
  · exact le_rfl

lemma sq_sub_le_div_mul {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) :
    (q - u) ^ 2 ≤ (q - u) ^ 2 / (q + u) * (q + u) := by
  rcases (add_nonneg hq hu).eq_or_lt with h0 | h0
  · have hq0 : q = 0 := by linarith
    have hu0 : u = 0 := by linarith
    simp [hq0, hu0]
  · rw [div_mul_cancel₀ _ h0.ne']

lemma entX_sub_entY_sq (Ω : Finset (Equiv.Perm W)) (i j : W) (σ : Equiv.Perm W)
    (R : Finset W) :
    (entX Ω i j σ R - entY H i j σ R) ^ 2
      ≤ entZ H Ω i j σ R * (entX Ω i j σ R + entY H i j σ R) := by
  unfold entX entY entZ
  split_ifs
  · exact sq_sub_le_div_mul (revealQ_nonneg Ω σ R i j) (revealU_nonneg H σ R i j)
  · simp

/-- The mean of `X` is `p M_ij`. -/
lemma revealE_entX (Ω : Finset (Equiv.Perm W)) (p : ℝ) (i j : W) :
    revealE Ω p (entX Ω i j) = p * margM Ω i j := by
  have h1 : ∀ R : Finset W, ∑ σ ∈ Ω, entX Ω i j σ R
      = (if i ∈ R then 1 else 0) * ((Ω.filter fun σ => σ i = j).card : ℝ) := by
    intro R
    by_cases hi : i ∈ R
    · have h2 := sum_revealQ_mul (Ω := Ω) hi (fun _ j' => if j = j' then (1 : ℝ) else 0)
        (fun _ _ _ _ => rfl)
      simp only [Finset.sum_mul_boole] at h2
      unfold entX
      simp only [hi, true_and, ite_true, one_mul]
      rw [h2, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hσ : σ i = j
      · simp [hσ]
      · have hσ' : ¬ j = σ i := fun h => hσ h.symm
        simp [hσ, hσ']
    · unfold entX
      simp [hi]
  unfold revealE
  have h3 : (fun R => ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, entX Ω i j σ R)
      = fun R => (((Ω.card : ℝ))⁻¹ * ((Ω.filter fun σ => σ i = j).card : ℝ))
          * (if i ∈ R then 1 else 0) := by
    funext R
    rw [h1]
    ring
  rw [h3, bernE_const_mul, bernE_mem]
  unfold margM
  ring

/-- `β = 𝔼 1[i ∈ R] / s_i = (1 - (1 - p)^d) / d`. -/
noncomputable def beta (p : ℝ) (d : ℕ) : ℝ := (1 - (1 - p) ^ d) / (d : ℝ)

/-- `γ = 𝔼 1[i ∈ R, h ∈ R] / s_i = (p - β) / (d - 1)` for another row `h` sent to a neighbour
of `i`. -/
noncomputable def gamma (p : ℝ) (d : ℕ) : ℝ := (p - beta p d) / ((d : ℝ) - 1)

/-- The mean of `Y` over the retained set, for a fixed supported permutation. -/
lemma bernE_entY {σ : Equiv.Perm W} (hσ : σ ∈ suppPerms H) (p : ℝ) (i j : W)
    (hd : 2 ≤ H.degree i) :
    bernE p (entY H i j σ)
      = (if σ i = j then beta p (H.degree i) - gamma p (H.degree i) else 0)
        + (if H.Adj i j then gamma p (H.degree i) else 0) := by
  have hadj : H.Adj i (σ i) := mem_suppPerms.1 hσ i
  have hiD : i ∈ nbrRows H σ i := self_mem_nbrRows H (mem_suppPerms.1 hσ) i
  have hcard : (nbrRows H σ i).card = H.degree i := card_nbrRows H σ i
  have hd0 : (H.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd1 : (H.degree i : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (H.degree i : ℝ) := by exact_mod_cast hd
    intro h
    linarith
  have hY : entY H i j σ = fun R => if H.Adj i j then
      (if i ∈ R ∧ σ.symm j ∈ R then (((R ∩ nbrRows H σ i).card : ℝ))⁻¹ else 0) else 0 := by
    funext R
    unfold entY revealU
    rw [revealS_eq_inter]
    have hmem : j ∈ R.image σ ↔ σ.symm j ∈ R := by
      constructor
      · intro h
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
        simpa using hk
      · intro h
        exact Finset.mem_image.2 ⟨_, h, by simp⟩
    simp only [hmem]
    split_ifs <;> rfl
  have hβ : bernE p (fun R => if i ∈ R then (((R ∩ nbrRows H σ i).card : ℝ))⁻¹ else 0)
      = beta p (H.degree i) := by
    have h := card_mul_bernE_inv p (nbrRows H σ i) hiD
    rw [hcard] at h
    unfold beta
    rw [eq_div_iff hd0, mul_comm]
    exact h
  rw [hY]
  by_cases hA : H.Adj i j
  · simp only [hA, ite_true]
    by_cases hj : σ i = j
    · subst hj
      simp only [Equiv.symm_apply_apply, and_self, ite_true]
      rw [hβ]
      ring
    · have hh : σ.symm j ∈ nbrRows H σ i := by
        simp [nbrRows, hA]
      have hne : σ.symm j ≠ i := by
        intro h
        apply hj
        rw [← h]
        simp
      have h := pred_mul_bernE_inv p (nbrRows H σ i) hiD hh hne
      rw [hcard, hβ] at h
      simp only [hj, ite_false, zero_add]
      unfold gamma
      rw [eq_div_iff hd1, mul_comm]
      exact h
  · have hj : σ i ≠ j := by
      rintro rfl
      exact hA hadj
    simp only [hA, hj, ite_false, add_zero]
    exact bernE_const p 0

/-- The mean of `Y` is `(β - γ) M_ij + γ d_i P_ij`. -/
lemma revealE_entY {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) (hne : Ω.Nonempty)
    (p : ℝ) (i j : W) (hd : 2 ≤ H.degree i) :
    revealE Ω p (entY H i j)
      = (beta p (H.degree i) - gamma p (H.degree i)) * margM Ω i j
        + gamma p (H.degree i) * (H.degree i : ℝ) * margP H i j := by
  have hc : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne'
  have hd0 : (H.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [revealE_eq_avg, Finset.sum_congr rfl fun σ hσ => bernE_entY H (hΩ hσ) p i j hd,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  unfold margM margP
  split_ifs
  · field_simp
  · field_simp
    ring

/-- The lower bound for one entry: `𝔼 Z ≥ (p / 8) (M_ij - P_ij)² / (M_ij + P_ij)` for
`p ∈ [1/2, 1]` and `d_i ≥ 4`. -/
lemma entry_bound {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) (hne : Ω.Nonempty)
    (i j : W) (hd : 4 ≤ H.degree i) {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    p / 8 * ((margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j))
      ≤ revealE Ω p (entZ H Ω i j) := by
  have hp0 : 0 ≤ p := by linarith
  have hppos : 0 < p := by linarith
  have hZ0 : 0 ≤ revealE Ω p (entZ H Ω i j) :=
    revealE_nonneg hp0 hp1 fun σ _ R => entZ_nonneg H Ω i j σ R
  have hcs := revealE_cs (Ω := Ω) hp0 hp1
    (r := fun σ R => entX Ω i j σ R - entY H i j σ R) (f := entZ H Ω i j)
    (g := fun σ R => entX Ω i j σ R + entY H i j σ R)
    (fun σ _ R => entZ_nonneg H Ω i j σ R)
    (fun σ _ R => add_nonneg (entX_nonneg Ω i j σ R) (entY_nonneg H i j σ R))
    (fun σ _ R => entX_sub_entY_sq H Ω i j σ R)
  rw [revealE_sub, revealE_add, revealE_entX, revealE_entY H hΩ hne p i j (by omega)] at hcs
  have hM : 0 ≤ margM Ω i j := by
    unfold margM
    positivity
  have hP : 0 ≤ margP H i j := by
    unfold margP
    split_ifs
    · positivity
    · exact le_rfl
  have hd4 : (4 : ℝ) ≤ (H.degree i : ℝ) := by exact_mod_cast hd
  have hq0 : 0 ≤ (1 - p) ^ H.degree i := pow_nonneg (by linarith) _
  have hb : beta p (H.degree i) * (H.degree i : ℝ) = 1 - (1 - p) ^ H.degree i := by
    unfold beta
    rw [div_mul_cancel₀]
    intro h
    linarith
  have hb0 : 0 ≤ beta p (H.degree i) := by
    unfold beta
    exact div_nonneg (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))) (by linarith)
  have hb1 : beta p (H.degree i) ≤ 1 / 4 := by nlinarith
  have hg : gamma p (H.degree i) * ((H.degree i : ℝ) - 1) = p - beta p (H.degree i) := by
    unfold gamma
    rw [div_mul_cancel₀]
    intro h
    linarith
  have hg0 : 0 ≤ gamma p (H.degree i) := by
    unfold gamma
    exact div_nonneg (by linarith) (by linarith)
  generalize margM Ω i j = M at *
  generalize margP H i j = P at *
  generalize revealE Ω p (entZ H Ω i j) = E at *
  generalize beta p (H.degree i) = b at *
  generalize gamma p (H.degree i) = g at *
  generalize (H.degree i : ℝ) = d at *
  have h1 : p / 2 ≤ g * d := by nlinarith
  have h2 : g * d ≤ 2 * p := by nlinarith
  have e1 : p * M - ((b - g) * M + g * d * P) = g * d * (M - P) := by
    linear_combination (-M) * hg
  have e2 : p * M + ((b - g) * M + g * d * P) ≤ 2 * p * (M + P) := by
    have a1 : (p + b - g) * M ≤ 2 * p * M := mul_le_mul_of_nonneg_right (by linarith) hM
    have a2 : g * d * P ≤ 2 * p * P := mul_le_mul_of_nonneg_right h2 hP
    linarith
  rw [e1] at hcs
  have h3 : (g * d * (M - P)) ^ 2 ≤ E * (2 * p * (M + P)) :=
    hcs.trans (mul_le_mul_of_nonneg_left e2 hZ0)
  have h4 : (p / 2) ^ 2 * (M - P) ^ 2 ≤ (g * d * (M - P)) ^ 2 := by
    rw [mul_pow (g * d)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h1 2) (sq_nonneg _)
  rcases (add_nonneg hM hP).eq_or_lt with h0 | h0
  · rw [← h0]
    simpa using hZ0
  · rw [← mul_div_assoc, div_le_iff₀ h0]
    have h5 : p * (p / 8 * (M - P) ^ 2) ≤ p * (E * (M + P)) := by linarith
    exact le_of_mul_le_mul_left h5 hppos

end Entry

/-! ### The lower bound for `J(p)` on `[1/2, 1]` -/

section Main

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

lemma sum_sum_ite (R T : Finset W) (f : W → W → ℝ) :
    ∑ i, ∑ j, (if i ∈ R ∧ j ∈ T then f i j else 0) = ∑ i ∈ R, ∑ j ∈ T, f i j := by
  have h1 : ∀ i : W, ∑ j, (if i ∈ R ∧ j ∈ T then f i j else 0)
      = if i ∈ R then ∑ j ∈ T, f i j else 0 := by
    intro i
    by_cases hi : i ∈ R
    · simp only [hi, true_and, ite_true]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite_mem, Finset.univ_inter]

/-- `J(p) ≥ (p / 16) ∑_{i,j} (M_ij - P_ij)² / (M_ij + P_ij)` for `p ∈ [1/2, 1]` when all degrees
are at least `4`. -/
lemma revealJ_ge {Ω : Finset (Equiv.Perm W)} (hΩ : Ω ⊆ suppPerms H) (hne : Ω.Nonempty)
    (hdeg : ∀ v, 4 ≤ H.degree v) {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    p / 16 * ∑ i, ∑ j, (margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j)
      ≤ revealJ H Ω p := by
  have hp0 : 0 ≤ p := by linarith
  have h1 : revealE Ω p (fun σ R => 1 / 2 * ∑ i, ∑ j, entZ H Ω i j σ R) ≤ revealJ H Ω p := by
    unfold revealJ
    refine revealE_mono hp0 hp1 fun σ hσ R => ?_
    simp only [entZ]
    rw [sum_sum_ite]
    exact half_sum_le_revealK H hΩ hσ R
  rw [revealE_const_mul, revealE_sum] at h1
  have h2 : ∀ i : W, revealE Ω p (fun σ R => ∑ j, entZ H Ω i j σ R)
      = ∑ j, revealE Ω p (entZ H Ω i j) := fun i =>
    revealE_sum Finset.univ Ω p (fun j => entZ H Ω i j)
  rw [Finset.sum_congr rfl fun i _ => h2 i] at h1
  refine le_trans ?_ h1
  have h3 : p / 16 * ∑ i, ∑ j, (margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j)
      = 1 / 2 * ∑ i, ∑ j,
          p / 8 * ((margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j)) := by
    simp only [← Finset.mul_sum]
    ring
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    entry_bound H hΩ hne i j (hdeg i) hp hp1

end Main

end Marginal

open Reveal Marginal in
/-- **Lemma 6.2, (D.2)**: `∑_{i,j} (M_ij - P_ij)² / (M_ij + P_ij) ≤ 32 B₀(Ω)` when all degrees
are at least `4`. -/
theorem marginalBound : MarginalBound := by
  refine ⟨4, ?_⟩
  intro W _ _ H _ Ω hne hΩ hdeg
  have hint : ∀ x y : ℝ, IntervalIntegrable (revealPrimD H Ω) MeasureTheory.volume x y :=
    fun x y => (continuous_revealPrimD H Ω).intervalIntegrable x y
  have hnn : ∀ p : ℝ, 0 < p → p ≤ 1 → 0 ≤ revealPrimD H Ω p := by
    intro p hp hp1
    have h1 : 0 ≤ revealJ H Ω p := revealJ_nonneg H hΩ hp.le hp1
    rw [revealJ_eq H hΩ] at h1
    exact nonneg_of_mul_nonneg_right h1 hp
  rw [gapB0_eq_integral H hne]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)
  have n1 : 0 ≤ ∫ p in (0 : ℝ)..(1 / 2), revealPrimD H Ω p := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (intervalIntegrable_const (c := (0 : ℝ))) (hint 0 (1 / 2))
      (fun x hx => hnn x hx.1 (by linarith [hx.2]))
    simpa using h
  have n3 : (∑ i, ∑ j, (margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j)) / 32
      ≤ ∫ p in (1 / 2 : ℝ)..1, revealPrimD H Ω p := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (intervalIntegrable_const
        (c := (∑ i, ∑ j, (margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j)) / 16))
      (hint (1 / 2) 1) (fun p hp => ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    · have hp0 : 0 < p := by linarith [hp.1]
      have h1 := revealJ_ge H hΩ hne hdeg hp.1 hp.2
      rw [revealJ_eq H hΩ] at h1
      have h2 : p * ((∑ i, ∑ j, (margM Ω i j - margP H i j) ^ 2
          / (margM Ω i j + margP H i j)) / 16) ≤ p * revealPrimD H Ω p := by linarith
      exact le_of_mul_le_mul_left h2 hp0
  linarith

end Fixed

end UpperMatching
