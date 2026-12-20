import UpperMatching.Interior.Statements
import UpperMatching.Block

/-!
# Proposition 5.1: the fixed-size bound

`proof.md`, lines 535–561 (E.1).  For every fixed size `k` there is `N₀` with
`m_k(G) ≤ m_k(H)` for all `d`-regular graphs `G` on `2 d r` vertices with `N = d r ≥ N₀`, where
`H = r · K_{d,d}`.

The route is the discrete form of the source argument.  With `c_j(F) = [z^j] z F'/F`
(`logDerivCoeff`), the identity `z F' = (z F'/F) F` gives the recurrence
`j m_j = ∑_{i=1}^{j} c_i m_{j-i}` (`FixedSizeAux.coeff_recurrence`).  Subtracting the recurrences
of the two graphs, the differences `Δ_j = m_j(H) - m_j(G)` satisfy
`j Δ_j = ∑_{i=1}^{j} (ℓ_i m_{j-i}(H) + c_i(G) Δ_{j-i})`, `ℓ_i = c_i(H) - c_i(G)`.
After division by powers of the number of edges `M = N d` all the quantities are bounded
(`FixedSizeAux.Hyp`), and an induction on `j` (`FixedSizeAux.key`) gives constants `0 < a ≤ A` with
`a σ ≤ Δ_j / M^j ≤ A σ` for `4 ≤ j ≤ k` and `1/N` small, where `σ = T/M³ + U/M⁴`.

* `FixedSizeAux.coeff_recurrence`: the recurrence for the coefficients of a polynomial;
* `FixedSizeAux.matchCount_le_pow`: `m_j ≤ M^j`;
* `FixedSizeAux.key`, `FixedSizeAux.nonneg`: the induction for the normalised recurrence;
* `fixedSize_of : TreeExpansion → FixedSize`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace FixedSizeAux

/-! ### The recurrence for the coefficients -/

/-- The constant coefficient of `z F'/F` is zero. -/
lemma logDerivCoeff_zero (F : ℚ[X]) : logDerivCoeff F 0 = 0 := by
  unfold logDerivCoeff
  rw [PowerSeries.coeff_mul]
  simp [Polynomial.coeff_coe]

/-- `z F' = (z F'/F) F`, coefficientwise: `j [z^j]F = ∑_{i=1}^{j} c_i [z^{j-i}]F`. -/
lemma coeff_recurrence (F : ℚ[X]) (hF : F.coeff 0 ≠ 0) (j : ℕ) :
    (j : ℚ) * F.coeff j
      = ∑ i ∈ Finset.range j, logDerivCoeff F (i + 1) * F.coeff (j - (i + 1)) := by
  have hc : PowerSeries.constantCoeff (F : PowerSeries ℚ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have hmul : (((X * derivative F : ℚ[X]) : PowerSeries ℚ) * ((F : ℚ[X]) : PowerSeries ℚ)⁻¹)
      * (F : PowerSeries ℚ) = ((X * derivative F : ℚ[X]) : PowerSeries ℚ) := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]
  have h := congrArg (PowerSeries.coeff j) hmul
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  have h0 := logDerivCoeff_zero F
  unfold logDerivCoeff at h0
  simp only [h0, zero_mul, add_zero, Polynomial.coeff_coe] at h
  have hl : (X * derivative F : ℚ[X]).coeff j = (j : ℚ) * F.coeff j := by
    rcases j with _ | j
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [hl] at h
  rw [← h]
  rfl

/-! ### The trivial upper bound `m_j ≤ M^j` -/

/-- A matching with `j` edges is a set of `j` edges. -/
lemma matchCount_le_pow {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    matchCount G j ≤ matchCount G 1 ^ j := by
  have hE : edgesIn G Finset.univ = G.edgeFinset := by
    ext e
    rw [mem_edgesIn, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, fun v _ => Finset.mem_univ v⟩⟩
  rw [matchCount_one, matchCount_eq_card, ← hE]
  have hsub : ((matchFam G Finset.univ).filter fun M => M.card = j)
      ⊆ Finset.powersetCard j (edgesIn G Finset.univ) := by
    intro M hM
    rw [Finset.mem_filter, matchFam, Finset.mem_filter, Finset.mem_powerset] at hM
    exact Finset.mem_powersetCard.mpr ⟨hM.1.1, hM.2⟩
  calc ((matchFam G Finset.univ).filter fun M => M.card = j).card
      ≤ (Finset.powersetCard j (edgesIn G Finset.univ)).card := Finset.card_le_card hsub
    _ = (edgesIn G Finset.univ).card.choose j := Finset.card_powersetCard _ _
    _ ≤ (edgesIn G Finset.univ).card ^ j := Nat.choose_le_pow _ _

/-! ### The normalised recurrence -/

/-- The recurrence for the normalised differences `Δ_j = (m_j(H) - m_j(G)) / M^j`, with
`x = 1/N`, `τ = T/M³`, `υ = U/M⁴`, `ℓ_j`, `c_j`, `h_j` the normalised `Inst.ell`, logarithmic
derivative coefficients of `G` and matching counts of the benchmark. -/
structure Hyp (C₀ B x τ υ : ℝ) (ℓ c h Δ : ℕ → ℝ) : Prop where
  x0 : 0 ≤ x
  x1 : x ≤ 1
  τ0 : 0 ≤ τ
  υ0 : 0 ≤ υ
  recur : ∀ j : ℕ, (j : ℝ) * Δ j
    = ∑ i ∈ Finset.range j, (ℓ (i + 1) * h (j - (i + 1)) + c (i + 1) * Δ (j - (i + 1)))
  Δ0 : Δ 0 = 0
  ℓ1 : ℓ 1 = 0
  ℓ2 : ℓ 2 = 0
  ℓ3 : ℓ 3 = 3 * τ
  ℓ4 : |ℓ 4 - υ / 2| ≤ C₀ * τ * x
  ℓ5 : ∀ j, 5 ≤ j → |ℓ j| ≤ C₀ * B ^ j * (τ + υ) * x
  c1 : c 1 = 1
  c2 : ∀ j, 2 ≤ j → |c j| ≤ B ^ j * x
  h0 : h 0 = 1
  hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1

namespace Hyp

variable {C₀ B x τ υ : ℝ} {ℓ c h Δ : ℕ → ℝ}

lemma Δ1 (H : Hyp C₀ B x τ υ ℓ c h Δ) : Δ 1 = 0 := by
  have h1 := H.recur 1
  simpa [Finset.sum_range_succ, H.ℓ1, H.Δ0] using h1

lemma Δ2 (H : Hyp C₀ B x τ υ ℓ c h Δ) : Δ 2 = 0 := by
  have h1 := H.recur 2
  simpa [Finset.sum_range_succ, H.ℓ1, H.ℓ2, H.Δ0, H.Δ1] using h1

lemma Δ3 (H : Hyp C₀ B x τ υ ℓ c h Δ) : Δ 3 = τ := by
  have h1 := H.recur 3
  simp [Finset.sum_range_succ, H.ℓ1, H.ℓ2, H.ℓ3, H.Δ0, H.Δ1, H.Δ2, H.h0] at h1
  linarith

lemma Δ4 (H : Hyp C₀ B x τ υ ℓ c h Δ) : 4 * Δ 4 = τ + 3 * τ * h 1 + ℓ 4 := by
  have h1 := H.recur 4
  simp [Finset.sum_range_succ, H.ℓ1, H.ℓ2, H.ℓ3, H.Δ0, H.Δ1, H.Δ2, H.Δ3, H.h0, H.c1] at h1
  linarith

/-- A lower bound for `ℓ_i`, small when `x` is small. -/
lemma ℓ_lower (H : Hyp C₀ B x τ υ ℓ c h Δ) (hC : 0 < C₀) (hB : 1 ≤ B) (i : ℕ) (hi : 1 ≤ i) :
    -(C₀ * B ^ i * (τ + υ) * x) ≤ ℓ i := by
  have hBi : 1 ≤ B ^ i := one_le_pow₀ hB
  have hσ : 0 ≤ τ + υ := add_nonneg H.τ0 H.υ0
  have hx := H.x0
  have hτ := H.τ0
  have hυ := H.υ0
  have hE : 0 ≤ C₀ * B ^ i * (τ + υ) * x := by positivity
  obtain rfl | rfl | rfl | rfl | h5 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i := by omega
  · rw [H.ℓ1]; linarith
  · rw [H.ℓ2]; linarith
  · rw [H.ℓ3]; linarith
  · have h4 := (abs_le.mp H.ℓ4).1
    have e1 : C₀ * τ * x ≤ C₀ * B ^ 4 * (τ + υ) * x := by
      have : C₀ * τ ≤ C₀ * B ^ 4 * (τ + υ) := by
        have : C₀ * τ ≤ C₀ * B ^ 4 * τ := by nlinarith [mul_nonneg hC.le hτ]
        have : 0 ≤ C₀ * B ^ 4 * υ := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right this hx
    linarith
  · have := (abs_le.mp (H.ℓ5 i h5)).1
    linarith

/-- A crude bound for `|ℓ_i|`. -/
lemma ℓ_abs (H : Hyp C₀ B x τ υ ℓ c h Δ) (hC : 0 < C₀) (hB : 1 ≤ B) (i : ℕ) (hi : 1 ≤ i) :
    |ℓ i| ≤ (3 + C₀ * B ^ i) * (τ + υ) := by
  have hBi : 1 ≤ B ^ i := one_le_pow₀ hB
  have hσ : 0 ≤ τ + υ := add_nonneg H.τ0 H.υ0
  have hx := H.x0
  have hx1 := H.x1
  have hτ := H.τ0
  have hυ := H.υ0
  have hP : 0 ≤ C₀ * B ^ i * (τ + υ) := by positivity
  have hP' : C₀ * τ ≤ C₀ * B ^ i * (τ + υ) := by
    have : C₀ * τ ≤ C₀ * B ^ i * τ := by nlinarith [mul_nonneg hC.le hτ]
    have : 0 ≤ C₀ * B ^ i * υ := by positivity
    linarith
  obtain rfl | rfl | rfl | rfl | h5 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i := by omega
  · rw [H.ℓ1, abs_zero]; nlinarith
  · rw [H.ℓ2, abs_zero]; nlinarith
  · rw [H.ℓ3, abs_of_nonneg (by positivity)]; nlinarith
  · have h4 := abs_le.mp H.ℓ4
    have e1 : C₀ * τ * x ≤ C₀ * τ := mul_le_of_le_one_right (by positivity) hx1
    rw [abs_le]
    constructor <;> nlinarith
  · have h := H.ℓ5 i h5
    have e1 : C₀ * B ^ i * (τ + υ) * x ≤ C₀ * B ^ i * (τ + υ) := mul_le_of_le_one_right hP hx1
    nlinarith

/-- One step of the recurrence: `(j+1) Δ_{j+1} = Δ_j + (error)`. -/
lemma step (H : Hyp C₀ B x τ υ ℓ c h Δ) (hC : 0 < C₀) (hB : 1 ≤ B) {A : ℝ} (hA : 1 ≤ A)
    (j : ℕ) (hprev : ∀ j', j' ≤ j → |Δ j'| ≤ A * (τ + υ)) :
    Δ j - j * ((C₀ + A) * B ^ (j + 1) * (τ + υ) * x) ≤ ((j : ℝ) + 1) * Δ (j + 1) ∧
      ((j : ℝ) + 1) * Δ (j + 1) ≤ Δ j + j * ((3 + (C₀ + A) * B ^ (j + 1)) * (τ + υ)) := by
  have hσ : 0 ≤ τ + υ := add_nonneg H.τ0 H.υ0
  have hx := H.x0
  have hx1 := H.x1
  have hrec := H.recur (j + 1)
  rw [Finset.sum_range_succ'] at hrec
  have e0 : ℓ (0 + 1) * h (j + 1 - (0 + 1)) + c (0 + 1) * Δ (j + 1 - (0 + 1)) = Δ j := by
    simp [H.ℓ1, H.c1]
  rw [e0, Nat.cast_add, Nat.cast_one] at hrec
  have hBj : 1 ≤ B ^ (j + 1) := one_le_pow₀ hB
  have hterm : ∀ i ∈ Finset.range j,
      -((C₀ + A) * B ^ (j + 1) * (τ + υ) * x)
        ≤ ℓ (i + 1 + 1) * h (j + 1 - (i + 1 + 1)) + c (i + 1 + 1) * Δ (j + 1 - (i + 1 + 1)) ∧
      ℓ (i + 1 + 1) * h (j + 1 - (i + 1 + 1)) + c (i + 1 + 1) * Δ (j + 1 - (i + 1 + 1))
        ≤ (3 + (C₀ + A) * B ^ (j + 1)) * (τ + υ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hB0 : 0 ≤ B := by linarith
    have hBi1 : 1 ≤ B ^ (i + 1 + 1) := one_le_pow₀ hB
    have hBi : B ^ (i + 1 + 1) ≤ B ^ (j + 1) := pow_le_pow_right₀ hB (by omega)
    obtain ⟨ht0, ht1⟩ := H.hh (j + 1 - (i + 1 + 1))
    have hΔ := hprev (j + 1 - (i + 1 + 1)) (by omega)
    have hc := H.c2 (i + 1 + 1) (by omega)
    have hl := H.ℓ_lower hC hB (i + 1 + 1) (by omega)
    have hla := H.ℓ_abs hC hB (i + 1 + 1) (by omega)
    generalize ℓ (i + 1 + 1) = L at hl hla ⊢
    generalize h (j + 1 - (i + 1 + 1)) = t at ht0 ht1 ⊢
    generalize c (i + 1 + 1) = cc at hc ⊢
    generalize Δ (j + 1 - (i + 1 + 1)) = D at hΔ ⊢
    generalize B ^ (i + 1 + 1) = Bi at hBi1 hBi hc hl hla
    generalize B ^ (j + 1) = Bj at hBj hBi ⊢
    -- the product `cc * D`
    have hcD : |cc * D| ≤ Bi * x * (A * (τ + υ)) := by
      rw [abs_mul]
      exact mul_le_mul hc hΔ (abs_nonneg _) (by positivity)
    have hcD' := abs_le.mp hcD
    -- the product `L * t`
    have hE : 0 ≤ C₀ * Bi * (τ + υ) * x := by positivity
    have hLt1 : -(C₀ * Bi * (τ + υ) * x) ≤ L * t := by
      have h1 : -(C₀ * Bi * (τ + υ) * x) * t ≤ L * t := mul_le_mul_of_nonneg_right hl ht0
      have h2 : C₀ * Bi * (τ + υ) * x * t ≤ C₀ * Bi * (τ + υ) * x :=
        mul_le_of_le_one_right hE ht1
      linarith
    have hLt2 : L * t ≤ (3 + C₀ * Bi) * (τ + υ) := by
      have h1 : L * t ≤ |L| * t := mul_le_mul_of_nonneg_right (le_abs_self L) ht0
      have h2 : |L| * t ≤ |L| := mul_le_of_le_one_right (abs_nonneg L) ht1
      linarith
    have hAσx : 0 ≤ (C₀ + A) * (τ + υ) * x := by positivity
    have hAσ : 0 ≤ (C₀ + A) * (τ + υ) := by positivity
    have e1 : (C₀ + A) * (τ + υ) * x * Bi ≤ (C₀ + A) * (τ + υ) * x * Bj :=
      mul_le_mul_of_nonneg_left hBi hAσx
    have e2 : (C₀ + A) * (τ + υ) * Bi ≤ (C₀ + A) * (τ + υ) * Bj :=
      mul_le_mul_of_nonneg_left hBi hAσ
    have e3 : Bi * x * (A * (τ + υ)) ≤ Bi * (A * (τ + υ)) := by
      have : Bi * (A * (τ + υ)) * x ≤ Bi * (A * (τ + υ)) :=
        mul_le_of_le_one_right (by positivity) hx1
      linarith
    constructor
    · linarith
    · linarith
  have hlow := Finset.card_nsmul_le_sum (Finset.range j) _ _ (fun i hi => (hterm i hi).1)
  have hupp := Finset.sum_le_card_nsmul (Finset.range j) _ _ (fun i hi => (hterm i hi).2)
  rw [Finset.card_range, nsmul_eq_mul] at hlow hupp
  constructor
  · linarith
  · linarith

end Hyp

/-- The induction: for `4 ≤ j ≤ n + 4` the normalised difference `Δ_j` is between two positive
multiples of `τ + υ`, when `x` is small. -/
lemma key (C₀ B : ℝ) (hC : 0 < C₀) (hB : 1 ≤ B) (n : ℕ) :
    ∃ a A x₀ : ℝ, 0 < a ∧ 1 ≤ A ∧ 0 < x₀ ∧
      ∀ (x τ υ : ℝ) (ℓ c h Δ : ℕ → ℝ), Hyp C₀ B x τ υ ℓ c h Δ → x ≤ x₀ →
        (∀ j, j ≤ n + 4 → |Δ j| ≤ A * (τ + υ)) ∧
        (∀ j, 4 ≤ j → j ≤ n + 4 → a * (τ + υ) ≤ Δ j) := by
  induction n with
  | zero =>
    refine ⟨1 / 8, 1 + C₀, 1 / (2 * C₀), by norm_num, by linarith, by positivity, ?_⟩
    intro x τ υ ℓ c h Δ H hx
    have hσ : 0 ≤ τ + υ := add_nonneg H.τ0 H.υ0
    have hτ := H.τ0
    have hυ := H.υ0
    have hx0 := H.x0
    have hx1 := H.x1
    have hCx : C₀ * x ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hx
      linarith
    have h4 := H.Δ4
    have hℓ4 := abs_le.mp H.ℓ4
    obtain ⟨hh0, hh1⟩ := H.hh 1
    have e1 : C₀ * τ * x ≤ τ / 2 := by nlinarith
    have e2 : C₀ * τ * x ≤ C₀ * τ := mul_le_of_le_one_right (by positivity) hx1
    have e3 : 0 ≤ τ * h 1 := by positivity
    have e4 : τ * h 1 ≤ τ := mul_le_of_le_one_right hτ hh1
    have e5 : 0 ≤ C₀ * υ := by positivity
    have hlo : 1 / 8 * (τ + υ) ≤ Δ 4 := by linarith
    have hup : Δ 4 ≤ (1 + C₀) * (τ + υ) := by nlinarith
    have hA0 : 0 ≤ (1 + C₀) * (τ + υ) := by positivity
    constructor
    · intro j hj
      have hj' : j ≤ 4 := by omega
      interval_cases j
      · rw [H.Δ0, abs_zero]; exact hA0
      · rw [H.Δ1, abs_zero]; exact hA0
      · rw [H.Δ2, abs_zero]; exact hA0
      · rw [H.Δ3, abs_of_nonneg hτ]; nlinarith
      · rw [abs_le]; constructor <;> linarith
    · intro j hj4 hj
      have hj' : j = 4 := by omega
      subst hj'
      exact hlo
  | succ n ih =>
    obtain ⟨a, A, x₀, ha, hA, hx₀, ih⟩ := ih
    set m : ℕ := n + 4 with hm
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by
      have : 4 ≤ m := by omega
      exact_mod_cast this
    have hBm : 1 ≤ B ^ (m + 1) := one_le_pow₀ hB
    set D : ℝ := m * ((C₀ + A) * B ^ (m + 1)) with hD
    have hDpos : 0 < D := by positivity
    set A' : ℝ := A + m * (3 + (C₀ + A) * B ^ (m + 1)) with hA'
    have hAA' : A ≤ A' := by
      have : 0 ≤ (m : ℝ) * (3 + (C₀ + A) * B ^ (m + 1)) := by positivity
      linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    refine ⟨a / (2 * (m + 1)), A', min x₀ (a / (2 * D)), by positivity, by linarith,
      lt_min hx₀ (by positivity), ?_⟩
    intro x τ υ ℓ c h Δ H hx
    have hσ : 0 ≤ τ + υ := add_nonneg H.τ0 H.υ0
    obtain ⟨ih1, ih2⟩ := ih x τ υ ℓ c h Δ H (hx.trans (min_le_left _ _))
    have hxD : D * x ≤ a / 2 := by
      have h1 := hx.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    obtain ⟨hs1, hs2⟩ := H.step hC hB hA m ih1
    have hΔm := ih2 m (by omega) le_rfl
    have hΔm' := (abs_le.mp (ih1 m le_rfl)).2
    -- lower bound
    have hlo : a / 2 * (τ + υ) ≤ ((m : ℝ) + 1) * Δ (m + 1) := by
      have e : (m : ℝ) * ((C₀ + A) * B ^ (m + 1) * (τ + υ) * x) = D * x * (τ + υ) := by
        rw [hD]; ring
      rw [e] at hs1
      have : D * x * (τ + υ) ≤ a / 2 * (τ + υ) := mul_le_mul_of_nonneg_right hxD hσ
      linarith
    have hup : ((m : ℝ) + 1) * Δ (m + 1) ≤ A' * (τ + υ) := by
      have e : A' * (τ + υ) = A * (τ + υ) + m * ((3 + (C₀ + A) * B ^ (m + 1)) * (τ + υ)) := by
        rw [hA']; ring
      rw [e]
      linarith
    have hlo' : a / (2 * (m + 1)) * (τ + υ) ≤ Δ (m + 1) := by
      have e : a / (2 * ((m : ℝ) + 1)) * (τ + υ) = a / 2 * (τ + υ) / ((m : ℝ) + 1) := by
        field_simp
      rw [e, div_le_iff₀ hm1]
      linarith
    have hΔ0 : 0 ≤ Δ (m + 1) := le_trans (by positivity) hlo'
    have hup' : Δ (m + 1) ≤ A' * (τ + υ) := by nlinarith
    have ha' : a / (2 * ((m : ℝ) + 1)) ≤ a := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    constructor
    · intro j hj
      rcases Nat.lt_or_ge j (m + 1) with hlt | hge
      · exact (ih1 j (by omega)).trans (mul_le_mul_of_nonneg_right hAA' hσ)
      · have hj' : j = m + 1 := by omega
        subst hj'
        rw [abs_of_nonneg hΔ0]
        exact hup'
    · intro j hj4 hj
      rcases Nat.lt_or_ge j (m + 1) with hlt | hge
      · exact (mul_le_mul_of_nonneg_right ha' hσ).trans (ih2 j hj4 (by omega))
      · have hj' : j = m + 1 := by omega
        subst hj'
        exact hlo'

/-- The normalised differences are nonnegative when `x` is small. -/
lemma nonneg (C₀ B : ℝ) (hC : 0 < C₀) (hB : 1 ≤ B) (k : ℕ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (x τ υ : ℝ) (ℓ c h Δ : ℕ → ℝ), Hyp C₀ B x τ υ ℓ c h Δ → x ≤ x₀ →
      0 ≤ Δ k := by
  obtain ⟨a, A, x₀, ha, hA, hx₀, hkey⟩ := key C₀ B hC hB k
  refine ⟨x₀, hx₀, ?_⟩
  intro x τ υ ℓ c h Δ H hx
  have hσ : 0 ≤ τ + υ := add_nonneg H.τ0 H.υ0
  by_cases hk : 4 ≤ k
  · exact le_trans (by positivity) ((hkey x τ υ ℓ c h Δ H hx).2 k hk (by omega))
  · have hk' : k ≤ 3 := by omega
    interval_cases k
    · rw [H.Δ0]
    · rw [H.Δ1]
    · rw [H.Δ2]
    · rw [H.Δ3]; exact H.τ0

/-! ### The instance satisfies the normalised recurrence -/

lemma aux_pow1 {N d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (a e : ℕ) (he : 1 ≤ e) :
    d ^ e ≤ 1 / (N * d) ^ a * (1 / N) * (N * d) ^ (a + e) := by
  have hN0 : 0 < N := by linarith
  have hNe : N ≤ N ^ e := le_self_pow₀ hN (by omega)
  have e1 : 1 / (N * d) ^ a * (1 / N) * (N * d) ^ (a + e) = N ^ e / N * d ^ e := by
    rw [pow_add, mul_pow N d e]
    field_simp
  rw [e1]
  have h1 : 1 ≤ N ^ e / N := by
    rw [le_div_iff₀ hN0]; linarith
  have h2 := pow_pos hd e
  nlinarith

lemma aux_pow2 {N d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (j : ℕ) (hj : 2 ≤ j) :
    N * d ^ j ≤ 1 / N * (N * d) ^ j := by
  have hN0 : 0 < N := by linarith
  have e1 : 1 / N * (N * d) ^ j = N ^ j / N * d ^ j := by
    rw [mul_pow]
    field_simp
  have h2 : N ^ 2 ≤ N ^ j := pow_le_pow_right₀ hN hj
  have h1 : N ≤ N ^ j / N := by
    rw [le_div_iff₀ hN0]; nlinarith
  rw [e1]
  exact mul_le_mul_of_nonneg_right h1 (pow_pos hd j).le

/-- The recurrences of two polynomials, subtracted and normalised by powers of `M`. -/
lemma recur_norm {M : ℝ} (hM : 0 < M) (mG mH cG cH : ℕ → ℝ)
    (hG : ∀ j : ℕ, (j : ℝ) * mG j = ∑ i ∈ Finset.range j, cG (i + 1) * mG (j - (i + 1)))
    (hH : ∀ j : ℕ, (j : ℝ) * mH j = ∑ i ∈ Finset.range j, cH (i + 1) * mH (j - (i + 1)))
    (j : ℕ) :
    (j : ℝ) * ((mH j - mG j) / M ^ j)
      = ∑ i ∈ Finset.range j,
          ((cH (i + 1) - cG (i + 1)) / M ^ (i + 1) * (mH (j - (i + 1)) / M ^ (j - (i + 1)))
            + cG (i + 1) / M ^ (i + 1)
              * ((mH (j - (i + 1)) - mG (j - (i + 1))) / M ^ (j - (i + 1)))) := by
  have key : ∀ i ∈ Finset.range j,
      ((cH (i + 1) - cG (i + 1)) / M ^ (i + 1) * (mH (j - (i + 1)) / M ^ (j - (i + 1)))
            + cG (i + 1) / M ^ (i + 1)
              * ((mH (j - (i + 1)) - mG (j - (i + 1))) / M ^ (j - (i + 1))))
        = (cH (i + 1) * mH (j - (i + 1)) - cG (i + 1) * mG (j - (i + 1))) / M ^ j := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e : M ^ j = M ^ (i + 1) * M ^ (j - (i + 1)) := by
      rw [← pow_add]; congr 1; omega
    have h1 : M ^ (i + 1) ≠ 0 := (pow_pos hM _).ne'
    have h2 : M ^ (j - (i + 1)) ≠ 0 := (pow_pos hM _).ne'
    rw [e]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_div, Finset.sum_sub_distrib, ← hG, ← hH]
  ring

section Instance

variable (Γ : Inst)

/-- The number of edges `M = N d` as a real number. -/
noncomputable def Mr : ℝ := (Γ.N : ℝ) * Γ.d

lemma d_pos (hN : 1 ≤ Γ.N) : 1 ≤ Γ.d := by
  unfold Inst.N at hN
  rcases Nat.eq_zero_or_pos Γ.d with h | h
  · rw [h, Nat.zero_mul] at hN
    omega
  · exact h

lemma Mr_pos (hN : 1 ≤ Γ.N) : 0 < Mr Γ := by
  have h1 : (1 : ℝ) ≤ Γ.N := by exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ Γ.d := by exact_mod_cast d_pos Γ hN
  unfold Mr
  positivity

lemma matchCount_one_G : (matchCount Γ.G 1 : ℝ) = Mr Γ := by
  rw [matchCount_one_of_regular Γ.G Γ.d Γ.r Γ.hreg Γ.hV]
  unfold Mr Inst.N
  push_cast
  ring

lemma matchCount_one_H : (matchCount (blockGraph Γ.d Γ.r) 1 : ℝ) = Mr Γ := by
  rw [matchCount_one_of_regular (blockGraph Γ.d Γ.r) Γ.d Γ.r (blockGraph_isRegular _ _)
    (card_blockGraph_vertices _ _)]
  unfold Mr Inst.N
  push_cast
  ring

lemma recG (j : ℕ) :
    (j : ℝ) * (matchCount Γ.G j : ℝ)
      = ∑ i ∈ Finset.range j, ((logDerivCoeff (matchPoly Γ.G Finset.univ) (i + 1) : ℚ) : ℝ)
          * (matchCount Γ.G (j - (i + 1)) : ℝ) := by
  have h := coeff_recurrence (matchPoly Γ.G Finset.univ)
    (by rw [matchPoly_coeff, matchCount_zero]; norm_num) j
  simp only [matchPoly_coeff] at h
  exact_mod_cast h

lemma recH (j : ℕ) :
    (j : ℝ) * (matchCount (blockGraph Γ.d Γ.r) j : ℝ)
      = ∑ i ∈ Finset.range j, ((logDerivCoeff (blockPoly Γ.d ^ Γ.r) (i + 1) : ℚ) : ℝ)
          * (matchCount (blockGraph Γ.d Γ.r) (j - (i + 1)) : ℝ) := by
  have hco : ∀ n, (blockPoly Γ.d ^ Γ.r).coeff n = (matchCount (blockGraph Γ.d Γ.r) n : ℚ) :=
    fun n => by rw [← matchPoly_blockGraph, matchPoly_coeff]
  have h := coeff_recurrence (blockPoly Γ.d ^ Γ.r) (by rw [hco, matchCount_zero]; norm_num) j
  simp only [hco] at h
  exact_mod_cast h

/-- `c_1(G) = M`. -/
lemma logDerivCoeff_one : ((logDerivCoeff (matchPoly Γ.G Finset.univ) 1 : ℚ) : ℝ) = Mr Γ := by
  have h := recG Γ 1
  rw [Finset.sum_range_one] at h
  simp only [zero_add, Nat.sub_self, matchCount_zero, Nat.cast_one, one_mul, mul_one] at h
  rw [← h, matchCount_one_G]

/-- The normalised quantities of an instance with `N ≥ 1` satisfy `Hyp`. -/
theorem hyp_of_inst {C₀ B : ℝ} (hC : 0 < C₀) (hB : 1 ≤ B) (hN : 1 ≤ Γ.N)
    (h1 : Γ.ell 1 = 0) (h2 : Γ.ell 2 = 0) (h3 : Γ.ell 3 = 3 * (Γ.T : ℚ))
    (h4 : |((Γ.ell 4 : ℚ) : ℝ) - (Γ.U : ℝ) / 2| ≤ C₀ * Γ.d * Γ.T)
    (h5 : ∀ j : ℕ, 5 ≤ j → |((Γ.ell j : ℚ) : ℝ)|
      ≤ C₀ * B ^ j * ((Γ.T : ℝ) * (Γ.d : ℝ) ^ (j - 3) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (j - 4)))
    (hc : ∀ j : ℕ, 1 ≤ j →
      |((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ)| ≤ B ^ j * Γ.N * (Γ.d : ℝ) ^ j) :
    Hyp C₀ B (1 / (Γ.N : ℝ)) ((Γ.T : ℝ) / Mr Γ ^ 3) ((Γ.U : ℝ) / Mr Γ ^ 4)
      (fun j => (((logDerivCoeff (blockPoly Γ.d ^ Γ.r) j : ℚ) : ℝ)
        - ((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ)) / Mr Γ ^ j)
      (fun j => ((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ) / Mr Γ ^ j)
      (fun j => (matchCount (blockGraph Γ.d Γ.r) j : ℝ) / Mr Γ ^ j)
      (fun j => ((matchCount (blockGraph Γ.d Γ.r) j : ℝ) - (matchCount Γ.G j : ℝ)) / Mr Γ ^ j) := by
  have hNr : (1 : ℝ) ≤ Γ.N := by exact_mod_cast hN
  have hdr : (1 : ℝ) ≤ Γ.d := by exact_mod_cast d_pos Γ hN
  have hd0 : (0 : ℝ) < Γ.d := by linarith
  have hM := Mr_pos Γ hN
  have hMd : Mr Γ = (Γ.N : ℝ) * Γ.d := rfl
  have hB0 : 0 ≤ B := by linarith
  have hell : ∀ j, ((Γ.ell j : ℚ) : ℝ) = ((logDerivCoeff (blockPoly Γ.d ^ Γ.r) j : ℚ) : ℝ)
      - ((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ) := by
    intro j
    rw [Inst.ell, Rat.cast_sub]
  refine ⟨by positivity, ?_, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    exact hNr
  · exact recur_norm hM (fun j => (matchCount Γ.G j : ℝ))
      (fun j => (matchCount (blockGraph Γ.d Γ.r) j : ℝ))
      (fun j => ((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ))
      (fun j => ((logDerivCoeff (blockPoly Γ.d ^ Γ.r) j : ℚ) : ℝ)) (recG Γ) (recH Γ)
  · show ((matchCount (blockGraph Γ.d Γ.r) 0 : ℝ) - (matchCount Γ.G 0 : ℝ)) / Mr Γ ^ 0 = 0
    rw [matchCount_zero, matchCount_zero, sub_self, zero_div]
  · show (_ - _) / Mr Γ ^ 1 = 0
    rw [← hell, h1, Rat.cast_zero, zero_div]
  · show (_ - _) / Mr Γ ^ 2 = 0
    rw [← hell, h2, Rat.cast_zero, zero_div]
  · show (_ - _) / Mr Γ ^ 3 = 3 * ((Γ.T : ℝ) / Mr Γ ^ 3)
    rw [← hell, h3]
    push_cast
    ring
  · show |(_ - _) / Mr Γ ^ 4 - (Γ.U : ℝ) / Mr Γ ^ 4 / 2|
      ≤ C₀ * ((Γ.T : ℝ) / Mr Γ ^ 3) * (1 / (Γ.N : ℝ))
    rw [← hell]
    have e : ((Γ.ell 4 : ℚ) : ℝ) / Mr Γ ^ 4 - (Γ.U : ℝ) / Mr Γ ^ 4 / 2
        = (((Γ.ell 4 : ℚ) : ℝ) - (Γ.U : ℝ) / 2) / Mr Γ ^ 4 := by ring
    rw [e, abs_div, abs_of_pos (pow_pos hM 4), div_le_iff₀ (pow_pos hM 4)]
    refine h4.trans (le_of_eq ?_)
    rw [hMd]
    field_simp
  · intro j hj
    show |(_ - _) / Mr Γ ^ j|
      ≤ C₀ * B ^ j * ((Γ.T : ℝ) / Mr Γ ^ 3 + (Γ.U : ℝ) / Mr Γ ^ 4) * (1 / (Γ.N : ℝ))
    rw [← hell, abs_div, abs_of_pos (pow_pos hM j), div_le_iff₀ (pow_pos hM j)]
    refine (h5 j hj).trans ?_
    have a1 := aux_pow1 hNr hd0 3 (j - 3) (by omega)
    have a2 := aux_pow1 hNr hd0 4 (j - 4) (by omega)
    rw [show 3 + (j - 3) = j by omega, ← hMd] at a1
    rw [show 4 + (j - 4) = j by omega, ← hMd] at a2
    have hT : (0 : ℝ) ≤ Γ.T := Nat.cast_nonneg _
    have hU : (0 : ℝ) ≤ Γ.U := Nat.cast_nonneg _
    have b1 := mul_le_mul_of_nonneg_left a1 hT
    have b2 := mul_le_mul_of_nonneg_left a2 hU
    have b3 : (Γ.T : ℝ) * (Γ.d : ℝ) ^ (j - 3) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (j - 4)
        ≤ ((Γ.T : ℝ) / Mr Γ ^ 3 + (Γ.U : ℝ) / Mr Γ ^ 4) * (1 / (Γ.N : ℝ)) * Mr Γ ^ j := by
      calc (Γ.T : ℝ) * (Γ.d : ℝ) ^ (j - 3) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (j - 4)
          ≤ (Γ.T : ℝ) * (1 / Mr Γ ^ 3 * (1 / (Γ.N : ℝ)) * Mr Γ ^ j)
            + (Γ.U : ℝ) * (1 / Mr Γ ^ 4 * (1 / (Γ.N : ℝ)) * Mr Γ ^ j) := add_le_add b1 b2
        _ = _ := by ring
    calc C₀ * B ^ j * ((Γ.T : ℝ) * (Γ.d : ℝ) ^ (j - 3) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (j - 4))
        ≤ C₀ * B ^ j
          * (((Γ.T : ℝ) / Mr Γ ^ 3 + (Γ.U : ℝ) / Mr Γ ^ 4) * (1 / (Γ.N : ℝ)) * Mr Γ ^ j) :=
          mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = _ := by ring
  · show ((logDerivCoeff (matchPoly Γ.G Finset.univ) 1 : ℚ) : ℝ) / Mr Γ ^ 1 = 1
    rw [logDerivCoeff_one, pow_one, div_self hM.ne']
  · intro j hj
    show |((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ) / Mr Γ ^ j|
      ≤ B ^ j * (1 / (Γ.N : ℝ))
    rw [abs_div, abs_of_pos (pow_pos hM j), div_le_iff₀ (pow_pos hM j)]
    refine (hc j (by omega)).trans ?_
    have a1 := aux_pow2 hNr hd0 j hj
    rw [← hMd] at a1
    calc B ^ j * (Γ.N : ℝ) * (Γ.d : ℝ) ^ j = B ^ j * ((Γ.N : ℝ) * (Γ.d : ℝ) ^ j) := by ring
      _ ≤ B ^ j * (1 / (Γ.N : ℝ) * Mr Γ ^ j) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by ring
  · show (matchCount (blockGraph Γ.d Γ.r) 0 : ℝ) / Mr Γ ^ 0 = 1
    rw [matchCount_zero, Nat.cast_one, pow_zero, div_one]
  · intro j
    show 0 ≤ (matchCount (blockGraph Γ.d Γ.r) j : ℝ) / Mr Γ ^ j
      ∧ (matchCount (blockGraph Γ.d Γ.r) j : ℝ) / Mr Γ ^ j ≤ 1
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (pow_pos hM j), ← matchCount_one_H]
    exact_mod_cast matchCount_le_pow (blockGraph Γ.d Γ.r) j

end Instance

end FixedSizeAux

/-- **Proposition 5.1** (`proof.md`, lines 535–561): the fixed-size bound, from the rooted-tree
expansion.  (The assertion `NoDefect` is not needed on this route: when `T = U = 0` the
recurrence gives `m_k(H) = m_k(G)` directly.) -/
theorem fixedSize_of (htree : TreeExpansion) : FixedSize := by
  obtain ⟨C₀, B, hC, hB, htree⟩ := htree
  intro k
  obtain ⟨x₀, hx₀, hkey⟩ := FixedSizeAux.nonneg C₀ B hC hB k
  refine ⟨⌈1 / x₀⌉₊ + 1, ?_⟩
  intro V _ G _ d r hreg hV hN
  let Γ : Inst := ⟨V, G, d, r, hreg, hV⟩
  have hN' : ⌈1 / x₀⌉₊ + 1 ≤ Γ.N := hN
  have hN1 : 1 ≤ Γ.N := by omega
  obtain ⟨h1, h2, h3, h4, h5, hc⟩ := htree Γ
  have H := FixedSizeAux.hyp_of_inst Γ hC hB hN1 h1 h2 h3 h4 h5 (fun j hj => (hc j hj).1)
  have hNr : ((⌈1 / x₀⌉₊ : ℕ) : ℝ) + 1 ≤ (Γ.N : ℝ) := by exact_mod_cast hN'
  have hN0 : (0 : ℝ) < (Γ.N : ℝ) := by
    have : (0 : ℝ) ≤ ((⌈1 / x₀⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hx : 1 / (Γ.N : ℝ) ≤ x₀ := by
    have h6 := Nat.le_ceil (1 / x₀)
    have h7 : 1 / x₀ ≤ (Γ.N : ℝ) := by linarith
    rw [div_le_iff₀ hx₀] at h7
    rw [div_le_iff₀ hN0]
    linarith
  have hΔ := hkey _ _ _ _ _ _ _ H hx
  have hM := FixedSizeAux.Mr_pos Γ hN1
  have hpos := mul_nonneg hΔ (pow_pos hM k).le
  rw [div_mul_cancel₀ _ (pow_pos hM k).ne'] at hpos
  have hfin : (matchCount Γ.G k : ℝ) ≤ (matchCount (blockGraph Γ.d Γ.r) k : ℝ) := by linarith
  exact_mod_cast hfin

end UpperMatching
