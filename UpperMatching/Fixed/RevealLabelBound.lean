import UpperMatching.Fixed.Label.Core

/-!
# Section 6.3: the probabilistic core of Lemma 6.4 (`RevealLabelBound`)

`revealLabelBound_of : MarginalBound → LabelCost → RevealLabelBound` (`proof.md` 690–727,
(D.6), (D.7); article Section 6.3).

If the adjacency matrix of `H` (at most `κ d` vertices, degrees in `[d - C, d]`, permanent gap at
most `B`) has an eigenvalue `μ d` with `|μ| ≥ 9/10` and `d (1 - μ²) > M`, then
`J(p) ≥ 1 / (5184 C₁²)` for every `p ∈ [p₀, 1/2]`, where `C₁ ≥ 1` is the constant of the label
cost.  The constant does not depend on `C, κ, B, p₀`; `M` and `d₀` are explicit
(`Label.energyThreshold`).

## The route (`Label.revealJ_ge_of_mode`)

Scale the eigenvector by `∑ f_j² = d / 4`; then `|f_j| ≤ 1`.  Put `a_i = ∑_j P_{ij} f_j`,
`b_j = μ² f_j`, `X = ∑ P_{ij} (f_j - a_i)² ≥ (1 - μ²) d / 4 - O(1)`.

1. (`Label/Mode.lean`) `∑ P_{ij} (a_i - b_j)² ≥ μ⁴ X ≥ X / 2`.
2. (`Label/Slope.lean`) By the marginal bound for the subfamily of small slope, at least half of
   the supported permutations have `S(σ) = ∑_i (a_i - b_{σ i})² ≥ X / 4`.
3. (`Label/Setup.lean`) `𝔼 V ≤ 2 p X + O_p(1)`.
4. (`Label/Linear.lean`) `D = ∑_h ξ_h (a_h - b_{σ h}) + E` with `𝔼|E| = O_p(1)`, uniformly
   in `σ`.
5. (`Label/Core.lean`) For a witness with `S(σ) ≥ X / 4` the linear statistic has second moment
   `p (1 - p) S(σ)` and fourth moment at most four times its square, so its first absolute
   moment is at least half the root of the second.  Hence `𝔼|D| ≥ √(p X) / 24`, and the label
   cost gives the bound for `J(p)`.

All `O_p(1)` are explicit and bounded on `[p₀, 1/2]`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label

/-- The lower bound for `J(p)` from one near-unit mode, with explicit thresholds; the marginal
bound and the label cost for the graph `H` are hypotheses. -/
theorem revealJ_ge_of_mode {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {m₀ : ℕ}
    (hm : ∀ Ω' : Finset (Equiv.Perm W), Ω'.Nonempty → Ω' ⊆ suppPerms H →
      (∀ v, m₀ ≤ H.degree v) →
      ∑ i, ∑ j, (margM Ω' i j - margP H i j) ^ 2 / (margM Ω' i j + margP H i j)
        ≤ 32 * gapB0 H Ω')
    {C₁ : ℝ} (hC₁1 : 1 ≤ C₁)
    (hC₁ : ∀ f : W → ℝ, (∀ j, |f j| ≤ 1) → ∀ p : ℝ, 0 < p → p < 1 →
      revealE (suppPerms H) p (fun σ R => |labelD H σ R f|)
        ≤ C₁ * (Real.sqrt (revealJ H (suppPerms H) p
              * revealE (suppPerms H) p (fun σ R => labelV H σ R f))
            + revealJ H (suppPerms H) p))
    {C κ d : ℕ} {B p₀ p μ : ℝ} (hp₀ : 0 < p₀) (hpp₀ : p₀ ≤ p) (hp1 : p ≤ 1 / 2)
    (hd : 4 * C + C ^ 2 + m₀ + ⌈1 / p₀⌉₊ + 1 ≤ d)
    (hcard : Fintype.card W ≤ κ * d) (hdeg : ∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d)
    (hne : (suppPerms H).Nonempty) (hgap : gapB0 H (suppPerms H) ≤ B)
    {f : W → ℝ} (hf : f ≠ 0) (hN : ∀ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * f i)
    (hμ : 9 / 10 ≤ |μ|)
    (hM : 4 * (energyThreshold κ C B p₀ + (C : ℝ) + 5 * (κ : ℝ) * (C : ℝ))
      < (d : ℝ) * (1 - μ ^ 2)) :
    1 / (5184 * C₁ ^ 2) ≤ revealJ H (suppPerms H) p := by
  -- arithmetic on `d` and `p`
  have hd1 : 0 < d := by omega
  have hd4 : 4 * C ≤ d := by omega
  have hC2 : C ^ 2 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hpp₀
  have hp1' : p ≤ 1 := by linarith
  have hp₀d : 1 ≤ p₀ * (d : ℝ) := by
    have h1 : 1 / p₀ ≤ (⌈1 / p₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / p₀⌉₊ : ℝ) ≤ d := by exact_mod_cast (by omega : ⌈1 / p₀⌉₊ ≤ d)
    have h3 : 1 / p₀ ≤ (d : ℝ) := h1.trans h2
    rw [div_le_iff₀ hp₀] at h3
    linarith
  have hpd : 1 ≤ p * (d : ℝ) := hp₀d.trans (mul_le_mul_of_nonneg_right hpp₀ hd0.le)
  have hdegm : ∀ v, m₀ ≤ H.degree v := fun v => by
    have := (hdeg v).1
    omega
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hE0 := errConst_nonneg κ C hp₀
  have hK0 := varConst_nonneg κ hp₀
  have hT0 : 0 ≤ energyThreshold κ C B p₀ := by
    unfold energyThreshold
    positivity
  -- `|μ| ≤ 1`
  have hμsq : μ ^ 2 < 1 := by
    have h1 : 0 < (d : ℝ) * (1 - μ ^ 2) := lt_of_le_of_lt (by positivity) hM
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg hd0.le (sub_nonneg.2 hc)]
  have hμ1 : |μ| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact hμsq.le
  -- scaling of the eigenvector
  have hN2 : 0 < ∑ j, f j ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
      by_contra h
      exact hf (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun i _ => sq_nonneg (f i)) (Finset.mem_univ j))
  obtain ⟨g, hgN, hgnorm⟩ : ∃ g : W → ℝ,
      (∀ i, ∑ j ∈ H.neighborFinset i, g j = μ * (d : ℝ) * g i)
        ∧ ∑ j, g j ^ 2 = (d : ℝ) / 4 := by
    have ht2 : Real.sqrt ((d : ℝ) / 4 / ∑ j, f j ^ 2) ^ 2 = (d : ℝ) / 4 / ∑ j, f j ^ 2 :=
      Real.sq_sqrt (by positivity)
    refine ⟨fun j => Real.sqrt ((d : ℝ) / 4 / ∑ j, f j ^ 2) * f j, fun i => ?_, ?_⟩
    · rw [← Finset.mul_sum, hN i]
      ring
    · simp only [mul_pow]
      rw [← Finset.mul_sum, ht2]
      field_simp
  -- the labels
  have hg1 : ∀ j, |g j| ≤ 1 := abs_f_le_one H hd1 hdeg hgN hgnorm hμ
  have ha : ∀ i, |rowAvg H g i| ≤ 1 := abs_rowAvg_le H hg1
  have haf := degree_mul_rowAvg H hd1 hd4 hdeg g
  have hb1 : ∀ j, |μ ^ 2 * g j| ≤ 1 := by
    intro j
    rw [abs_mul, abs_of_nonneg (sq_nonneg μ)]
    calc μ ^ 2 * |g j| ≤ 1 * 1 := mul_le_mul hμsq.le (hg1 j) (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul _
  have hbβ : ∀ j, |∑ i ∈ H.neighborFinset j, rowAvg H g i - (d : ℝ) * (μ ^ 2 * g j)|
      ≤ 2 * (C : ℝ) := abs_sum_neighbor_rowAvg_sub_le H hd1 hd4 hdeg hgN hg1 hμ1
  have hsum := abs_sum_rowAvg_sub_le H hd1 hd4 hcard hdeg hgN hg1 hμ1
  have hX := energy_ge H hd1 hd4 hcard hdeg hgN hgnorm hg1 hμ1
  set X := energy H g (rowAvg H g) with hXdef
  have hXbig : energyThreshold κ C B p₀ < X := by
    have e : (1 - μ ^ 2) * ((d : ℝ) / 4) = (d : ℝ) * (1 - μ ^ 2) / 4 := by ring
    rw [e] at hX
    linarith
  have hX0 : 0 ≤ X := by linarith
  -- the four parts of the threshold
  have hparts : 1536 * (|B| + 1) ≤ X ∧ 32 / p₀ ≤ X ∧ 576 * errConst κ C p₀ ^ 2 / p₀ ≤ X
      ∧ varConst κ p₀ / p₀ ≤ X := by
    have h1 : 0 ≤ 1536 * (|B| + 1) := by positivity
    have h2 : 0 ≤ 32 / p₀ := by positivity
    have h3 : 0 ≤ 576 * errConst κ C p₀ ^ 2 / p₀ := by positivity
    have h4 : 0 ≤ varConst κ p₀ / p₀ := by positivity
    unfold energyThreshold at hXbig
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hparts
  have hp₀X : 32 ≤ p₀ * X := by
    rw [div_le_iff₀ hp₀] at hT2
    linarith
  have hpX : p₀ * X ≤ p * X := mul_le_mul_of_nonneg_right hpp₀ hX0
  -- most witnesses have a large slope
  have hT1' : 1536 * (|B| + 1) < X := by
    have h2 : 0 ≤ 32 / p₀ := by positivity
    have h3 : 0 ≤ 576 * errConst κ C p₀ ^ 2 / p₀ := by positivity
    have h4 : 0 ≤ varConst κ p₀ / p₀ := by positivity
    unfold energyThreshold at hXbig
    linarith
  have hslope := slope_ge H hd1 hd4 hdeg g μ
  rw [← hXdef] at hslope
  have hμ4 : 1 / 2 ≤ μ ^ 4 := by
    have h1 : (9 / 10 : ℝ) ^ 2 ≤ |μ| ^ 2 := pow_le_pow_left₀ (by norm_num) hμ 2
    rw [sq_abs] at h1
    have h2 : ((9 / 10 : ℝ) ^ 2) ^ 2 ≤ (μ ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    have e : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
    rw [e]
    refine le_trans ?_ h2
    norm_num
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hXy : X / 2 ≤ ∑ i, ((H.degree i : ℝ))⁻¹
      * ∑ j ∈ H.neighborFinset i, (rowAvg H g i - μ ^ 2 * g j) ^ 2 := by
    have h1 : 1 / 2 * X ≤ μ ^ 4 * X := mul_le_mul_of_nonneg_right hμ4 hX0
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ∑ i, ((H.degree i : ℝ))⁻¹
      * ∑ j ∈ H.neighborFinset i, (rowAvg H g i - μ ^ 2 * g j) ^ 2 := ⟨_, rfl⟩
  rw [← hy] at hXy
  have hsmall := two_mul_card_small_lt H hne (Finset.Subset.refl _) hgap
    (fun Ω' h1 h2 => hm Ω' h1 h2 hdegm) ha (b := fun j => μ ^ 2 * g j) hb1 hy (by
      have h2 := le_abs_self B
      linarith)
  have hhalf : (suppPerms H).card ≤ 2 * ((suppPerms H).filter fun σ =>
      X / 4 ≤ ∑ i, (rowAvg H g i - μ ^ 2 * g (σ i)) ^ 2).card := by
    have hcov : suppPerms H
        ⊆ ((suppPerms H).filter fun σ => ∑ i, (rowAvg H g i - μ ^ 2 * g (σ i)) ^ 2 < y / 2)
          ∪ ((suppPerms H).filter fun σ =>
              X / 4 ≤ ∑ i, (rowAvg H g i - μ ^ 2 * g (σ i)) ^ 2) := by
      intro σ hσ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : ∑ i, (rowAvg H g i - μ ^ 2 * g (σ i)) ^ 2 < y / 2
      · exact Or.inl ⟨hσ, h⟩
      · exact Or.inr ⟨hσ, by linarith [not_lt.1 h]⟩
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  -- the lower bound for `𝔼|D|`
  have hpX0 : 0 ≤ p * X := mul_nonneg hp0.le hX0
  have hhalfp : p * X * (1 / 2) ≤ p * X * (1 - p) :=
    mul_le_mul_of_nonneg_left (by linarith) hpX0
  have epx : p * (1 - p) * (X / 4) = p * X * (1 - p) / 4 := by ring
  have hs₀ : 4 ≤ p * (1 - p) * (X / 4) := by
    rw [epx]
    linarith
  have hLD := revealE_abs_labelD_ge H hne (Finset.Subset.refl _) hp0 hp1' hpd hd4 hC2 hcard hdeg
    hg1 ha hb1 haf (β₁ := 2 * (C : ℝ)) (β₂ := 3 * (κ : ℝ) * (C : ℝ)) (by positivity) hbβ hsum
    hs₀ hhalf
  have hdiv1 : 10 * (κ : ℝ) / p ≤ 10 * (κ : ℝ) / p₀ :=
    div_le_div_of_nonneg_left (by positivity) hp₀ hpp₀
  have hsq : p₀ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hp₀.le hpp₀ 2
  have hdiv2 : 2048 * (κ : ℝ) / p ^ 2 ≤ 2048 * (κ : ℝ) / p₀ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hdiv3 : 4096 * (κ : ℝ) / p ^ 2 ≤ 4096 * (κ : ℝ) / p₀ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hErr : 3 * (κ : ℝ) * (C : ℝ) + (κ : ℝ) * ((C : ℝ) + 2 * (C : ℝ)) + 10 * (κ : ℝ) / p
      + Real.sqrt (8 * (κ : ℝ)) + 2048 * (κ : ℝ) / p ^ 2 ≤ errConst κ C p₀ := by
    unfold errConst
    linarith
  -- the upper bound for `𝔼 V`
  have hEV : revealE (suppPerms H) p (fun σ R => labelV H σ R g)
      ≤ 2 * p * X + varConst κ p₀ := by
    refine (revealE_le_of_forall hne fun σ hσ =>
      bernE_labelV_le H hp0 hp1' hpd hd4 hcard hdeg hσ hg1 ha).trans ?_
    unfold varConst
    linarith
  -- conclusion
  have hpX1 : 1 ≤ p * X := by linarith
  have ht2 : Real.sqrt (p * X) ^ 2 = p * X := Real.sq_sqrt (by linarith)
  have ht0 : 0 ≤ Real.sqrt (p * X) := Real.sqrt_nonneg _
  have ht1 : 1 ≤ Real.sqrt (p * X) := by
    rw [Real.le_sqrt' one_pos]
    linarith
  have hEV4 : revealE (suppPerms H) p (fun σ R => labelV H σ R g)
      ≤ 4 * Real.sqrt (p * X) ^ 2 := by
    rw [ht2]
    have h1 : varConst κ p₀ ≤ p₀ * X := by
      rw [div_le_iff₀ hp₀] at hT4
      linarith
    linarith
  have hLD24 : Real.sqrt (p * X) / 24
      ≤ revealE (suppPerms H) p (fun σ R => |labelD H σ R g|) := by
    have h1 : Real.sqrt (p * X) / 3 ≤ Real.sqrt (p * (1 - p) * (X / 4)) := by
      rw [Real.le_sqrt' (by linarith)]
      have e : (Real.sqrt (p * X) / 3) ^ 2 = p * X / 9 := by
        rw [div_pow, ht2]
        norm_num
      rw [e, epx]
      linarith
    have h2 : errConst κ C p₀ ≤ Real.sqrt (p * X) / 24 := by
      have h3 : (24 * errConst κ C p₀) ^ 2 ≤ Real.sqrt (p * X) ^ 2 := by
        rw [ht2]
        have h4 : 576 * errConst κ C p₀ ^ 2 ≤ p₀ * X := by
          rw [div_le_iff₀ hp₀] at hT3
          linarith
        have e : (24 * errConst κ C p₀) ^ 2 = 576 * errConst κ C p₀ ^ 2 := by ring
        rw [e]
        linarith
      have h4 := abs_le_of_sq_le_sq h3 ht0
      have h5 := le_abs_self (24 * errConst κ C p₀)
      linarith
    linarith
  have hJ0 := Reveal.revealJ_nonneg H (Finset.Subset.refl (suppPerms H)) hp0.le hp1'
  exact final_numeric hJ0 hC₁1 ht1 hEV4 hLD24 (hC₁ g hg1 p hp0 (by linarith))

end Label

/-- **The probabilistic core of Lemma 6.4**, from the marginal bound (D.2) and the label cost
of Lemma 6.2. -/
theorem revealLabelBound_of (hmar : MarginalBound) (hlab : LabelCost) : RevealLabelBound := by
  obtain ⟨m₀, hm⟩ := hmar
  obtain ⟨C₁, hC₁⟩ := hlab
  intro C κ B
  have hC : 0 < max C₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (5184 * (max C₁ 1) ^ 2), by positivity, ?_⟩
  intro p₀ hp₀
  refine ⟨1 / 10, 4 * (Label.energyThreshold κ C B p₀ + (C : ℝ) + 5 * (κ : ℝ) * (C : ℝ)),
    4 * C + C ^ 2 + m₀ + ⌈1 / p₀⌉₊ + 1, by norm_num, ?_⟩
  intro W _ _ H _ d hd hcard hdeg hne hgap μ f hf hev hμ hM p hpp₀ hp1
  have hN : ∀ i, ∑ j ∈ H.neighborFinset i, f j = μ * (d : ℝ) * f i := by
    intro i
    have h := congrFun hev i
    rw [SimpleGraph.adjMatrix_mulVec_apply] at h
    simpa [Pi.smul_apply, smul_eq_mul] using h
  refine Label.revealJ_ge_of_mode H (fun Ω' h1 h2 h3 => hm W H Ω' h1 h2 h3)
    (le_max_right C₁ 1) ?_ hp₀ hpp₀ hp1 hd hcard hdeg hne hgap hf hN (by linarith) hM
  intro g hg q hq0 hq1
  have h := hC₁ W H (suppPerms H) hne (Finset.Subset.refl _) g hg q hq0 hq1
  refine h.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) ?_)
  exact add_nonneg (Real.sqrt_nonneg _)
    (Reveal.revealJ_nonneg H (Finset.Subset.refl _) hq0.le hq1.le)

end Fixed

end UpperMatching
