import UpperMatching.Fixed.Loss.Edits

/-!
# Lemma 6.7, part (c): the bound on `|W(z)|`

`proof.md`, lines 821–825.  With the weights `w_e(z) = ε_e z^{q(e)} / d` on the changed edges
of a paired cell structure in which every vertex has at least `d/(4r)` neighbours in its partner
class:

* `norm_add_le_exp` (the estimate of line 825): for `ρ ≤ α ≤ 1`, `0 ≤ a ≤ 1`, a complex number
  `Σ` with `|Σ| ≤ a` and `Re Σ ≤ (1 - ς) a`, one has
  `|α + Σ|² ≤ (α + a)² - 2 α ς a`, hence `|α + Σ| ≤ exp (α + a - 1 - (ρ ς / 4) a)`;
* `factor_bound`: the factor `1 + ∑_{e ∋ v} w_e` at a vertex `v`, for any subset of the changed
  edges, is `α + Σ` with `α = 1 - m_v ≥ 1/(8r)` (the partner degree) and `a = a_v ≤ 1`
  (regularity); so it is at most `exp (∑_{e ∋ v} g e)` with `g = -1/d` on missing edges and
  `g = (1 - ς/(32r))/d` on added edges, provided `Re z^q ≤ 1 - ς` for the charges of added
  edges (`ς = 0` on the whole torus, `ς = τ` on the box);
* `norm_W_le`: by `norm_mpoly_le_exp` and (D.12),
  `|W(z)| ≤ exp (r C²/d - ς η/(32 r)) + e^{2A} (4A/q + 4A² q/d)`, `A = 2C + r C²`, for every
  integer `q ≥ 1` (the degree threshold is `d / q`).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Loss

/-- The estimate of `proof.md` line 825 for one factor. -/
lemma norm_add_le_exp {α a ς ρ : ℝ} {z : ℂ} (hρ : 0 ≤ ρ) (hα : ρ ≤ α) (hα1 : α ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hς : 0 ≤ ς) (hn : ‖z‖ ≤ a) (hre : z.re ≤ (1 - ς) * a) :
    ‖(α : ℂ) + z‖ ≤ Real.exp (α + a - 1 - ρ * ς / 4 * a) := by
  have hα0 : 0 ≤ α := hρ.trans hα
  have h1 : ‖(α : ℂ) + z‖ ^ 2 = α ^ 2 + 2 * α * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    ring
  have h2 : ‖z‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have h3 : 2 * α * z.re ≤ 2 * α * ((1 - ς) * a) :=
    mul_le_mul_of_nonneg_left hre (by positivity)
  have hx : 0 ≤ α * ς * a := by positivity
  have hy0 : 0 ≤ α + a := by positivity
  have hy2 : α + a ≤ 2 := by linarith
  have h4 : ‖(α : ℂ) + z‖ ^ 2 ≤ (α + a) ^ 2 * (1 - α * ς * a / 2) := by
    have h5 : (α + a) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have h6 : α + a ≤ Real.exp (α + a - 1) := by
    have := Real.add_one_le_exp (α + a - 1)
    linarith
  have h7 : 1 - α * ς * a / 2 ≤ Real.exp (-(α * ς * a / 2)) := by
    have := Real.add_one_le_exp (-(α * ς * a / 2))
    linarith
  have h8 : ‖(α : ℂ) + z‖ ^ 2 ≤ Real.exp (α + a - 1 - ρ * ς / 4 * a) ^ 2 := by
    calc ‖(α : ℂ) + z‖ ^ 2 ≤ (α + a) ^ 2 * (1 - α * ς * a / 2) := h4
      _ ≤ (α + a) ^ 2 * Real.exp (-(α * ς * a / 2)) :=
          mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
      _ ≤ Real.exp (α + a - 1) ^ 2 * Real.exp (-(α * ς * a / 2)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 h6 2) (Real.exp_pos _).le
      _ = Real.exp (2 * (α + a - 1) - α * ς * a / 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
      _ ≤ Real.exp (2 * (α + a - 1 - ρ * ς / 4 * a)) := by
          refine Real.exp_le_exp.mpr ?_
          have : ρ * (ς * a) ≤ α * (ς * a) := mul_le_mul_of_nonneg_right hα (by positivity)
          nlinarith
      _ = Real.exp (α + a - 1 - ρ * ς / 4 * a) ^ 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp h8

section Bound

variable {V : Type} [Fintype V] {r : ℕ}

/-- The edge exponent: `-1/d` on the edges of the model (missing edges), `(1 - c)/d` on the
other (added) edges. -/
noncomputable def gfun (cls : V → Fin r × Bool) (d : ℕ) (c : ℝ) (e : Sym2 V) : ℝ :=
  if e ∈ (modelGraph cls partner).edgeSet then -((d : ℝ))⁻¹ else (1 - c) * ((d : ℝ))⁻¹

/-- **The factor at a vertex** (`proof.md` 821–825). -/
theorem factor_bound {G : SimpleGraph V} [DecidableRel G.Adj] {d C : ℕ} (hr : 0 < r)
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) {cls : V → Fin r × Bool}
    (hsz : CellSizes cls d C) (hpd : ∀ v, d ≤ 4 * r * partnerDeg G cls v)
    (hdC : 8 * r * C ≤ d) {θ : Fin r → ℝ} {ς : ℝ} (hς : 0 ≤ ς)
    (hre : ∀ x y : Fin r × Bool, y ≠ partner x → (chi θ (charge x + charge y)).re ≤ 1 - ς)
    (v : V) {E' : Finset (Sym2 V)} (hE' : E' ⊆ chg G cls) :
    ‖1 + ∑ e ∈ star E' v, wgt cls d θ e‖
      ≤ Real.exp (∑ e ∈ star E' v, gfun cls d (ς / (32 * r)) e) := by
  set N := (star E' v).filter (fun e => e ∈ (modelGraph cls partner).edgeSet) with hN
  set P := (star E' v).filter (fun e => ¬e ∈ (modelGraph cls partner).edgeSet) with hP
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  -- the two parts
  have hNsub : N ⊆ star (missingEdges G (modelGraph cls partner)) v := by
    intro e he
    rw [hN, Finset.mem_filter, mem_star] at he
    rw [mem_star]
    refine ⟨?_, he.1.2⟩
    rcases mem_chg.mp (hE' he.1.1) with h | h
    · exact absurd he.2 (mem_addedEdges.mp h).2
    · exact h
  have hPsub : P ⊆ star (addedEdges G (modelGraph cls partner)) v := by
    intro e he
    rw [hP, Finset.mem_filter, mem_star] at he
    rw [mem_star]
    refine ⟨?_, he.1.2⟩
    rcases mem_chg.mp (hE' he.1.1) with h | h
    · exact h
    · exact absurd (mem_missingEdges.mp h).1 he.2
  have hNcard : N.card + partnerDeg G cls v ≤ d + C := by
    have h1 := Finset.card_le_card hNsub
    have h2 := card_missing_at_add G cls v
    have h3 := (hsz (partner (cls v))).2
    omega
  have hPcard : P.card ≤ d := (Finset.card_le_card hPsub).trans (card_added_at_le hreg cls v)
  -- the sums of the weights
  have hsumN : ∑ e ∈ N, wgt cls d θ e = -((N.card : ℂ) * ((d : ℂ))⁻¹) := by
    have h1 : ∀ e ∈ N, wgt cls d θ e = -((d : ℂ))⁻¹ := by
      intro e he
      have he' := (Finset.mem_filter.mp he).2
      rw [wgt, ite_eq_left he', qe_model he', chi_zero]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsumP : ∑ e ∈ P, wgt cls d θ e
      = (((((d : ℝ))⁻¹ : ℝ)) : ℂ) * ∑ e ∈ P, chi θ (qe cls e) := by
    have h1 : ∀ e ∈ P, wgt cls d θ e = (((((d : ℝ))⁻¹ : ℝ)) : ℂ) * chi θ (qe cls e) := by
      intro e he
      have he' := (Finset.mem_filter.mp he).2
      rw [wgt, ite_eq_right he']
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, Finset.mul_sum]
  have hsplit : ∑ e ∈ star E' v, wgt cls d θ e
      = ∑ e ∈ N, wgt cls d θ e + ∑ e ∈ P, wgt cls d θ e :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hform : 1 + ∑ e ∈ star E' v, wgt cls d θ e
      = (((((d : ℝ) - N.card) / d : ℝ)) : ℂ)
        + (((((d : ℝ))⁻¹ : ℝ)) : ℂ) * ∑ e ∈ P, chi θ (qe cls e) := by
    rw [hsplit, hsumN, hsumP]
    push_cast
    field_simp
    ring
  -- the hypotheses of the estimate
  have hreP : ∀ e ∈ P, (chi θ (qe cls e)).re ≤ 1 - ς := by
    intro e he
    obtain ⟨x, y, hxy, hq⟩ := qe_added (mem_star.mp (hPsub he)).1
    rw [hq]
    exact hre x y hxy
  have hzre : ((((((d : ℝ))⁻¹ : ℝ)) : ℂ) * ∑ e ∈ P, chi θ (qe cls e)).re
      ≤ (1 - ς) * ((P.card : ℝ) / d) := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    calc ((d : ℝ))⁻¹ * ∑ e ∈ P, (chi θ (qe cls e)).re
        ≤ ((d : ℝ))⁻¹ * ∑ _e ∈ P, (1 - ς) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hreP) (by positivity)
      _ = (1 - ς) * ((P.card : ℝ) / d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
  have hznorm : ‖(((((d : ℝ))⁻¹ : ℝ)) : ℂ) * ∑ e ∈ P, chi θ (qe cls e)‖
      ≤ (P.card : ℝ) / d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ))⁻¹)]
    calc ((d : ℝ))⁻¹ * ‖∑ e ∈ P, chi θ (qe cls e)‖
        ≤ ((d : ℝ))⁻¹ * ∑ e ∈ P, ‖chi θ (qe cls e)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (P.card : ℝ) / d := by
          rw [Finset.sum_congr rfl fun e _ => norm_chi θ (qe cls e), Finset.sum_const,
            nsmul_eq_mul]
          field_simp
  have hα : 1 / (8 * (r : ℝ)) ≤ ((d : ℝ) - N.card) / d := by
    rw [div_le_div_iff₀ (by positivity) hd']
    have h1 : (N.card : ℝ) + partnerDeg G cls v ≤ d + C := by exact_mod_cast hNcard
    have h2 : (d : ℝ) ≤ 4 * r * partnerDeg G cls v := by exact_mod_cast hpd v
    have h3 : 8 * (r : ℝ) * C ≤ d := by exact_mod_cast hdC
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * r)
    nlinarith
  have hα1 : ((d : ℝ) - N.card) / d ≤ 1 := by
    rw [div_le_one hd']
    have : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
    linarith
  have ha0 : (0 : ℝ) ≤ (P.card : ℝ) / d := by positivity
  have ha1 : (P.card : ℝ) / d ≤ 1 := by
    rw [div_le_one hd']
    exact_mod_cast hPcard
  have key := norm_add_le_exp (ρ := 1 / (8 * (r : ℝ))) (by positivity) hα hα1 ha0 ha1 hς
    hznorm hzre
  rw [hform]
  refine key.trans (le_of_eq ?_)
  congr 1
  -- the exponent
  have hgN : ∑ e ∈ N, gfun cls d (ς / (32 * r)) e = -((N.card : ℝ) * ((d : ℝ))⁻¹) := by
    have h1 : ∀ e ∈ N, gfun cls d (ς / (32 * r)) e = -((d : ℝ))⁻¹ := by
      intro e he
      rw [gfun, ite_eq_left (Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  have hgP : ∑ e ∈ P, gfun cls d (ς / (32 * r)) e
      = (P.card : ℝ) * ((1 - ς / (32 * r)) * ((d : ℝ))⁻¹) := by
    have h1 : ∀ e ∈ P, gfun cls d (ς / (32 * r)) e = (1 - ς / (32 * r)) * ((d : ℝ))⁻¹ := by
      intro e he
      rw [gfun, ite_eq_right (Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hgsplit : ∑ e ∈ star E' v, gfun cls d (ς / (32 * r)) e
      = ∑ e ∈ N, gfun cls d (ς / (32 * r)) e + ∑ e ∈ P, gfun cls d (ς / (32 * r)) e :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hgsplit, hgN, hgP]
  field_simp
  ring

/-- **The bound on `|W(z)|`** (`proof.md` 814–825): uniform when `ς = 0`, improved by the
factor `exp (-ς η / (32 r))` when `Re z^q ≤ 1 - ς` for the charges of the added edges. -/
theorem norm_W_le {G : SimpleGraph V} [DecidableRel G.Adj] {d C : ℕ} (hr : 0 < r)
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r)
    {cls : V → Fin r × Bool} (hstr : IsCellStructure G d C cls partner)
    (hpd : ∀ v, d ≤ 4 * r * partnerDeg G cls v) (hdC : 8 * r * C ≤ d) {η : ℝ}
    (hadd : η * (d : ℝ) ≤ ((addedEdges G (modelGraph cls partner)).card : ℝ))
    {θ : Fin r → ℝ} {ς : ℝ} (hς : 0 ≤ ς)
    (hre : ∀ x y : Fin r × Bool, y ≠ partner x → (chi θ (charge x + charge y)).re ≤ 1 - ς)
    {q : ℕ} (hq : 0 < q) :
    ‖mpoly (wgt cls d θ) (chg G cls)‖
      ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - ς / (32 * r) * η)
        + Real.exp (2 * (2 * (C : ℝ) + r * (C : ℝ) ^ 2))
          * (4 * (2 * (C : ℝ) + r * (C : ℝ) ^ 2) / q
            + 4 * (2 * (C : ℝ) + r * (C : ℝ) ^ 2) ^ 2 * q / d) := by
  set A : ℝ := 2 * (C : ℝ) + r * (C : ℝ) ^ 2 with hA
  set c : ℝ := ς / (32 * r) with hc
  set t : ℝ := ((d : ℝ))⁻¹ with ht
  set n : ℕ := (chg G cls).card with hn
  set D : ℕ := d / q with hD
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht0 : 0 < t := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨hsz, hEadd⟩ := hstr
  obtain ⟨hbal1, hbal2⟩ := edge_balance hreg hV cls hsz
  -- the main inequality
  have main := norm_mpoly_le_exp (w := wgt cls d θ) (g := gfun cls d c) ht0.le (chg G cls)
    (fun e _ => (norm_wgt cls d θ e).le)
    (fun e _ => by
      unfold gfun
      split_ifs
      · linarith
      · have : c * t ≥ 0 := by positivity
        linarith)
    (fun v E' hE' => factor_bound hr hd hreg hsz hpd hdC hς hre v hE') D
  -- the exponent
  have hsum : ∑ e ∈ chg G cls, gfun cls d c e
      = -(((missingEdges G (modelGraph cls partner)).card : ℝ) * t)
        + ((addedEdges G (modelGraph cls partner)).card : ℝ) * ((1 - c) * t) := by
    rw [← Finset.sum_filter_add_sum_filter_not (chg G cls)
      (fun e => e ∈ (modelGraph cls partner).edgeSet), chg_filter_model, chg_filter_not_model]
    have h1 : ∀ e ∈ missingEdges G (modelGraph cls partner), gfun cls d c e = -t := by
      intro e he
      rw [gfun, ite_eq_left (mem_missingEdges.mp he).1]
    have h2 : ∀ e ∈ addedEdges G (modelGraph cls partner), gfun cls d c e = (1 - c) * t := by
      intro e he
      rw [gfun, ite_eq_right (mem_addedEdges.mp he).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hexp : ∑ e ∈ chg G cls, gfun cls d c e ≤ (r : ℝ) * (C : ℝ) ^ 2 / d - c * η := by
    rw [hsum]
    have h1 : ((addedEdges G (modelGraph cls partner)).card : ℝ)
        ≤ (missingEdges G (modelGraph cls partner)).card + r * (C : ℝ) ^ 2 := by
      exact_mod_cast hbal2
    have h2 : η ≤ ((addedEdges G (modelGraph cls partner)).card : ℝ) * t := by
      rw [ht, ← div_eq_mul_inv, le_div_iff₀ hd']
      exact hadd
    have h3 : (r : ℝ) * (C : ℝ) ^ 2 / d = (r : ℝ) * (C : ℝ) ^ 2 * t := by
      rw [ht, div_eq_mul_inv]
    have h4 := mul_le_mul_of_nonneg_right h1 ht0.le
    have h5 := mul_le_mul_of_nonneg_left h2 hc0
    rw [h3]
    nlinarith
  -- the size of the set of changed edges
  have hnA : (n : ℝ) ≤ A * d := by
    have h1 : (n : ℝ) = ((addedEdges G (modelGraph cls partner)).card : ℝ)
        + (missingEdges G (modelGraph cls partner)).card := by
      rw [hn, card_chg]
      push_cast
      ring
    have h2 : ((missingEdges G (modelGraph cls partner)).card : ℝ)
        ≤ (addedEdges G (modelGraph cls partner)).card + r * (C : ℝ) ^ 2 := by
      exact_mod_cast hbal1
    have h3 : ((addedEdges G (modelGraph cls partner)).card : ℝ) ≤ C * d := by
      exact_mod_cast hEadd
    have h4 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h5 : (r : ℝ) * (C : ℝ) ^ 2 ≤ r * (C : ℝ) ^ 2 * d :=
      le_mul_of_one_le_right (by positivity) h4
    rw [h1, hA]
    nlinarith
  have htn : t * n ≤ A := by
    rw [ht, inv_mul_le_iff₀ hd']
    linarith
  -- the error term
  have hB : ((1 + t) * Real.exp t) ^ n ≤ Real.exp (2 * A) := by
    have h1 : 1 + t ≤ Real.exp t := by
      have := Real.add_one_le_exp t
      linarith
    calc ((1 + t) * Real.exp t) ^ n ≤ (Real.exp t * Real.exp t) ^ n :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le) n
      _ = Real.exp (2 * (t * n)) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (2 * A) := Real.exp_le_exp.mpr (by linarith)
  have hDq : (D : ℝ) * q ≤ d := by
    exact_mod_cast Nat.div_mul_le_self d q
  have hDq' : (d : ℝ) < ((D : ℝ) + 1) * q := by
    have h1 : d < (D + 1) * q := by
      have h2 := Nat.div_add_mod d q
      have h3 := Nat.mod_lt d hq
      calc d = q * (d / q) + d % q := h2.symm
        _ < q * (d / q) + q := by omega
        _ = (D + 1) * q := by rw [hD]; ring
    exact_mod_cast h1
  have herr : t ^ 2 * (4 * (D : ℝ) * n + 4 * (n : ℝ) ^ 2 / ((D : ℝ) + 1))
      ≤ 4 * A / q + 4 * A ^ 2 * q / d := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have e1 : t ^ 2 * (4 * (D : ℝ) * n) ≤ 4 * A / q := by
      have h1 : t * D ≤ 1 / q := by
        rw [ht, inv_mul_eq_div, div_le_div_iff₀ hd' hq']
        linarith
      have h1' : t * D ≤ 1 / q := h1
      calc t ^ 2 * (4 * (D : ℝ) * n) = 4 * (t * D) * (t * n) := by ring
        _ ≤ 4 * (1 / q) * A := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1' (by norm_num)) htn
              (by positivity) (by positivity)
        _ = 4 * A / q := by ring
    have e2 : t ^ 2 * (4 * (n : ℝ) ^ 2 / ((D : ℝ) + 1)) ≤ 4 * A ^ 2 * q / d := by
      have h1 : 1 / ((D : ℝ) + 1) ≤ q / d := by
        rw [div_le_div_iff₀ (by positivity) hd']
        linarith
      have h2 : (t * n) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) htn 2
      calc t ^ 2 * (4 * (n : ℝ) ^ 2 / ((D : ℝ) + 1))
          = 4 * (t * n) ^ 2 * (1 / ((D : ℝ) + 1)) := by ring
        _ ≤ 4 * A ^ 2 * (q / d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 (by positivity)
              (by positivity)
        _ = 4 * A ^ 2 * q / d := by ring
    rw [mul_add]
    exact add_le_add e1 e2
  have herr0 : 0 ≤ t ^ 2 * (4 * (D : ℝ) * n + 4 * (n : ℝ) ^ 2 / ((D : ℝ) + 1)) := by positivity
  calc ‖mpoly (wgt cls d θ) (chg G cls)‖
      ≤ Real.exp (∑ e ∈ chg G cls, gfun cls d c e)
        + t ^ 2 * ((1 + t) * Real.exp t) ^ n
          * (4 * (D : ℝ) * n + 4 * (n : ℝ) ^ 2 / ((D : ℝ) + 1)) := main
    _ = Real.exp (∑ e ∈ chg G cls, gfun cls d c e)
        + ((1 + t) * Real.exp t) ^ n
          * (t ^ 2 * (4 * (D : ℝ) * n + 4 * (n : ℝ) ^ 2 / ((D : ℝ) + 1))) := by ring
    _ ≤ Real.exp ((r : ℝ) * (C : ℝ) ^ 2 / d - c * η)
        + Real.exp (2 * A) * (4 * A / q + 4 * A ^ 2 * q / d) :=
        add_le_add (Real.exp_le_exp.mpr hexp)
          (mul_le_mul hB herr herr0 (Real.exp_pos _).le)

end Bound

end Loss

end Fixed

end UpperMatching
