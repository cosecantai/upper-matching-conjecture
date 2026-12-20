import UpperMatching.Fixed.Residual.Clique

/-!
# Lemma 6.6, the clique case

`cliqueLoss : CliqueLoss` (`proof.md` 769, proof 781–783): if the pairing involution `τ` of a
cell structure has a fixed point (a clique cell), then `m_{dr-L}(G) ≤ ε (d!)^r d^L` for
`d ≥ d₀(r, L, C, ε)`.

## Proof

* By the signed expansion (D.9) (`editExpansion`), `m_k(G) ≤ ∑_S m_{k-|S|}(K₀ - V(S))`, the sum
  over the matchings `S` of changed edges with `|S| ≤ k`.
* `Residual.count_le_of_theta`: `m_{k-h}(K₀ - T) ≤ A (e/d)^h Z` for `|T| = 2h`, with
  `A = K^{2r}`; and `m_{k-h}(K₀ - T) ≤ (A/M) (e/d)^h Z` as soon as the clique cell keeps at least
  `M^4` vertices, because a clique on `w` vertices has `(w-1)!! ≤ √(w!) (w+1)^{-1/4}` perfect
  matchings (`Residual.df_pow_four_le`, `Residual.clique_bound`).  The second bound applies to
  `|S| ≤ H` when `d ≥ C + 2H + M^4`.
* The changed edges number at most `C₃ d`, `C₃ = 2C + Cr` (`Residual.card_edits_le`), so there
  are at most `(C₃ d)^h / h!` sets `S` with `h` edges, and
  `m_k(G)/Z ≤ ∑_h [h ≤ H ? A/M : A] x^h/h!`, `x = e C₃`.
* `Residual.weighted_exp_sum_le`: this is at most `(A/M) e^x + (A/2^H) e^{2x}`; choose `H`, then
  `M`, so that both terms are at most `ε/2`.

The source's argument is the same (truncate the series, a uniform factor `o(1)` at each fixed
order); here the factor is explicit, `1/M` with `M^4 ≤ d - C - 2H`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

open Residual in
/-- **Lemma 6.6, clique cells**. -/
theorem cliqueLoss : CliqueLoss := by
  intro r L hr hL C ε hε
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = KK C ^ (2 * r) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ one_le_pow₀ (one_le_KK C)
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℕ, C₃ = 2 * C + C * r := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp 1 * (C₃ : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈2 * A * Real.exp x / ε⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = ⌈2 * A * Real.exp (2 * x) / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M4 : ℕ, M4 = M ^ 4 := ⟨_, rfl⟩
  refine ⟨C + 1 + L + 2 * H + M4, ?_⟩
  intro V _ G _ d hd hreg hV τ cls hτ hcs hfixex
  obtain ⟨X₀, hfix⟩ := hfixex
  have hCd : C ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hLd : L ≤ d * r := by
    have := Nat.le_mul_of_pos_right d hr
    omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hM1 : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hZ := normZ_pos (d := d) hd1 r L
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph V, K = modelGraph cls τ := ⟨_, rfl⟩
  -- the bound for one term
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun h =>
      (if h ≤ H then A / M else A) * (Real.exp 1 / (d : ℝ)) ^ h * normZ d r L := ⟨_, rfl⟩
  have hq0 : ∀ h : ℕ, 0 ≤ (if h ≤ H then A / (M : ℝ) else A) := by
    intro h
    split_ifs <;> positivity
  have hg0 : ∀ h, 0 ≤ g h := by
    intro h
    rw [hg]
    have := hq0 h
    positivity
  have hterm : ∀ S ∈ (editFam G K).filter (fun S => S.card ≤ d * r - L),
      (matchCountIn K (Finset.univ \ cover S) (d * r - L - S.card) : ℝ) ≤ g S.card := by
    intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨hSm, hSk⟩ := hS
    have hcov : (cover S).card = 2 * S.card :=
      card_cover (G := symmDiff G K) (S := Finset.univ) hSm
    rw [hK]
    by_cases hh : S.card ≤ H
    · have hθ : (M : ℝ) ^ 4 ≤ ∏ X, theta cls τ (cover S) X := by
        refine le_trans ?_ (theta_le_prod cls τ (cover S) X₀)
        rw [theta_fixed hfix]
        have h1 := (hcs.1 X₀).1
        have h2 : (classOf cls X₀).card - (cover S).card ≤ (cell cls (cover S) X₀).card :=
          Finset.le_card_sdiff _ _
        have h3 : M4 ≤ (cell cls (cover S) X₀).card + 1 := by omega
        rw [hM4] at h3
        exact_mod_cast h3
      have h := count_le_of_theta C d r L S.card hCd hd1 hV (Fintype.card_fin _) hτ hcs.1
        (cover S) hcov hLd hSk (M : ℝ) hM0.le hθ
      rw [hg]
      simp only [hh, ↓reduceIte]
      rw [← hA] at h
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hM0]
      exact h
    · have hθ : (1 : ℝ) ^ 4 ≤ ∏ X, theta cls τ (cover S) X := by
        rw [one_pow]
        exact Finset.one_le_prod₀ fun X _ => one_le_theta cls τ (cover S) X
      have h := count_le_of_theta C d r L S.card hCd hd1 hV (Fintype.card_fin _) hτ hcs.1
        (cover S) hcov hLd hSk (1 : ℝ) zero_le_one hθ
      rw [hg]
      simp only [hh, ↓reduceIte]
      rw [mul_one, ← hA] at h
      exact h
  -- the signed expansion
  have hexp := editExpansion V G K (d * r - L)
  have hle : (matchCount G (d * r - L) : ℝ)
      ≤ ∑ S ∈ (editFam G K).filter (fun S => S.card ≤ d * r - L), g S.card := by
    have h1 : (matchCount G (d * r - L) : ℝ)
        = ∑ S ∈ (editFam G K).filter (fun S => S.card ≤ d * r - L),
            (editSign K S : ℝ)
              * (matchCountIn K (Finset.univ \ cover S) (d * r - L - S.card) : ℝ) := by
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) hexp
      simpa using h2
    rw [h1]
    refine Finset.sum_le_sum fun S hS => ?_
    refine le_trans ?_ (hterm S hS)
    have hsign : (editSign K S : ℝ) ≤ 1 := by
      unfold editSign
      push_cast
      rcases neg_one_pow_eq_or ℝ (S.filter fun e => e ∈ K.edgeSet).card with h | h
      · rw [h]
      · rw [h]
        norm_num
    have hc : (0 : ℝ) ≤ (matchCountIn K (Finset.univ \ cover S) (d * r - L - S.card) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith
  -- all sets of changed edges
  obtain ⟨Ed, hEd⟩ : ∃ Ed : Finset (Sym2 V), Ed = edgesIn (symmDiff G K) Finset.univ := ⟨_, rfl⟩
  have hdeg : ∀ v : V, (Finset.univ.filter fun u => G.Adj v u).card = d := by
    intro v
    rw [← hreg.degree_eq v, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp
  have hE : Ed.card ≤ C₃ * d := by
    rw [hEd, hK, hC₃]
    exact card_edits_le (fun v => by convert hdeg v) hV hτ hcs
  have hsub : (editFam G K).filter (fun S => S.card ≤ d * r - L) ⊆ Ed.powerset := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have h1 := hS.1
    unfold editFam matchFam at h1
    rw [hEd]
    exact (Finset.mem_filter.mp h1).1
  have hle2 : ∑ S ∈ (editFam G K).filter (fun S => S.card ≤ d * r - L), g S.card
      ≤ ∑ S ∈ Ed.powerset, g S.card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => hg0 _)
  rw [Finset.sum_powerset_apply_card] at hle2
  have hterm2 : ∀ h ∈ Finset.range (Ed.card + 1),
      (Ed.card.choose h) • g h
        ≤ ((if h ≤ H then A / (M : ℝ) else A) * (x ^ h / (h.factorial : ℝ))) * normZ d r L := by
    intro h _
    rw [nsmul_eq_mul]
    have h1 : (Ed.card.choose h : ℝ) ≤ (Ed.card : ℝ) ^ h / (h.factorial : ℝ) :=
      Nat.choose_le_pow_div h _
    have h2 : (Ed.card : ℝ) ≤ (C₃ : ℝ) * (d : ℝ) := by exact_mod_cast hE
    have h3 : (Ed.card : ℝ) ^ h * (Real.exp 1 / (d : ℝ)) ^ h ≤ x ^ h := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ h
      rw [hx]
      calc (Ed.card : ℝ) * (Real.exp 1 / (d : ℝ))
          ≤ ((C₃ : ℝ) * (d : ℝ)) * (Real.exp 1 / (d : ℝ)) := by gcongr
        _ = Real.exp 1 * (C₃ : ℝ) := by field_simp
    have hq := hq0 h
    calc (Ed.card.choose h : ℝ) * g h
        ≤ ((Ed.card : ℝ) ^ h / (h.factorial : ℝ)) * g h :=
          mul_le_mul_of_nonneg_right h1 (hg0 h)
      _ = (if h ≤ H then A / (M : ℝ) else A)
            * (((Ed.card : ℝ) ^ h * (Real.exp 1 / (d : ℝ)) ^ h) / (h.factorial : ℝ))
            * normZ d r L := by
          rw [hg]
          ring
      _ ≤ (if h ≤ H then A / (M : ℝ) else A) * (x ^ h / (h.factorial : ℝ)) * normZ d r L := by
          gcongr
  have hsum := weighted_exp_sum_le hA0 hx0 hM0 H (Ed.card + 1)
  have hfin : A / (M : ℝ) * Real.exp x + A / 2 ^ H * Real.exp (2 * x) ≤ ε := by
    have h1 : A / (M : ℝ) * Real.exp x ≤ ε / 2 := by
      have h3 : 2 * A * Real.exp x / ε ≤ (M : ℝ) := by
        have h4 := Nat.le_ceil (2 * A * Real.exp x / ε)
        rw [hM]
        push_cast
        linarith
      rw [div_le_iff₀ hε] at h3
      rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
      linarith
    have h2 : A / 2 ^ H * Real.exp (2 * x) ≤ ε / 2 := by
      have h3 : 2 * A * Real.exp (2 * x) / ε ≤ (2 : ℝ) ^ H := by
        have h4 := Nat.le_ceil (2 * A * Real.exp (2 * x) / ε)
        rw [← hH] at h4
        have h5 : (H : ℝ) ≤ 2 ^ H := by exact_mod_cast (Nat.lt_two_pow_self (n := H)).le
        linarith
      rw [div_le_iff₀ hε] at h3
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  calc (matchCount G (d * r - L) : ℝ)
      ≤ ∑ h ∈ Finset.range (Ed.card + 1), Ed.card.choose h • g h := hle.trans hle2
    _ ≤ ∑ h ∈ Finset.range (Ed.card + 1),
          ((if h ≤ H then A / (M : ℝ) else A) * (x ^ h / (h.factorial : ℝ))) * normZ d r L :=
        Finset.sum_le_sum hterm2
    _ = (∑ h ∈ Finset.range (Ed.card + 1),
          (if h ≤ H then A / (M : ℝ) else A) * (x ^ h / (h.factorial : ℝ))) * normZ d r L :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (A / (M : ℝ) * Real.exp x + A / 2 ^ H * Real.exp (2 * x)) * normZ d r L := by gcongr
    _ ≤ ε * normZ d r L := by gcongr

end Fixed

end UpperMatching
