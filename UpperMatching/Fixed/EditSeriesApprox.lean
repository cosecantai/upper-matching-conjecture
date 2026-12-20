import UpperMatching.Fixed.EditExpansion
import UpperMatching.Fixed.EditBalance

/-!
# (D.13): the edit series approximates `m_k(G) / Z`

`proof.md`, lines 804–812 (article (30)), resting on (D.9)–(D.12).  For a `d`-regular graph `G`
on `2 d r` vertices with a paired cell structure (class sizes `d ± C`, at most `C d` added
edges), `k = d r - L`, `Z = (d!)^r d^L` and `d ≥ d₀(r, L, C, ε)`:

`|m_k(G) / Z - ∑_S (∏_{e ∈ S} ε_e) d^{-|S|} ⟨T z^{q(S) - b}⟩| ≤ ε`,

the sum over all matchings `S` in the set `ℰ = E(G) Δ E(K_0)` of changed edges.

Proof (the one of the source, with the constants made explicit).

* `|ℰ| ≤ c₃ d` with `c₃ = 2C + 2rC + rC²`: there are at most `C d` added edges, and by the
  second identity of `EditBalance` the missing edges are at most
  `C d + r (d + C)² - r d²` (`Approx.card_changed_le`).
* By `EditExpansion`, `m_k(G) / Z - editSeries` is the sum over the matchings `S` in `ℰ` of
  `± ([|S| ≤ k] m_{k-|S|}(K_0 - V(S)) / Z - d^{-|S|} ⟨T z^{q(S)-b}⟩)`.
* The term of a matching with `h` edges is at most `d^{-h} (B + c_T) B^h` in absolute value by
  `ResidualBound` (`B = max(|C₂|, 1)`, `c_T = (2r)^{2L} / (2L)!` a bound for the coefficients of
  `T`), and at most `d^{-h} C'_h / d` by `ResidualAsymptotic`.
* There are at most `binom(|ℰ|, h) ≤ (c₃ d)^h / h!` matchings with `h` edges in `ℰ`
  (`Approx.sum_apply_card_le`, `Approx.choose_mul_inv_pow_le`), so the terms of order `h` add up
  to at most `(B + c_T) (c₃ B)^h / h!`, or `c₃^h / h! · C'_h / d`.
* The series `∑_h (c₃ B)^h / h!` converges: choose a finite set `s` of orders outside which its
  sums are below `ε / (2 (B + c_T))`; use the first bound for `h ∉ s` and the second for `h ∈ s`,
  and take `d` so large that the finitely many errors `C'_h / d`, `h ∈ s`, add up to at most
  `ε / 2` (and that `h ≤ k` for all `h ∈ s`).

Main result: `editSeriesApprox_of : ResidualBound → ResidualAsymptotic → EditSeriesApprox`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Approx

/-- A sum of a nonnegative function of the cardinality over a family of subsets of `E` is at
most the sum over all subsets of `E`, grouped by cardinality. -/
lemma sum_apply_card_le {α : Type*} (F : Finset (Finset α)) (E : Finset α)
    (hF : ∀ S ∈ F, S ⊆ E) (β : ℕ → ℝ) (hβ : ∀ h, 0 ≤ β h) :
    ∑ S ∈ F, β S.card ≤ ∑ h ∈ Finset.range (E.card + 1), (E.card.choose h : ℝ) * β h := by
  have h1 : F ⊆ E.powerset := fun S hS => Finset.mem_powerset.mpr (hF S hS)
  calc ∑ S ∈ F, β S.card ≤ ∑ S ∈ E.powerset, β S.card :=
        Finset.sum_le_sum_of_subset_of_nonneg h1 (fun S _ _ => hβ _)
    _ = ∑ h ∈ Finset.range (E.card + 1), (E.card.choose h : ℝ) * β h := by
        rw [Finset.sum_powerset_apply_card]
        simp [nsmul_eq_mul]

/-- `binom(n, h) d^{-h} ≤ c^h / h!` when `n ≤ c d`. -/
lemma choose_mul_inv_pow_le {n d : ℕ} (hd : 0 < d) {c : ℝ} (hn : (n : ℝ) ≤ c * d) (h : ℕ) :
    (n.choose h : ℝ) * ((d : ℝ)⁻¹) ^ h ≤ c ^ h / (h.factorial : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc (n.choose h : ℝ) * ((d : ℝ)⁻¹) ^ h
      ≤ ((n : ℝ) ^ h / (h.factorial : ℝ)) * ((d : ℝ)⁻¹) ^ h :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div h n) (by positivity)
    _ ≤ ((c * d) ^ h / (h.factorial : ℝ)) * ((d : ℝ)⁻¹) ^ h := by gcongr
    _ = c ^ h / (h.factorial : ℝ) := by
        rw [mul_pow, inv_pow]
        field_simp

/-- The sum over the orders `h ≤ n`, with the weight `a` on the orders in `s` and `g h` on the
others. -/
lemma weighted_sum_le {n d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) (hn : (n : ℝ) ≤ c * d)
    (s : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) (g : ℕ → ℝ) (hg : ∀ h, 0 ≤ g h) :
    ∑ h ∈ Finset.range (n + 1),
        (n.choose h : ℝ) * (((d : ℝ)⁻¹) ^ h * (if h ∈ s then a else g h))
      ≤ a * ∑ h ∈ s, c ^ h / (h.factorial : ℝ)
        + ∑ h ∈ Finset.range (n + 1) \ s, c ^ h / (h.factorial : ℝ) * g h := by
  have h1 : ∀ h ∈ Finset.range (n + 1),
      (n.choose h : ℝ) * (((d : ℝ)⁻¹) ^ h * (if h ∈ s then a else g h))
        ≤ c ^ h / (h.factorial : ℝ) * (if h ∈ s then a else g h) := by
    intro h _
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (choose_mul_inv_pow_le hd hn h) ?_
    split_ifs
    · exact ha
    · exact hg h
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_inter_add_sum_sdiff (Finset.range (n + 1)) s]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [Finset.mul_sum]
    calc ∑ h ∈ Finset.range (n + 1) ∩ s,
          c ^ h / (h.factorial : ℝ) * (if h ∈ s then a else g h)
        = ∑ h ∈ Finset.range (n + 1) ∩ s, a * (c ^ h / (h.factorial : ℝ)) :=
          Finset.sum_congr rfl fun h hh => by
            rw [ite_eq_left (Finset.mem_inter.mp hh).2, mul_comm]
      _ ≤ ∑ h ∈ s, a * (c ^ h / (h.factorial : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun h _ _ => by positivity)
  · exact Finset.sum_congr rfl fun h hh => by rw [ite_eq_right (Finset.mem_sdiff.mp hh).2]

/-- The coefficients of `T` are bounded: `⟨T z^{-w}⟩ ≤ (2r)^{2L} / (2L)!`. -/
lemma tcoef_le (r L : ℕ) (w : Fin r → ℤ) :
    tcoef r L w
      ≤ (Fintype.card (Fin (2 * L) → Fin r × Bool) : ℝ) / ((2 * L).factorial : ℝ) := by
  unfold tcoef
  gcongr
  exact_mod_cast Finset.card_le_univ _

/-- The number of changed edges is `O(d)`: at most `C d` added edges and, by (D.12), at most
`C d + 2 r C d + r C²` missing edges. -/
lemma card_changed_le {r : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d C : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r)
    (cls : V → Fin r × Bool) (hstr : IsCellStructure G d C cls partner) :
    (edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card
      ≤ (2 * C + 2 * r * C + r * C ^ 2) * d := by
  have hsub : edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ
      ⊆ addedEdges G (modelGraph cls partner) ∪ missingEdges G (modelGraph cls partner) := by
    intro e he
    rw [mem_edgesIn, Edit.mem_edgeSet_symmDiff] at he
    rw [Finset.mem_union, mem_addedEdges, mem_missingEdges]
    tauto
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := (editBalance r V G d hreg hV cls).2
  have h3 : ∑ j : Fin r, (classOf cls (j, true)).card * (classOf cls (j, false)).card
      ≤ r * ((d + C) * (d + C)) := by
    calc ∑ j : Fin r, (classOf cls (j, true)).card * (classOf cls (j, false)).card
        ≤ ∑ _j : Fin r, (d + C) * (d + C) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hstr.1 _).2 (hstr.1 _).2
      _ = r * ((d + C) * (d + C)) := by simp
  have h4 := hstr.2
  have h5 : r * C ^ 2 ≤ r * C ^ 2 * d := Nat.le_mul_of_pos_right _ hd
  nlinarith

end Approx

open Approx in
/-- **(D.13)** from the residual bound (D.10) and the residual asymptotics (D.11). -/
theorem editSeriesApprox_of (hres : ResidualBound) (hasym : ResidualAsymptotic) :
    EditSeriesApprox := by
  intro r L hr hL C ε hε
  obtain ⟨C₂, d1, hRB⟩ := hres r L hr hL C
  choose C' dA hRA using fun h => hasym r L hr hL C h
  set B : ℝ := max |C₂| 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hC₂B : |C₂| ≤ B := le_max_left _ _
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  set cT : ℝ :=
    (Fintype.card (Fin (2 * L) → Fin r × Bool) : ℝ) / ((2 * L).factorial : ℝ) with hcT
  have hcT0 : 0 ≤ cT := by positivity
  set c₃ : ℕ := 2 * C + 2 * r * C + r * C ^ 2 with hc₃
  have hsum : Summable fun h : ℕ => ((c₃ : ℝ) * B) ^ h / (h.factorial : ℝ) :=
    Real.summable_pow_div_factorial _
  have hε' : 0 < ε / (2 * (B + cT)) := by positivity
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsum _ hε'
  set A : ℝ := ∑ h ∈ s, |C' h| with hA
  set A₂ : ℝ := ∑ h ∈ s, (c₃ : ℝ) ^ h / (h.factorial : ℝ) with hA₂
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA₂0 : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨max (max d1 (s.sup dA)) (max (L + s.sup id + 1) (Nat.ceil (2 * (A * A₂) / ε))), ?_⟩
  intro V _ G _ d hd hreg hV cls hstr
  simp only [max_le_iff] at hd
  obtain ⟨⟨hd1, hdA⟩, hdL, hdε⟩ := hd
  have hdpos : 1 ≤ d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hZ := normZ_pos (d := d) (by omega) r L
  have hsk : ∀ h ∈ s, h ≤ d * r - L := by
    intro h hh
    have h1 : h ≤ s.sup id := Finset.le_sup (f := id) hh
    have h2 : d ≤ d * r := Nat.le_mul_of_pos_right _ hr
    omega
  have hsA : ∀ h ∈ s, dA h ≤ d := fun h hh => (Finset.le_sup (f := dA) hh).trans hdA
  have hFE : ∀ S ∈ editFam G (modelGraph cls partner),
      S ⊆ edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ := by
    intro S hS
    rw [editFam, matchFam, Finset.mem_filter, Finset.mem_powerset] at hS
    exact hS.1
  have hEcard : ((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card : ℝ)
      ≤ (c₃ : ℝ) * d := by
    exact_mod_cast card_changed_le G hdpos hreg hV cls hstr
  -- the exact expansion (D.9), in real numbers
  have hexp : (matchCount G (d * r - L) : ℝ)
      = ∑ S ∈ editFam G (modelGraph cls partner), if S.card ≤ d * r - L then
          (editSign (modelGraph cls partner) S : ℝ)
            * (matchCountIn (modelGraph cls partner) (Finset.univ \ cover S)
                (d * r - L - S.card) : ℝ) else 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ)
      (editExpansion V G (modelGraph cls partner) (d * r - L))
    push_cast at h
    rw [h, Finset.sum_filter]
  set β : ℕ → ℝ := fun h =>
    ((d : ℝ)⁻¹) ^ h * (if h ∈ s then A / d else (B + cT) * B ^ h) with hβ
  have hβ0 : ∀ h, 0 ≤ β h := by
    intro h
    simp only [hβ]
    split_ifs <;> positivity
  have hdiff : (matchCount G (d * r - L) : ℝ) / normZ d r L - editSeries G cls d L
      = ∑ S ∈ editFam G (modelGraph cls partner),
          (editSign (modelGraph cls partner) S : ℝ) * ((if S.card ≤ d * r - L then
            (matchCountIn (modelGraph cls partner) (Finset.univ \ cover S)
              (d * r - L - S.card) : ℝ) / normZ d r L else 0)
            - ((d : ℝ)⁻¹) ^ S.card
              * tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S))) := by
    rw [hexp, editSeries, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  have hterm : ∀ S ∈ editFam G (modelGraph cls partner),
      |(editSign (modelGraph cls partner) S : ℝ) * ((if S.card ≤ d * r - L then
            (matchCountIn (modelGraph cls partner) (Finset.univ \ cover S)
              (d * r - L - S.card) : ℝ) / normZ d r L else 0)
            - ((d : ℝ)⁻¹) ^ S.card
              * tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S)))|
        ≤ β S.card := by
    intro S hS
    have hsign : |(editSign (modelGraph cls partner) S : ℝ)| = 1 := by
      simp [editSign]
    rw [abs_mul, hsign, one_mul]
    have hT : (cover S).card = 2 * S.card := card_cover hS
    generalize S.card = h at hT ⊢
    generalize hm : (matchCountIn (modelGraph cls partner) (Finset.univ \ cover S)
      (d * r - L - h) : ℝ) = m
    have hm0 : 0 ≤ m := by rw [← hm]; positivity
    have ht0 : 0 ≤ tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S)) :=
      tcoef_nonneg _ _ _
    have htc : tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S)) ≤ cT :=
      tcoef_le _ _ _
    generalize ht : tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S)) = t
      at ht0 htc ⊢
    have hdh : 0 < ((d : ℝ)⁻¹) ^ h := by positivity
    have hBh : 1 ≤ B ^ h := one_le_pow₀ hB1
    simp only [hβ]
    by_cases hhs : h ∈ s
    · rw [ite_eq_left (hsk h hhs), ite_eq_left hhs]
      have h1 := hRA h V d (hsA h hhs) hV cls hstr.1 (cover S) hT
      rw [hm, ht] at h1
      have h2 : m / normZ d r L - ((d : ℝ)⁻¹) ^ h * t
          = ((d : ℝ)⁻¹) ^ h * ((d : ℝ) ^ h * m / normZ d r L - t) := by
        rw [inv_pow]
        field_simp
      rw [h2, abs_mul, abs_of_pos hdh]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hdh.le
      gcongr
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun h => |C' h|) (fun _ _ => abs_nonneg _) hhs)
    · rw [ite_eq_right hhs]
      have hgoal : ((d : ℝ)⁻¹) ^ h * (B ^ (h + 1) + cT)
          ≤ ((d : ℝ)⁻¹) ^ h * ((B + cT) * B ^ h) := by
        refine mul_le_mul_of_nonneg_left ?_ hdh.le
        rw [pow_succ]
        nlinarith
      have htd : ((d : ℝ)⁻¹) ^ h * t ≤ ((d : ℝ)⁻¹) ^ h * cT :=
        mul_le_mul_of_nonneg_left htc hdh.le
      have htd0 : 0 ≤ ((d : ℝ)⁻¹) ^ h * t := mul_nonneg hdh.le ht0
      have hB10 : 0 ≤ ((d : ℝ)⁻¹) ^ h * B ^ (h + 1) := by positivity
      by_cases hhk : h ≤ d * r - L
      · rw [ite_eq_left hhk]
        have h1 := hRB V (Fin r × Bool) d hd1 hV (by simp [mul_comm]) partner cls
          partner_involutive hstr.1 h (cover S) hT hhk
        rw [hm] at h1
        have h3 : m / normZ d r L ≤ ((d : ℝ)⁻¹) ^ h * B ^ (h + 1) := by
          rw [div_le_iff₀ hZ]
          refine h1.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (?_ : C₂ ^ (h + 1) ≤ B ^ (h + 1)) hdh.le)
            hZ.le))
          · ring
          · exact (le_abs_self _).trans (by
              rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) hC₂B _)
        have h4 : 0 ≤ m / normZ d r L := div_nonneg hm0 hZ.le
        rw [abs_le]
        constructor <;> linarith
      · rw [ite_eq_right hhk, zero_sub, abs_neg, abs_of_nonneg htd0]
        linarith
  rw [hdiff]
  calc |∑ S ∈ editFam G (modelGraph cls partner),
          (editSign (modelGraph cls partner) S : ℝ) * ((if S.card ≤ d * r - L then
            (matchCountIn (modelGraph cls partner) (Finset.univ \ cover S)
              (d * r - L - S.card) : ℝ) / normZ d r L else 0)
            - ((d : ℝ)⁻¹) ^ S.card
              * tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S)))|
      ≤ ∑ S ∈ editFam G (modelGraph cls partner),
          |(editSign (modelGraph cls partner) S : ℝ) * ((if S.card ≤ d * r - L then
            (matchCountIn (modelGraph cls partner) (Finset.univ \ cover S)
              (d * r - L - S.card) : ℝ) / normZ d r L else 0)
            - ((d : ℝ)⁻¹) ^ S.card
              * tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ editFam G (modelGraph cls partner), β S.card := Finset.sum_le_sum hterm
    _ ≤ ∑ h ∈ Finset.range
            ((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card + 1),
          (((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card.choose h : ℕ) : ℝ)
            * β h :=
        sum_apply_card_le _ _ hFE β hβ0
    _ ≤ A / d * A₂ + ∑ h ∈ Finset.range
            ((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card + 1) \ s,
          (c₃ : ℝ) ^ h / (h.factorial : ℝ) * ((B + cT) * B ^ h) :=
        weighted_sum_le hdpos (Nat.cast_nonneg _) hEcard s (by positivity) _
          (fun h => by positivity)
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ ?_
        · have h1 : 2 * (A * A₂) / ε ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hdε)
          rw [div_le_iff₀ hε] at h1
          rw [div_mul_eq_mul_div, div_le_iff₀ hd']
          linarith
        · have h1 := hs (Finset.range
            ((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card + 1) \ s)
            Finset.sdiff_disjoint
          rw [Real.norm_eq_abs] at h1
          have h2 := (le_abs_self _).trans h1.le
          have h3 : ∑ h ∈ Finset.range
              ((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card + 1) \ s,
                (c₃ : ℝ) ^ h / (h.factorial : ℝ) * ((B + cT) * B ^ h)
              = (B + cT) * ∑ h ∈ Finset.range
              ((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card + 1) \ s,
                ((c₃ : ℝ) * B) ^ h / (h.factorial : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun h _ => by rw [mul_pow]; ring
          rw [h3]
          have hBc : 0 < B + cT := by positivity
          calc (B + cT) * ∑ h ∈ Finset.range
                  ((edgesIn (symmDiff G (modelGraph cls partner)) Finset.univ).card + 1) \ s,
                    ((c₃ : ℝ) * B) ^ h / (h.factorial : ℝ)
              ≤ (B + cT) * (ε / (2 * (B + cT))) := mul_le_mul_of_nonneg_left h2 hBc.le
            _ = ε / 2 := by field_simp
    _ = ε := by ring

end Fixed

end UpperMatching
