import UpperMatching.Fixed.Residual.Model
import UpperMatching.Fixed.EditExpansion
import UpperMatching.Fixed.EditBalance

/-!
# Residual counts (Lemma 6.6): the tools for the clique case

* `count_le_of_theta`: the count bound of `Residual/Model.lean` in linear form, with a gain `M`
  when the clique factors satisfy `∏_X θ_X ≥ M^4`;
* `card_edits_le`: for a graph on `2dr` vertices with all degrees `d` and a cell structure, the number
  of changed edges `|E(G) Δ E(K₀)|` is at most `(2C + Cr) d` (`proof.md` 757: "the missing edges
  also number `O(d)`, by counting edges in `K₀`"), for an arbitrary pairing involution;
* `weighted_exp_sum_le`: the truncation of the exponential series (`proof.md` 783, last lines).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Residual

section

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι] {cls : V → ι} {τ : ι → ι}

lemma theta_fixed {T : Finset V} {X : ι} (hfix : τ X = X) :
    theta cls τ T X = ((cell cls T X).card : ℝ) + 1 := by
  unfold theta
  simp only [hfix, ↓reduceIte]

lemma theta_le_prod (cls : V → ι) (τ : ι → ι) (T : Finset V) (X₀ : ι) :
    theta cls τ T X₀ ≤ ∏ X, theta cls τ T X := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀)]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_theta cls τ T X₀))
    (Finset.one_le_prod₀ fun X _ => one_le_theta cls τ T X)

/-- The count bound in linear form, with the gain `M` of the clique factors. -/
lemma count_le_of_theta (C d r L h : ℕ) (hC : C ≤ d) (hd : 1 ≤ d)
    (hV : Fintype.card V = 2 * d * r) (hι : Fintype.card ι = 2 * r)
    (hτ : Function.Involutive τ) (hcell : CellSizes cls d C) (T : Finset V)
    (hT : T.card = 2 * h) (hL : L ≤ d * r) (hh : h ≤ d * r - L)
    (M : ℝ) (hM : 0 ≤ M) (hΘ : M ^ 4 ≤ ∏ X, theta cls τ T X) :
    (matchCountIn (modelGraph cls τ) (Finset.univ \ T) (d * r - L - h) : ℝ) * M
      ≤ KK C ^ (2 * r) * (Real.exp 1 / (d : ℝ)) ^ h * normZ d r L := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hb := count_bound C d r L h hC hd hV hι hτ hcell T hT hL hh
  set c : ℝ := (matchCountIn (modelGraph cls τ) (Finset.univ \ T) (d * r - L - h) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set A : ℝ := KK C ^ (2 * r) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (one_le_KK C)
  have he : Real.exp (4 * (h : ℝ)) = (Real.exp 1 ^ h) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : (c * (d : ℝ) ^ h * M) ^ 4
      ≤ (A * Real.exp 1 ^ h * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L)) ^ 4 := by
    calc (c * (d : ℝ) ^ h * M) ^ 4 = (c * (d : ℝ) ^ h) ^ 4 * M ^ 4 := by ring
      _ ≤ (c * (d : ℝ) ^ h) ^ 4 * ∏ X, theta cls τ T X := by gcongr
      _ ≤ A * Real.exp (4 * (h : ℝ)) * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) ^ 4 := hb
      _ ≤ A ^ 4 * (Real.exp 1 ^ h) ^ 4 * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) ^ 4 := by
          rw [he]
          gcongr
          exact le_self_pow₀ hA1 (by norm_num)
      _ = _ := by ring
  have h2 : c * (d : ℝ) ^ h * M ≤ A * Real.exp 1 ^ h * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  unfold normZ
  have hinv : (d : ℝ) ^ h * ((d : ℝ)⁻¹) ^ h = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  calc c * M = (c * (d : ℝ) ^ h * M) * ((d : ℝ)⁻¹) ^ h := by
        linear_combination (-(c * M)) * hinv
    _ ≤ (A * Real.exp 1 ^ h * ((d.factorial : ℝ) ^ r * (d : ℝ) ^ L)) * ((d : ℝ)⁻¹) ^ h := by
        gcongr
    _ = _ := by
        rw [div_eq_mul_inv, mul_pow]
        ring

/-- The changed edges of a regular graph with a cell structure number `O(d)`. -/
lemma card_edits_le {G : SimpleGraph V} {d r C : ℕ}
    (hdeg : ∀ v : V, (Finset.univ.filter fun u => G.Adj v u).card = d)
    (hV : Fintype.card V = 2 * d * r)
    (hτ : Function.Involutive τ) (hcs : IsCellStructure G d C cls τ) :
    (edgesIn (symmDiff G (modelGraph cls τ)) Finset.univ).card ≤ (2 * C + C * r) * d := by
  set K := modelGraph cls τ with hK
  have hsub : edgesIn (symmDiff G K) Finset.univ ⊆ addedEdges G K ∪ missingEdges G K := by
    intro e he
    rw [mem_edgesIn, Edit.mem_edgeSet_symmDiff] at he
    rw [Finset.mem_union, mem_addedEdges, mem_missingEdges]
    tauto
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- at each vertex
  have hvert : ∀ v : V, ((missingEdges G K).filter fun e => v ∈ e).card
      ≤ C + ((addedEdges G K).filter fun e => v ∈ e).card := by
    intro v
    have hm : ((missingEdges G K).filter fun e => v ∈ e).card
        = (Finset.univ.filter fun u => K.Adj v u ∧ ¬G.Adj v u).card := by
      rw [missingEdges, Edit.card_edgesIn_filter_mem]
      congr 1
      ext u
      simp [SimpleGraph.sdiff_adj]
    have hp : ((addedEdges G K).filter fun e => v ∈ e).card
        = (Finset.univ.filter fun u => G.Adj v u ∧ ¬K.Adj v u).card := by
      rw [addedEdges, Edit.card_edgesIn_filter_mem]
      congr 1
      ext u
      simp [SimpleGraph.sdiff_adj]
    have hG : (Finset.univ.filter fun u => G.Adj v u).card = d := hdeg v
    have hKle : (Finset.univ.filter fun u => K.Adj v u).card ≤ d + C := by
      refine (Finset.card_le_card ?_).trans (hcs.1 (τ (cls v))).2
      intro u hu
      rw [Finset.mem_filter, hK, modelGraph_adj hτ] at hu
      exact mem_classOf.mpr hu.2.2
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun u => K.Adj v u) (fun u => G.Adj v u)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun u => G.Adj v u) (fun u => K.Adj v u)
    rw [Finset.filter_filter, Finset.filter_filter] at h1 h2
    have h3 : (Finset.univ.filter fun u => K.Adj v u ∧ G.Adj v u)
        = (Finset.univ.filter fun u => G.Adj v u ∧ K.Adj v u) := by
      ext u
      simp [and_comm]
    rw [h3] at h1
    rw [hm, hp]
    omega
  have hsumm := Edit.sum_card_filter_mem (K \ G)
  have hsump := Edit.sum_card_filter_mem (G \ K)
  have hle : ∑ v : V, ((edgesIn (K \ G) Finset.univ).filter fun e => v ∈ e).card
      ≤ ∑ v : V, (C + ((edgesIn (G \ K) Finset.univ).filter fun e => v ∈ e).card) :=
    Finset.sum_le_sum fun v _ => hvert v
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul, hsumm,
    hsump] at hle
  have hadd : (addedEdges G K).card ≤ C * d := hcs.2
  have hm' : (missingEdges G K).card = (edgesIn (K \ G) Finset.univ).card := rfl
  have hp' : (addedEdges G K).card = (edgesIn (G \ K) Finset.univ).card := rfl
  have e1 : 2 * d * r * C = 2 * (C * r * d) := by ring
  have e2 : (2 * C + C * r) * d = 2 * (C * d) + C * r * d := by ring
  rw [e1] at hle
  rw [e2]
  omega

end

/-- The truncated exponential series: a gain `1/M` up to order `H`, the tail beyond. -/
lemma weighted_exp_sum_le {A x M : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hM : 0 < M) (H N : ℕ) :
    ∑ h ∈ Finset.range N, (if h ≤ H then A / M else A) * (x ^ h / (h.factorial : ℝ))
      ≤ A / M * Real.exp x + A / 2 ^ H * Real.exp (2 * x) := by
  have hterm : ∀ h ∈ Finset.range N,
      (if h ≤ H then A / M else A) * (x ^ h / (h.factorial : ℝ))
        ≤ A / M * (x ^ h / (h.factorial : ℝ))
          + A / 2 ^ H * ((2 * x) ^ h / (h.factorial : ℝ)) := by
    intro h _
    have h0 : 0 ≤ A / M * (x ^ h / (h.factorial : ℝ)) := by positivity
    have h0' : 0 ≤ A / 2 ^ H * ((2 * x) ^ h / (h.factorial : ℝ)) := by positivity
    by_cases hh : h ≤ H
    · simp only [hh, ↓reduceIte]
      linarith
    · simp only [hh, ↓reduceIte]
      have h2 : (2 : ℝ) ^ H ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : 1 ≤ (2 : ℝ) ^ h / 2 ^ H := by
        rw [le_div_iff₀ (by positivity)]
        simpa using h2
      have h3 : A * (x ^ h / (h.factorial : ℝ))
          ≤ A / 2 ^ H * ((2 * x) ^ h / (h.factorial : ℝ)) := by
        calc A * (x ^ h / (h.factorial : ℝ)) = A * (x ^ h / (h.factorial : ℝ)) * 1 := by ring
          _ ≤ A * (x ^ h / (h.factorial : ℝ)) * ((2 : ℝ) ^ h / 2 ^ H) := by gcongr
          _ = _ := by
              rw [mul_pow]
              ring
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := Real.sum_le_exp_of_nonneg hx N
  have h2 := Real.sum_le_exp_of_nonneg (x := 2 * x) (by positivity) N
  gcongr

end Residual

end Fixed

end UpperMatching
