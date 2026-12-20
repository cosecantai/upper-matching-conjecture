import UpperMatching.Fixed.Statements

/-!
# Lemma 6.3, part (d): the matrix inequality

For the zero-one matrix `B_{ih} = A_{i,σ(h)}` (the adjacency matrix with its columns permuted by
a permutation `σ`), with all row and column sums at most `d`,
`d⁻² ‖B - BᵗB/d‖_F² ≥ ¼ (tr (A/d)² - 2 tr (A/d)⁴ + tr (A/d)⁶)` (`coarseDefect_le`;
`proof.md` line 688).

The source diagonalises `BᵗB/d²` and uses the reverse triangle inequality on each eigenvector,
which gives `∑_l s_l² (1 - s_l)²`.  Here the inequality is proved without eigenvalues: with
`M = B/d`, `S = MᵗM`, `Δ = M - S` one has `S - S² = SΔ + ΔᵗS + ΔᵗΔ`, hence
`tr S(1-S)² = 2 ⟨MΔᵗ, M(1-S)⟩ + ‖Δ‖² - ‖MΔᵗ‖²`, and `‖M(1-S)‖² = tr S(1-S)²`,
`‖MΔᵗ‖ ≤ ‖Δ‖` (`M` is a contraction because of the row and column sums).
-/

set_option linter.unusedSectionVars false

open Finset Matrix

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Column

/-! ### Weighted Cauchy–Schwarz -/

lemma wsum_sq_le {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * y i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * y i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))

lemma wsum_pow_four_le {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * y i) ^ 4 ≤ (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * y i ^ 4 := by
  have h1 := wsum_sq_le s w y hw
  have h2 := wsum_sq_le s w (fun i => y i ^ 2) hw
  have hW : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have h0 : 0 ≤ ∑ i ∈ s, w i * y i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have e : ∀ i, (y i ^ 2) ^ 2 = y i ^ 4 := fun i => by ring
  simp only [e] at h2
  calc (∑ i ∈ s, w i * y i) ^ 4 = ((∑ i ∈ s, w i * y i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * y i ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, w i) ^ 2 * (∑ i ∈ s, w i * y i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, w i) ^ 2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * y i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### The squared Frobenius norm -/

/-- `‖X‖_F² = tr (XᵗX)`. -/
noncomputable def fro (X : Matrix W W ℝ) : ℝ := Matrix.trace (Xᵀ * X)

lemma trace_transpose_mul_eq (X Y : Matrix W W ℝ) :
    Matrix.trace (Xᵀ * Y) = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma fro_eq_sum (X : Matrix W W ℝ) : fro X = ∑ i, ∑ j, X i j ^ 2 := by
  rw [fro, trace_transpose_mul_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm

lemma fro_nonneg (X : Matrix W W ℝ) : 0 ≤ fro X := by
  rw [fro_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma fro_transpose (X : Matrix W W ℝ) : fro Xᵀ = fro X := by
  rw [fro_eq_sum, fro_eq_sum, Finset.sum_comm]
  rfl

lemma fro_smul (c : ℝ) (X : Matrix W W ℝ) : fro (c • X) = c ^ 2 * fro X := by
  rw [fro_eq_sum, fro_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.smul_apply, smul_eq_mul]
    ring

lemma two_inner_le (a b : Matrix W W ℝ) :
    2 * Matrix.trace (aᵀ * b) ≤ 2 * fro a + fro b / 2 := by
  rw [trace_transpose_mul_eq, fro_eq_sum, fro_eq_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (2 * a i j - b i j)]

/-! ### The inequality for a contraction -/

lemma core_contraction (M : Matrix W W ℝ) (hM : ∀ Y : Matrix W W ℝ, fro (M * Y) ≤ fro Y) :
    Matrix.trace (Mᵀ * M) - 2 * Matrix.trace ((Mᵀ * M) ^ 2) + Matrix.trace ((Mᵀ * M) ^ 3)
      ≤ 4 * fro (M - Mᵀ * M) := by
  set S : Matrix W W ℝ := Mᵀ * M with hSdef
  have hS : Sᵀ = S := by
    rw [hSdef, Matrix.transpose_mul, Matrix.transpose_transpose]
  set Δ : Matrix W W ℝ := M - S with hΔdef
  have hΔt : Δᵀ = Mᵀ - S := by
    rw [hΔdef, Matrix.transpose_sub, hS]
  have h1S : (1 - S)ᵀ = 1 - S := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hS]
  set X : ℝ := Matrix.trace S - 2 * Matrix.trace (S ^ 2) + Matrix.trace (S ^ 3) with hX
  -- `‖M (1 - S)‖² = X`
  have hb : fro (M * (1 - S)) = X := by
    rw [fro, Matrix.transpose_mul, h1S]
    have e : (1 - S) * Mᵀ * (M * (1 - S)) = S - 2 • S ^ 2 + S ^ 3 := by
      have : (1 - S) * Mᵀ * (M * (1 - S)) = (1 - S) * S * (1 - S) := by
        rw [hSdef]
        simp only [Matrix.mul_assoc]
      rw [this]
      noncomm_ring
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hX]
    simp
  -- `‖M Δᵗ‖² = tr (S ΔᵗΔ)`
  have ha : fro (M * Δᵀ) = Matrix.trace (S * Δᵀ * Δ) := by
    rw [fro, Matrix.transpose_mul, Matrix.transpose_transpose]
    have : Δ * Mᵀ * (M * Δᵀ) = Δ * (S * Δᵀ) := by
      rw [hSdef]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
  -- `⟨M Δᵗ, M (1 - S)⟩ = tr (Δ S (1 - S))`
  have hab : Matrix.trace ((M * Δᵀ)ᵀ * (M * (1 - S))) = Matrix.trace (Δ * (S * (1 - S))) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have : Δ * Mᵀ * (M * (1 - S)) = Δ * (S * (1 - S)) := by
      rw [hSdef]
      simp only [Matrix.mul_assoc]
    rw [this]
  -- the identity `S - S² = SΔ + ΔᵗS + ΔᵗΔ`
  have key : S - S * S = S * Δ + Δᵀ * S + Δᵀ * Δ := by
    rw [hΔt, hΔdef]
    have : Mᵀ * M = S := rfl
    simp only [Matrix.mul_sub, Matrix.sub_mul, this]
    abel
  have hXe : X = 2 * Matrix.trace (Δ * (S * (1 - S))) + fro Δ - fro (M * Δᵀ) := by
    have e1 : S - 2 • S ^ 2 + S ^ 3 = (1 - S) * (S - S * S) := by noncomm_ring
    have e2 : X = Matrix.trace ((1 - S) * (S - S * S)) := by
      rw [← e1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hX]
      simp
    have t1 : Matrix.trace ((1 - S) * (S * Δ)) = Matrix.trace (Δ * (S * (1 - S))) := by
      have : (1 - S) * (S * Δ) = (S * (1 - S)) * Δ := by noncomm_ring
      rw [this, Matrix.trace_mul_comm]
    have t2 : Matrix.trace ((1 - S) * (Δᵀ * S)) = Matrix.trace (Δ * (S * (1 - S))) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hS, h1S, Matrix.mul_assoc, Matrix.trace_mul_comm]
      have : Δ * (1 - S) * S = Δ * (S * (1 - S)) := by noncomm_ring
      rw [this]
    have t3 : Matrix.trace ((1 - S) * (Δᵀ * Δ)) = fro Δ - fro (M * Δᵀ) := by
      have : (1 - S) * (Δᵀ * Δ) = Δᵀ * Δ - S * Δᵀ * Δ := by noncomm_ring
      rw [this, Matrix.trace_sub, ha]
      rfl
    rw [e2, key, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, t1, t2, t3]
    ring
  have h2 := two_inner_le (M * Δᵀ) (M * (1 - S))
  rw [hab, hb] at h2
  have h3 : fro (M * Δᵀ) ≤ fro Δ := (hM Δᵀ).trans (fro_transpose Δ).le
  linarith

/-- The same with the scale `d`: if `‖B Y‖_F ≤ d ‖Y‖_F` for all `Y` then
`tr(BᵗB)/d² - 2 tr(BᵗB)²/d⁴ + tr(BᵗB)³/d⁶ ≤ 4 ‖B - BᵗB/d‖_F² / d²`. -/
lemma core_scaled (B : Matrix W W ℝ) {d : ℝ} (hd : 0 < d)
    (hB : ∀ Y : Matrix W W ℝ, fro (B * Y) ≤ d ^ 2 * fro Y) :
    Matrix.trace (Bᵀ * B) / d ^ 2 - 2 * (Matrix.trace ((Bᵀ * B) ^ 2) / d ^ 4)
        + Matrix.trace ((Bᵀ * B) ^ 3) / d ^ 6
      ≤ 4 * (fro (B - d⁻¹ • (Bᵀ * B)) / d ^ 2) := by
  have hM : ∀ Y : Matrix W W ℝ, fro ((d⁻¹ • B) * Y) ≤ fro Y := by
    intro Y
    rw [Matrix.smul_mul, fro_smul]
    have := hB Y
    rw [inv_pow]
    calc (d ^ 2)⁻¹ * fro (B * Y) ≤ (d ^ 2)⁻¹ * (d ^ 2 * fro Y) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = fro Y := by field_simp
  have h := core_contraction (d⁻¹ • B) hM
  have e1 : (d⁻¹ • B)ᵀ * (d⁻¹ • B) = (d⁻¹) ^ 2 • (Bᵀ * B) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have e2 : d⁻¹ • B - (d⁻¹) ^ 2 • (Bᵀ * B) = d⁻¹ • (B - d⁻¹ • (Bᵀ * B)) := by
    rw [smul_sub, smul_smul, sq]
  rw [e1, e2, fro_smul, smul_pow, smul_pow, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul] at h
  simp only [smul_eq_mul] at h
  have e3 : ((d⁻¹) ^ 2) ^ 2 = (d ^ 4)⁻¹ := by rw [inv_pow, inv_pow]; ring_nf
  have e4 : ((d⁻¹) ^ 2) ^ 3 = (d ^ 6)⁻¹ := by rw [inv_pow, inv_pow]; ring_nf
  rw [e3, e4, inv_pow] at h
  calc Matrix.trace (Bᵀ * B) / d ^ 2 - 2 * (Matrix.trace ((Bᵀ * B) ^ 2) / d ^ 4)
        + Matrix.trace ((Bᵀ * B) ^ 3) / d ^ 6
      = (d ^ 2)⁻¹ * Matrix.trace (Bᵀ * B) - 2 * ((d ^ 4)⁻¹ * Matrix.trace ((Bᵀ * B) ^ 2))
        + (d ^ 6)⁻¹ * Matrix.trace ((Bᵀ * B) ^ 3) := by ring
    _ ≤ 4 * ((d ^ 2)⁻¹ * fro (B - d⁻¹ • (Bᵀ * B))) := h
    _ = _ := by ring

/-- A nonnegative matrix with row and column sums at most `d` satisfies `‖B Y‖_F ≤ d ‖Y‖_F`. -/
lemma fro_mul_le (B : Matrix W W ℝ) {d : ℝ} (hd : 0 ≤ d) (h0 : ∀ i h, 0 ≤ B i h)
    (hrow : ∀ i, ∑ h, B i h ≤ d) (hcol : ∀ h, ∑ i, B i h ≤ d) (Y : Matrix W W ℝ) :
    fro (B * Y) ≤ d ^ 2 * fro Y := by
  rw [fro_eq_sum, fro_eq_sum]
  calc ∑ i, ∑ j, (B * Y) i j ^ 2
      ≤ ∑ i, ∑ j, d * ∑ h, B i h * Y h j ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (wsum_sq_le Finset.univ (fun h => B i h) (fun h => Y h j) fun h _ => h0 i h).trans ?_
        exact mul_le_mul_of_nonneg_right (hrow i)
          (Finset.sum_nonneg fun h _ => mul_nonneg (h0 i h) (sq_nonneg _))
    _ = d * ∑ h, ∑ j, (∑ i, B i h) * Y h j ^ 2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        calc ∑ i, ∑ j, ∑ h, d * (B i h * Y h j ^ 2) = ∑ i, ∑ h, ∑ j, d * (B i h * Y h j ^ 2) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ h, ∑ i, ∑ j, d * (B i h * Y h j ^ 2) := Finset.sum_comm
          _ = ∑ h, ∑ j, ∑ i, d * (B i h * Y h j ^ 2) :=
              Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ ≤ d * ∑ h, ∑ j, d * Y h j ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hd
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (hcol h) (sq_nonneg _)
    _ = d ^ 2 * ∑ i, ∑ j, Y i j ^ 2 := by
        simp_rw [← Finset.mul_sum]
        ring

/-! ### The permuted adjacency matrix -/

section Graph

variable (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W)

/-- `B_{ih} = A_{i,σ(h)}`. -/
noncomputable def Bm (i h : W) : ℝ := if H.Adj i (σ h) then 1 else 0

lemma Bm_nonneg (i h : W) : 0 ≤ Bm H σ i h := by
  unfold Bm
  split_ifs <;> norm_num

lemma Bm_le_one (i h : W) : Bm H σ i h ≤ 1 := by
  unfold Bm
  split_ifs <;> norm_num

lemma Bm_self {σ : Equiv.Perm W} (hσ : ∀ v, H.Adj v (σ v)) (i : W) : Bm H σ i i = 1 := by
  simp [Bm, hσ i]

lemma sum_Bm_row (i : W) : ∑ h, Bm H σ i h = (H.degree i : ℝ) := by
  unfold Bm
  rw [Equiv.sum_comp σ (fun j => if H.Adj i j then (1 : ℝ) else 0)]
  exact (SimpleGraph.degree_eq_sum_if_adj H (R := ℝ) i).symm

lemma sum_Bm_col (k : W) : ∑ i, Bm H σ i k = (H.degree (σ k) : ℝ) := by
  unfold Bm
  rw [SimpleGraph.degree_eq_sum_if_adj H (R := ℝ) (σ k)]
  exact Finset.sum_congr rfl fun i _ => by simp [SimpleGraph.adj_comm]

/-- The matrix `B`. -/
noncomputable def Bmat : Matrix W W ℝ := (H.adjMatrix ℝ).submatrix id σ

lemma Bmat_apply (i h : W) : Bmat H σ i h = Bm H σ i h := by
  simp [Bmat, Bm, SimpleGraph.adjMatrix_apply]

lemma Bmat_transpose_mul : (Bmat H σ)ᵀ * Bmat H σ = (H.adjMatrix ℝ ^ 2).submatrix σ σ := by
  have h1 : (Bmat H σ)ᵀ = (H.adjMatrix ℝ).submatrix σ (Equiv.refl W) := by
    ext i j
    simp [Bmat, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have h2 : Bmat H σ = (H.adjMatrix ℝ).submatrix (Equiv.refl W) σ := rfl
  rw [h1]
  conv_lhs => rw [h2]
  rw [Matrix.submatrix_mul_equiv, sq]

lemma submatrix_pow (N : Matrix W W ℝ) (j : ℕ) :
    (N.submatrix σ σ) ^ j = (N ^ j).submatrix σ σ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, pow_succ]

lemma trace_submatrix_perm (N : Matrix W W ℝ) : Matrix.trace (N.submatrix σ σ) = Matrix.trace N := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp σ fun i => N i i

/-- **The matrix inequality of Lemma 6.3** (`proof.md` line 688):
`∑_l λ_l² (1 - λ_l²)² ≤ 4 d⁻² ‖B - BᵗB/d‖_F²`. -/
theorem coarseDefect_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, H.degree v ≤ d) :
    coarseDefect H d ≤ 4 * ((∑ k, ∑ h, (Bm H σ h k - (∑ i, Bm H σ i h * Bm H σ i k) / (d : ℝ)) ^ 2)
      / (d : ℝ) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : ∀ Y : Matrix W W ℝ, fro (Bmat H σ * Y) ≤ (d : ℝ) ^ 2 * fro Y := by
    intro Y
    refine fro_mul_le _ hd'.le (fun i h => ?_) (fun i => ?_) (fun h => ?_) Y
    · rw [Bmat_apply]; exact Bm_nonneg H σ i h
    · simp_rw [Bmat_apply]
      rw [sum_Bm_row]
      exact_mod_cast hdeg i
    · simp_rw [Bmat_apply]
      rw [sum_Bm_col]
      exact_mod_cast hdeg (σ h)
  have h := core_scaled (Bmat H σ) hd' hB
  rw [Bmat_transpose_mul, submatrix_pow, submatrix_pow, trace_submatrix_perm,
    trace_submatrix_perm, trace_submatrix_perm, ← pow_mul, ← pow_mul] at h
  have e : fro (Bmat H σ - (d : ℝ)⁻¹ • (H.adjMatrix ℝ ^ 2).submatrix σ σ)
      = ∑ k, ∑ h, (Bm H σ h k - (∑ i, Bm H σ i h * Bm H σ i k) / (d : ℝ)) ^ 2 := by
    rw [← Bmat_transpose_mul, fro_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h' _ => ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    simp only [Matrix.transpose_apply, Bmat_apply]
    rw [div_eq_inv_mul]
  rw [e] at h
  unfold coarseDefect
  exact h

end Graph

end Column

end Fixed

end UpperMatching
