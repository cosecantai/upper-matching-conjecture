import UpperMatching.Basic
import UpperMatching.Block
import UpperMatching.Perfect
import UpperMatching.RealRoots

/-!
# Section 6 (fixed block count `r`, fixed vacancy count `L`, degree `d → ∞`): definitions

Shared definitions for the statements of `UpperMatching/Fixed/Statements.lean` and the assembly
`UpperMatching/Fixed/Assembly.lean` (Part D of `proof.md`, lines 612–841; article Section 6).
Everything is a finite object: finite sets, finite sums, matrices.

* `normZ d r L = (d!)^r d^L`, the normalization `Z`.
* `matchCountIn G S j`: matchings with `j` edges inside the vertex set `S`;
  `matchCount_eq_sum_vacancy`: `m_{N-L}(G)` is the sum, over the sets `U` of `2L` uncovered
  vertices, of the number of perfect matchings of `G - U`.
* cells: `classOf`, `modelGraph cls τ` (the complete model `K_0`), `partner`, `addedEdges` (`E_+`),
  `missingEdges` (`E_-`), `CellSizes`, `IsCellStructure`, `partnerDeg`.
* charges and the vacancy coefficients: `charge`, `chargeSum`, `tcoef r L w = ⟨T z^{-w}⟩`.
* signed edits: `editFam`, `editSign`, `editSeries`.
* supported permutations and spectral quantities: `suppPerms`, `gapB0`, `coarseDefect`.
* the random reveal of Section 6.1: `condFam`, `revealQ`, `revealS`, `revealU`, `revealK`,
  `revealT`, `bernE`, `revealE`, `revealJ`, `margM`, `margP`, `labelG`, `labelD`, `labelV`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

/-! ### Normalization -/

/-- The normalization `Z = (d!)^r d^L` of Section 6.5. -/
noncomputable def normZ (d r L : ℕ) : ℝ := (d.factorial : ℝ) ^ r * (d : ℝ) ^ L

lemma normZ_pos {d : ℕ} (hd : 0 < d) (r L : ℕ) : 0 < normZ d r L := by
  unfold normZ
  positivity

/-! ### Matchings inside a vertex set, vacancy sets -/

section Counts

variable {V : Type*} (G : SimpleGraph V)

/-- `m_j(G[S])`: the number of matchings of `G` with `j` edges, all inside `S`. -/
noncomputable def matchCountIn (S : Finset V) (j : ℕ) : ℕ :=
  ((matchFam G S).filter fun M => M.card = j).card

lemma matchCountIn_univ [Fintype V] (j : ℕ) :
    matchCountIn G Finset.univ j = matchCount G j :=
  (matchCount_eq_card j).symm

/-- In a graph on `2N` vertices, a matching with `N - L` edges leaves a set `U` of `2L` vertices
uncovered and is a perfect matching of `G - U`.  (Stated for an arbitrary `DecidableEq V`
instance, which is used only for the set difference `univ \ U`.) -/
theorem matchCount_eq_sum_vacancy [Fintype V] [DecidableEq V] {N L : ℕ} (hV : Fintype.card V = 2 * N)
    (hL : L ≤ N) :
    matchCount G (N - L)
      = ∑ U ∈ (Finset.univ : Finset V).powersetCard (2 * L),
          (perfFam G (Finset.univ \ U)).card := by
  rw [matchCount_eq_card]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun M => Finset.univ \ cover M)
    (t := (Finset.univ : Finset V).powersetCard (2 * L))]
  · refine Finset.sum_congr rfl fun U hU => ?_
    congr 1
    ext M
    simp only [Finset.mem_filter, mem_perfFam]
    constructor
    · rintro ⟨⟨hM, -⟩, hU'⟩
      have hcov : cover M = Finset.univ \ U := by
        rw [← hU', sdiff_sdiff_right_self]
        simp
      refine ⟨?_, hcov⟩
      rw [mem_matchFam] at hM ⊢
      refine ⟨fun e he => ⟨(hM.1 e he).1, fun v hv => ?_⟩, hM.2⟩
      rw [← hcov]
      exact mem_cover.mpr ⟨e, he, hv⟩
    · rintro ⟨hM, hcov⟩
      have hM' : M ∈ matchFam G Finset.univ := matchFam_mono G (Finset.subset_univ _) hM
      refine ⟨⟨hM', ?_⟩, ?_⟩
      · have h1 := card_cover hM'
        rw [hcov, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hV,
          (Finset.mem_powersetCard.mp hU).2] at h1
        omega
      · rw [hcov, sdiff_sdiff_right_self]
        simp
  · intro M hM
    rw [Finset.mem_coe, Finset.mem_filter] at hM
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have h1 := card_cover hM.1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, h1, hM.2]
    omega

end Counts

/-! ### Cells, the complete model, edits -/

section Cells

variable {V : Type*} {ι : Type*}

/-- The class with label `i`. -/
noncomputable def classOf [Fintype V] (cls : V → ι) (i : ι) : Finset V :=
  Finset.univ.filter fun v => cls v = i

lemma mem_classOf [Fintype V] {cls : V → ι} {i : ι} {v : V} : v ∈ classOf cls i ↔ cls v = i := by
  simp [classOf]

/-- The complete model `K_0` on a labelled partition: `u ≠ v` are adjacent when the class of `v`
is the `τ`-partner of the class of `u` (for an involution `τ`; a fixed point of `τ` gives a
clique cell, a pair of distinct classes exchanged by `τ` gives a complete bipartite cell). -/
def modelGraph (cls : V → ι) (τ : ι → ι) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => cls v = τ (cls u)

lemma modelGraph_adj {cls : V → ι} {τ : ι → ι} (hτ : Function.Involutive τ) {u v : V} :
    (modelGraph cls τ).Adj u v ↔ u ≠ v ∧ cls v = τ (cls u) := by
  rw [modelGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · rw [h, hτ]

/-- The partner of a class in a paired labelling `V → Fin r × Bool`: same pair, other side. -/
def partner {r : ℕ} (x : Fin r × Bool) : Fin r × Bool := (x.1, !x.2)

lemma partner_involutive {r : ℕ} : Function.Involutive (partner (r := r)) := by
  rintro ⟨i, b⟩
  simp [partner]

lemma partner_ne {r : ℕ} (x : Fin r × Bool) : partner x ≠ x := by
  rcases x with ⟨i, b⟩
  simp [partner]

lemma modelGraph_partner_adj {r : ℕ} {cls : V → Fin r × Bool} {u v : V} :
    (modelGraph cls partner).Adj u v ↔ cls v = partner (cls u) := by
  rw [modelGraph_adj partner_involutive]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact partner_ne _ h.symm

/-- The added edges `E_+ = E(G) \ E(K)`. -/
noncomputable def addedEdges [Fintype V] (G K : SimpleGraph V) : Finset (Sym2 V) :=
  edgesIn (G \ K) Finset.univ

/-- The missing edges `E_- = E(K) \ E(G)`. -/
noncomputable def missingEdges [Fintype V] (G K : SimpleGraph V) : Finset (Sym2 V) :=
  edgesIn (K \ G) Finset.univ

lemma mem_addedEdges [Fintype V] {G K : SimpleGraph V} {e : Sym2 V} :
    e ∈ addedEdges G K ↔ e ∈ G.edgeSet ∧ e ∉ K.edgeSet := by
  rw [addedEdges, mem_edgesIn, SimpleGraph.edgeSet_sdiff]
  simp

lemma mem_missingEdges [Fintype V] {G K : SimpleGraph V} {e : Sym2 V} :
    e ∈ missingEdges G K ↔ e ∈ K.edgeSet ∧ e ∉ G.edgeSet := by
  rw [missingEdges, mem_edgesIn, SimpleGraph.edgeSet_sdiff]
  simp

/-- All classes have `d + O(1)` vertices: between `d - C` and `d + C`. -/
def CellSizes [Fintype V] (cls : V → ι) (d C : ℕ) : Prop :=
  ∀ i, d ≤ (classOf cls i).card + C ∧ (classOf cls i).card ≤ d + C

/-- The conclusion of Lemma 6.5 with the constant `C`: all classes have between `d - C` and
`d + C` vertices, and at most `C d` edges of `G` are not edges of the complete model. -/
def IsCellStructure [Fintype V] (G : SimpleGraph V) (d C : ℕ) (cls : V → ι) (τ : ι → ι) : Prop :=
  CellSizes cls d C ∧ (addedEdges G (modelGraph cls τ)).card ≤ C * d

/-- The number of neighbours of `v` in the partner class of `v`. -/
noncomputable def partnerDeg [Fintype V] {r : ℕ} (G : SimpleGraph V) (cls : V → Fin r × Bool)
    (v : V) : ℕ :=
  (Finset.univ.filter fun u => G.Adj v u ∧ cls u = partner (cls v)).card

/-! ### Charges and the vacancy coefficients -/

/-- The charge of a class: `+e_j` for `(j, true)` and `-e_j` for `(j, false)`. -/
def charge {r : ℕ} (x : Fin r × Bool) : Fin r → ℤ :=
  fun j => if x.1 = j then (if x.2 then 1 else -1) else 0

/-- The total charge `∑_{v ∈ T} q(v)` of a set of vertices.  For `T = univ` this is the vector
`b`; for the set `T = cover S` of ends of a matching `S` it is `q(S)`. -/
noncomputable def chargeSum {r : ℕ} (cls : V → Fin r × Bool) (T : Finset V) : Fin r → ℤ :=
  ∑ v ∈ T, charge (cls v)

/-- The coefficient of `z^w` in `T(z) = (∑_j (z_j + z_j⁻¹))^{2L} / (2L)!`, that is
`⟨T(z) z^{-w}⟩`: the number of words of length `2L` in the `2r` classes with total charge `w`,
divided by `(2L)!`.  Equivalently `∑ ∏_X 1 / u_X!` over the vectors `(u_X)` of numbers of
uncovered vertices per class with `∑_X u_X = 2L` and `∑_X u_X q(X) = w`. -/
noncomputable def tcoef (r L : ℕ) (w : Fin r → ℤ) : ℝ :=
  ((Finset.univ.filter fun f : Fin (2 * L) → Fin r × Bool => ∑ i, charge (f i) = w).card : ℝ)
    / ((2 * L).factorial : ℝ)

lemma tcoef_nonneg (r L : ℕ) (w : Fin r → ℤ) : 0 ≤ tcoef r L w := by
  unfold tcoef
  positivity

/-- `c_0 = ⟨T⟩ > 0`. -/
lemma tcoef_zero_pos {r : ℕ} (hr : 0 < r) (L : ℕ) : 0 < tcoef r L 0 := by
  unfold tcoef
  refine div_pos ?_ (by positivity)
  norm_cast
  rw [Finset.card_pos]
  refine ⟨fun i => (⟨0, hr⟩, decide (i.val < L)), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  funext j
  rw [Finset.sum_apply]
  simp only [charge, Pi.zero_apply, decide_eq_true_eq]
  by_cases hj : (⟨0, hr⟩ : Fin r) = j
  · simp only [hj, ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < L then (1 : ℤ) else -1) (2 * L), two_mul,
      Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range L, (if x < L then (1 : ℤ) else -1) = L := by
      rw [Finset.sum_ite_of_true (fun x hx => Finset.mem_range.mp hx)]
      simp
    have h2 : ∑ x ∈ Finset.range L, (if L + x < L then (1 : ℤ) else -1) = -L := by
      rw [Finset.sum_ite_of_false (fun x _ => by omega)]
      simp
    rw [h1, h2]
    ring
  · simp [hj]

/-! ### Signed edits -/

/-- The matchings in the set `ℰ = E_+ ∪ E_-` of changed edges. -/
noncomputable def editFam [Fintype V] (G K : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  matchFam (symmDiff G K) Finset.univ

/-- The sign `∏_{e ∈ S} ε_e` of a set of changed edges: `-1` for each edge of the model `K`
(a missing edge), `+1` for each added edge. -/
noncomputable def editSign (K : SimpleGraph V) (S : Finset (Sym2 V)) : ℤ :=
  (-1) ^ (S.filter fun e => e ∈ K.edgeSet).card

/-- The main term of (D.13): `⟨T(z) z^{-b} W(z)⟩ = ∑_S (∏_{e ∈ S} ε_e) d^{-|S|} ⟨T z^{q(S)-b}⟩`,
the sum over all matchings `S` in the set of changed edges. -/
noncomputable def editSeries [Fintype V] {r : ℕ} (G : SimpleGraph V) (cls : V → Fin r × Bool)
    (d L : ℕ) : ℝ :=
  ∑ S ∈ editFam G (modelGraph cls partner),
    (editSign (modelGraph cls partner) S : ℝ) * ((d : ℝ)⁻¹) ^ S.card *
      tcoef r L (chargeSum cls Finset.univ - chargeSum cls (cover S))

end Cells

/-! ### Supported permutations and spectral quantities -/

section Spectral

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The permutations `σ` supported on the adjacency matrix of `H`: `σ v` is a neighbour of `v`
for every `v`.  Their number is the permanent of the adjacency matrix. -/
def suppPerms (H : SimpleGraph W) [DecidableRel H.Adj] : Finset (Equiv.Perm W) :=
  Finset.univ.filter fun σ => ∀ v, H.Adj v (σ v)

lemma mem_suppPerms {H : SimpleGraph W} [DecidableRel H.Adj] {σ : Equiv.Perm W} :
    σ ∈ suppPerms H ↔ ∀ v, H.Adj v (σ v) := by
  simp [suppPerms]

/-- The gap `B_0(Ω) = ∑_i log(d_i!)/d_i - log |Ω|` of a family `Ω` of supported permutations of
the adjacency matrix of `H`. -/
noncomputable def gapB0 (H : SimpleGraph W) [DecidableRel H.Adj] (Ω : Finset (Equiv.Perm W)) :
    ℝ :=
  ∑ v, logFactDiv (H.degree v) - Real.log (Ω.card : ℝ)

/-- `∑_l λ_l² (1 - λ_l²)²` over the eigenvalues `λ_l` of `A/d`, written with traces:
`tr (A/d)² - 2 tr (A/d)⁴ + tr (A/d)⁶`.  With `s_l = |λ_l| ≤ 1` it lies between
`∑ s_l² (1 - s_l)²` (the left side of (D.3)) and four times that sum. -/
noncomputable def coarseDefect (H : SimpleGraph W) [DecidableRel H.Adj] (d : ℕ) : ℝ :=
  Matrix.trace (H.adjMatrix ℝ ^ 2) / (d : ℝ) ^ 2 - 2 * (Matrix.trace (H.adjMatrix ℝ ^ 4) / (d : ℝ) ^ 4)
    + Matrix.trace (H.adjMatrix ℝ ^ 6) / (d : ℝ) ^ 6

/-! ### The random reveal (Section 6.1) -/

/-- The members of `Ω` that agree with `σ` on the rows outside `R`: the conditional law of a
uniform member of `Ω` given the images of the rows that are not retained. -/
def condFam (Ω : Finset (Equiv.Perm W)) (σ : Equiv.Perm W) (R : Finset W) :
    Finset (Equiv.Perm W) :=
  Ω.filter fun σ' => ∀ i, i ∉ R → σ' i = σ i

/-- `Q_{ij}`: the conditional probability that row `i` is assigned to column `j`. -/
noncomputable def revealQ (Ω : Finset (Equiv.Perm W)) (σ : Equiv.Perm W) (R : Finset W)
    (i j : W) : ℝ :=
  (((condFam Ω σ R).filter fun σ' => σ' i = j).card : ℝ) / ((condFam Ω σ R).card : ℝ)

/-- `s_i = ∑_{j ∈ σR} A_{ij}`: the number of available columns of row `i`. -/
def revealS (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W) (R : Finset W)
    (i : W) : ℕ :=
  (R.filter fun h => H.Adj i (σ h)).card

/-- `U_{ij} = A_{ij} / s_i` (used for rows `i ∈ R` and columns `j ∈ σR`). -/
noncomputable def revealU (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W)
    (R : Finset W) (i j : W) : ℝ :=
  if H.Adj i j then ((revealS H σ R i : ℝ))⁻¹ else 0

/-- `K = ∑_{i ∈ R, j ∈ σR} Q_{ij} log (Q_{ij} / U_{ij})`, terms with `Q_{ij} = 0` being zero. -/
noncomputable def revealK (H : SimpleGraph W) [DecidableRel H.Adj] (Ω : Finset (Equiv.Perm W))
    (σ : Equiv.Perm W) (R : Finset W) : ℝ :=
  ∑ i ∈ R, ∑ j ∈ R.image σ,
    revealQ Ω σ R i j * Real.log (revealQ Ω σ R i j / revealU H σ R i j)

/-- `T_j = ∑_{i ∈ R} U_{ij}`. -/
noncomputable def revealT (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W)
    (R : Finset W) (j : W) : ℝ :=
  ∑ i ∈ R, revealU H σ R i j

/-- The expectation of `F R` when each row is retained in `R` independently with probability
`p`. -/
noncomputable def bernE (p : ℝ) (F : Finset W → ℝ) : ℝ :=
  ∑ R ∈ (Finset.univ : Finset W).powerset,
    p ^ R.card * (1 - p) ^ (Fintype.card W - R.card) * F R

lemma bernE_const (p c : ℝ) : bernE (W := W) p (fun _ => c) = c := by
  unfold bernE
  rw [← Finset.sum_mul, ← Finset.card_univ, Finset.sum_pow_mul_eq_add_pow]
  simp

lemma bernE_add (p : ℝ) (F F' : Finset W → ℝ) :
    bernE p (fun R => F R + F' R) = bernE p F + bernE p F' := by
  unfold bernE
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun R _ => by ring

lemma bernE_const_mul (p c : ℝ) (F : Finset W → ℝ) :
    bernE p (fun R => c * F R) = c * bernE p F := by
  unfold bernE
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun R _ => by ring

lemma bernE_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {F F' : Finset W → ℝ}
    (h : ∀ R, F R ≤ F' R) : bernE p F ≤ bernE p F' := by
  unfold bernE
  refine Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h R) ?_
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- The expectation of `F σ R` for `σ` uniform in `Ω` and `R` the set of rows retained
independently with probability `p`, independently of `σ`. -/
noncomputable def revealE (Ω : Finset (Equiv.Perm W)) (p : ℝ)
    (F : Equiv.Perm W → Finset W → ℝ) : ℝ :=
  bernE p fun R => ((Ω.card : ℝ))⁻¹ * ∑ σ ∈ Ω, F σ R

/-- `J(p) = 𝔼 K`. -/
noncomputable def revealJ (H : SimpleGraph W) [DecidableRel H.Adj] (Ω : Finset (Equiv.Perm W))
    (p : ℝ) : ℝ :=
  revealE Ω p (revealK H Ω)

/-- `M_{ij} = ℙ(σ i = j)` for `σ` uniform in `Ω`. -/
noncomputable def margM (Ω : Finset (Equiv.Perm W)) (i j : W) : ℝ :=
  ((Ω.filter fun σ => σ i = j).card : ℝ) / (Ω.card : ℝ)

/-- `P_{ij} = A_{ij} / d_i`. -/
noncomputable def margP (H : SimpleGraph W) [DecidableRel H.Adj] (i j : W) : ℝ :=
  if H.Adj i j then ((H.degree i : ℝ))⁻¹ else 0

/-- `g_i = ∑_{j ∈ σR} U_{ij} f_j` for real column labels `f`. -/
noncomputable def labelG (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W)
    (R : Finset W) (f : W → ℝ) (i : W) : ℝ :=
  ∑ j ∈ R.image σ, revealU H σ R i j * f j

/-- `D = ∑_{i ∈ R} (g_i - f_{σ i})`. -/
noncomputable def labelD (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W)
    (R : Finset W) (f : W → ℝ) : ℝ :=
  ∑ i ∈ R, (labelG H σ R f i - f (σ i))

/-- `V = ∑_{i ∈ R, j ∈ σR} U_{ij} (f_j - g_i)²`. -/
noncomputable def labelV (H : SimpleGraph W) [DecidableRel H.Adj] (σ : Equiv.Perm W)
    (R : Finset W) (f : W → ℝ) : ℝ :=
  ∑ i ∈ R, ∑ j ∈ R.image σ, revealU H σ R i j * (f j - labelG H σ R f i) ^ 2

end Spectral

end Fixed

end UpperMatching
