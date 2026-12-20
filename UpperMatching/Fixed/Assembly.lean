import UpperMatching.Fixed.Statements

/-!
# Section 6: the assembly

`fixedParameters_of` derives `FixedParameters` (Theorem 6.1 of the article, `proof.md` lines
612–841) from the propositions of `UpperMatching/Fixed/Statements.lean`.  Nothing here is
assumed: every theorem below is an implication between those propositions.

## The deduction

* `fixedParameters_of_lemmas` (`proof.md` 839, "Proof of S341"): from Lemma 6.5
  (`PartitionOfManyMatchings`), the clique case and the balanced count of Lemma 6.6
  (`CliqueLoss`, `BalancedCount`), the reassignment of Section 6.6 (`PartnerDegreeReassign`),
  Lemma 6.7 (`StrictLossAtPositiveDensity`) and Lemma 6.8 (`FirstEditScale`).
  A graph with `m_k(G) > m_k(H)` has `m_k(G) ≥ (c₀/2) Z`, hence a cell structure; a clique cell
  is excluded; without clique cells the classes are relabelled by `Fin r × Bool`
  (`exists_pairing`, `isCellStructure_comp`) and vertices are reassigned; then either
  `|E_+| ≤ η d` (Lemma 6.8) or `|E_+| ≥ η d` (Lemma 6.7 and the balanced count).
* `partition_of`: Lemma 6.5 from its spectral half and its combinatorial half.
* `fourthTrace_of` (`proof.md` 737–743): the spectral half of Lemma 6.5 from Lemmas 6.3, 6.4
  and `PermGePerfSq`.  Averaging over the vacancy sets (`matchCount_eq_sum_vacancy`) gives a
  residual graph `G - U` with many perfect matchings; its permanent gap is bounded
  (`gapB0_le`); the eigenvalues of its adjacency matrix are counted (`sum_pow_four_ge`,
  `trace_pow_eq_sum_eigenvalues`); closed walks of length four of `G - U` are closed walks of `G`
  (`trace_resGraph_pow_le`).
* `strictLoss_of`: Lemma 6.7 from (D.13) and its analytic half.
* `coarseSpectralTest_of`, `fineSpectralTest_of`: Lemmas 6.3 and 6.4 from `RevealWindow` and
  their probabilistic cores.
* `balancedCount_of`: the balanced count from (D.11) and `ModelCountBalanced`.
* `fixedParameters_of` (ten hypotheses, the lemmas of the article) and
  `fixedParameters_of_cores` (twelve hypotheses, the finest split).

## Differences from the source's route

* The source argues along sequences `d → ∞`; here all constants are chosen explicitly.
* In the proof of Lemma 6.5 the source shows that exactly `2r` eigenvalues of `A/d` are near
  one in absolute value.  Only "at least `2r`" is needed and proved (`sum_pow_four_ge`).
* (D.3) is used in the trace form `∑ λ² (1 - λ²)² ≤ ε` (`coarseDefect`).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

/-! ### From an involution without fixed points to a paired labelling -/

/-- A fixed-point-free involution of `Fin (2r)` is, after relabelling, the exchange of the two
sides of `r` pairs. -/
lemma exists_pairing {r : ℕ} (τ : Fin (2 * r) → Fin (2 * r)) (hτ : Function.Involutive τ)
    (hfix : ∀ i, τ i ≠ i) :
    ∃ e : Fin (2 * r) → Fin r × Bool, Function.Bijective e ∧ ∀ i, e (τ i) = partner (e i) := by
  let S : Finset (Fin (2 * r)) := Finset.univ.filter fun i => i < τ i
  have hS : ∀ i, i ∈ S ↔ i < τ i := fun i => by simp [S]
  have hnot : ∀ i, i ∉ S → τ i ∈ S := by
    intro i hi
    rw [hS] at hi ⊢
    rw [hτ i]
    exact lt_of_le_of_ne (not_lt.mp hi) (hfix i)
  have hin : ∀ i, i ∈ S → τ i ∉ S := by
    intro i hi
    rw [hS] at hi ⊢
    rw [hτ i]
    exact not_lt.mpr hi.le
  have hcard : S.card = r := by
    have h1 : S.image τ = Sᶜ := by
      ext i
      rw [Finset.mem_image, Finset.mem_compl]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hin j hj
      · intro hi
        exact ⟨τ i, hnot i hi, hτ i⟩
    have h2 : (S.image τ).card = S.card := Finset.card_image_of_injective _ hτ.injective
    have h3 := Finset.card_compl S
    rw [← h1, h2, Fintype.card_fin] at h3
    have h4 : S.card ≤ 2 * r := by
      have := Finset.card_le_univ S
      rwa [Fintype.card_fin] at this
    omega
  let idx : S ≃ Fin r := Finset.equivFinOfCardEq hcard
  let rep : Fin (2 * r) → S := fun i => if h : i ∈ S then ⟨i, h⟩ else ⟨τ i, hnot i h⟩
  refine ⟨fun i => (idx (rep i), decide (i ∈ S)), ?_, ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [mul_comm]⟩
    intro i j hij
    simp only [Prod.mk.injEq, decide_eq_decide, EmbeddingLike.apply_eq_iff_eq] at hij
    obtain ⟨h1, h2⟩ := hij
    by_cases hi : i ∈ S
    · have hj := h2.mp hi
      simp only [rep, hi, hj, ↓reduceDIte] at h1
      exact congrArg Subtype.val h1
    · have hj : j ∉ S := fun h => hi (h2.mpr h)
      simp only [rep, hi, hj, ↓reduceDIte] at h1
      exact hτ.injective (congrArg Subtype.val h1)
  · intro i
    by_cases hi : i ∈ S
    · have hi' := hin i hi
      simp [rep, hi, hi', partner, hτ i]
    · have hi' := hnot i hi
      simp [rep, hi, hi', partner]

/-- Relabelling the classes of a cell structure without clique cells by `Fin r × Bool`. -/
lemma isCellStructure_comp {V : Type*} [Fintype V] (G : SimpleGraph V) {r d C : ℕ}
    {cls : V → Fin (2 * r)} {τ : Fin (2 * r) → Fin (2 * r)} (hτ : Function.Involutive τ)
    (hfix : ∀ i, τ i ≠ i) {e : Fin (2 * r) → Fin r × Bool} (he : Function.Bijective e)
    (hpart : ∀ i, e (τ i) = partner (e i)) (h : IsCellStructure G d C cls τ) :
    IsCellStructure G d C (e ∘ cls) partner := by
  have hgraph : modelGraph (e ∘ cls) partner = modelGraph cls τ := by
    ext u v
    rw [modelGraph_partner_adj, modelGraph_adj hτ]
    simp only [Function.comp]
    rw [← hpart, he.1.eq_iff]
    refine ⟨fun h' => ⟨?_, h'⟩, fun h' => h'.2⟩
    rintro rfl
    exact hfix _ h'.symm
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨i, rfl⟩ := he.2 x
    have hcl : classOf (e ∘ cls) (e i) = classOf cls i := by
      ext v
      simp [mem_classOf, he.1.eq_iff]
    rw [hcl]
    exact h.1 i
  · rw [hgraph]
    exact h.2

/-! ### Lemma 6.7 from (D.13) and its analytic half -/

/-- Lemma 6.7 from `EditSeriesApprox` and `EditSeriesStrictLoss`. -/
theorem strictLoss_of (hA : EditSeriesApprox) (hS : EditSeriesStrictLoss) :
    StrictLossAtPositiveDensity := by
  intro r L hr hL C η hη
  obtain ⟨δ, d1, hδ, h1⟩ := hS r L hr hL C η hη
  obtain ⟨d2, h2⟩ := hA r L hr hL C (δ / 2) (by positivity)
  refine ⟨δ / 2, max (max d1 d2) 1, by positivity, ?_⟩
  intro V _ G _ d hd hreg hV cls hstr hdeg hadd
  have hd1 : d1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd3 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hZ := normZ_pos (d := d) (by omega) r L
  have e1 := h1 V G d hd1 hreg hV cls hstr hdeg hadd
  have e2 := h2 V G d hd2 hreg hV cls hstr
  rw [abs_le] at e2
  have h3 : (matchCount G (d * r - L) : ℝ) / normZ d r L ≤ tcoef r L 0 - δ / 2 := by
    linarith [e2.2]
  rwa [div_le_iff₀ hZ] at h3

/-! ### Lemmas 6.3 and 6.4 from their probabilistic cores -/

/-- Lemma 6.3 from `RevealWindow` and `RevealColumnBound`: if the defect exceeded `ε`, then
`J ≥ c ε / 4` on a window `[p₀, 1/2]` so long that the gap would exceed `B`. -/
theorem coarseSpectralTest_of (hWin : RevealWindow) (hCol : RevealColumnBound) :
    CoarseSpectralTest := by
  intro C κ B ε hε
  obtain ⟨c, hc, hcol⟩ := hCol C κ
  have ht : 0 ≤ 4 * (|B| + 1) / (c * ε) := by positivity
  obtain ⟨C', d1, h1⟩ := hcol (Real.exp (-(4 * (|B| + 1) / (c * ε))) / 2) (by positivity)
  refine ⟨max d1 (max (Nat.ceil (4 * C' / (c * ε))) 1), ?_⟩
  intro W _ _ H _ d hd hcard hdeg hne hgap
  simp only [max_le_iff] at hd
  obtain ⟨hd1, hdC, hd0⟩ := hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  by_contra hX
  rw [not_le] at hX
  have hCd : C' / (d : ℝ) ≤ c * ε / 4 := by
    rw [div_le_iff₀ hd']
    have h2 : 4 * C' / (c * ε) ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hdC)
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have key : ∀ p : ℝ, Real.exp (-(4 * (|B| + 1) / (c * ε))) / 2 ≤ p → p ≤ 1 / 2 →
      c * ε / 4 ≤ revealJ H (suppPerms H) p := by
    intro p hp0 hp1
    have h2 := h1 W H d hd1 hcard hdeg hne p hp0 hp1
    have h3 : c * (1 / 2) * ε ≤ c * (1 - p) * coarseDefect H d := by
      apply mul_le_mul _ hX.le hε.le (by nlinarith)
      nlinarith
    linarith
  have hexp : Real.exp (-(4 * (|B| + 1) / (c * ε))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 := hWin W H (suppPerms H) hne (Finset.Subset.refl _)
    (Real.exp (-(4 * (|B| + 1) / (c * ε))) / 2) (1 / 2) (c * ε / 4) (by positivity)
    (by linarith) (by norm_num) key
  have h5 : (1 / 2 : ℝ) / (Real.exp (-(4 * (|B| + 1) / (c * ε))) / 2)
      = Real.exp (4 * (|B| + 1) / (c * ε)) := by
    rw [Real.exp_neg]
    field_simp
  rw [h5, Real.log_exp] at h4
  have h6 : c * ε / 4 * (4 * (|B| + 1) / (c * ε)) = |B| + 1 := by
    field_simp
  rw [h6] at h4
  linarith [le_abs_self B]

/-- Lemma 6.4 from `RevealWindow` and `RevealLabelBound`. -/
theorem fineSpectralTest_of (hWin : RevealWindow) (hLab : RevealLabelBound) :
    FineSpectralTest := by
  intro C κ B
  obtain ⟨c, hc, hlab⟩ := hLab C κ B
  have ht : 0 ≤ (|B| + 1) / c := by positivity
  obtain ⟨δ, M, d0, hδ, h1⟩ := hlab (Real.exp (-((|B| + 1) / c)) / 2) (by positivity)
  refine ⟨δ, M, d0, hδ, ?_⟩
  intro W _ _ H _ d hd hcard hdeg hne hgap μ f hf hev hμ
  by_contra hM
  rw [not_le] at hM
  have key : ∀ p : ℝ, Real.exp (-((|B| + 1) / c)) / 2 ≤ p → p ≤ 1 / 2 →
      c ≤ revealJ H (suppPerms H) p :=
    fun p hp0 hp1 => h1 W H d hd hcard hdeg hne hgap μ f hf hev hμ hM p hp0 hp1
  have hexp : Real.exp (-((|B| + 1) / c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 := hWin W H (suppPerms H) hne (Finset.Subset.refl _)
    (Real.exp (-((|B| + 1) / c)) / 2) (1 / 2) c (by positivity) (by linarith) (by norm_num) key
  have h5 : (1 / 2 : ℝ) / (Real.exp (-((|B| + 1) / c)) / 2) = Real.exp ((|B| + 1) / c) := by
    rw [Real.exp_neg]
    field_simp
  rw [h5, Real.log_exp] at h4
  have h6 : c * ((|B| + 1) / c) = |B| + 1 := by
    field_simp
  rw [h6] at h4
  linarith [le_abs_self B]

/-! ### Eigenvalues and traces -/

/-- The trace of a power of a real symmetric matrix is the power sum of its eigenvalues. -/
lemma trace_pow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    Matrix.trace (A ^ k) = ∑ i, hA.eigenvalues i ^ k := by
  have h := hA.spectral_theorem
  have h2 : A ^ k = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ k) := by
    rw [map_pow, ← h]
  rw [h2, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

lemma sum_pow_four_ge {n : Type*} [Fintype n] (μ : n → ℝ) (r : ℕ) {ε δ x s : ℝ}
    (hδ : 0 < δ) (hδr : 2 * (r : ℝ) * δ ≤ 1 / 2) (hδ1 : δ ≤ 1 / 4) (hεδ : 4 * ε ≤ δ ^ 2)
    (hx : x ≤ 1 / 2) (hs : s ≤ 1 / 4)
    (hcoarse : ∑ i, μ i ^ 2 * (1 - μ i ^ 2) ^ 2 ≤ ε)
    (hfine : ∀ i, 1 - δ ≤ |μ i| → 1 - μ i ^ 2 ≤ x)
    (hsq : 2 * (r : ℝ) - s ≤ ∑ i, μ i ^ 2) :
    2 * (r : ℝ) - 4 * r * x ≤ ∑ i, μ i ^ 4 := by
  set B : Finset n := Finset.univ.filter fun i => 1 / 4 < μ i ^ 2 with hB
  have ht : ∀ i, 0 ≤ μ i ^ 2 * (1 - μ i ^ 2) ^ 2 := fun i => by positivity
  have hti : ∀ i, μ i ^ 2 * (1 - μ i ^ 2) ^ 2 ≤ ε := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)) hcoarse
  have hbig : ∀ i ∈ B, 1 - x ≤ μ i ^ 2 ∧ μ i ^ 2 ≤ 1 + δ := by
    intro i hi
    have hi' : 1 / 4 < μ i ^ 2 := (Finset.mem_filter.mp hi).2
    have h1 : (1 - μ i ^ 2) ^ 2 ≤ δ ^ 2 := by
      nlinarith [hti i, sq_nonneg (1 - μ i ^ 2)]
    have h2 : |1 - μ i ^ 2| ≤ δ := abs_le_of_sq_le_sq h1 hδ.le
    rw [abs_le] at h2
    have h3 : 1 - δ ≤ |μ i| := by
      by_cases h : 1 ≤ |μ i|
      · linarith
      · have h4 : |μ i| ^ 2 ≤ |μ i| := by nlinarith [abs_nonneg (μ i)]
        rw [sq_abs] at h4
        linarith
    exact ⟨by linarith [hfine i h3], by linarith⟩
  have hsmall : ∀ i, i ∉ B → μ i ^ 2 ≤ 2 * (μ i ^ 2 * (1 - μ i ^ 2) ^ 2) := by
    intro i hi
    have hi' : μ i ^ 2 ≤ 1 / 4 := by
      by_contra hcon
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hcon⟩)
    have h0 : 0 ≤ μ i ^ 2 := sq_nonneg _
    have h1 : 9 / 16 ≤ (1 - μ i ^ 2) ^ 2 := by nlinarith
    nlinarith
  have hsplit : ∑ i ∈ B, μ i ^ 2 + ∑ i ∈ Bᶜ, μ i ^ 2 = ∑ i, μ i ^ 2 :=
    Finset.sum_add_sum_compl B _
  have hsm : ∑ i ∈ Bᶜ, μ i ^ 2 ≤ 2 * ε := by
    calc ∑ i ∈ Bᶜ, μ i ^ 2 ≤ ∑ i ∈ Bᶜ, 2 * (μ i ^ 2 * (1 - μ i ^ 2) ^ 2) :=
          Finset.sum_le_sum fun i hi => hsmall i (Finset.mem_compl.mp hi)
      _ ≤ ∑ i, 2 * (μ i ^ 2 * (1 - μ i ^ 2) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_nonneg (by norm_num) (ht i))
      _ = 2 * ∑ i, μ i ^ 2 * (1 - μ i ^ 2) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 2 * ε := by linarith
  have hbg : ∑ i ∈ B, μ i ^ 2 ≤ (B.card : ℝ) * (1 + δ) := by
    calc ∑ i ∈ B, μ i ^ 2 ≤ ∑ i ∈ B, (1 + δ) := Finset.sum_le_sum fun i hi => (hbig i hi).2
      _ = (B.card : ℝ) * (1 + δ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (2 * (r : ℝ)) ≤ B.card := by
    have h1 : (2 * (r : ℝ) - 1) * (1 + δ) < (B.card : ℝ) * (1 + δ) := by nlinarith
    have h2 : 2 * (r : ℝ) - 1 < (B.card : ℝ) := lt_of_mul_lt_mul_right h1 (by linarith)
    have h3 : ((2 * r : ℕ) : ℝ) < ((B.card + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h4 : 2 * r < B.card + 1 := by exact_mod_cast h3
    have h5 : 2 * r ≤ B.card := by omega
    exact_mod_cast h5
  have hfour : ∀ i ∈ B, 1 - 2 * x ≤ μ i ^ 4 := by
    intro i hi
    have h1 := (hbig i hi).1
    have h2 : μ i ^ 4 = (μ i ^ 2) ^ 2 := by ring
    rw [h2]
    have h3 : (1 - x) ^ 2 ≤ (μ i ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith [sq_nonneg x]
  calc 2 * (r : ℝ) - 4 * r * x = 2 * (r : ℝ) * (1 - 2 * x) := by ring
    _ ≤ (B.card : ℝ) * (1 - 2 * x) := by
        apply mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = ∑ i ∈ B, (1 - 2 * x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ B, μ i ^ 4 := Finset.sum_le_sum hfour
    _ ≤ ∑ i, μ i ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by positivity)

/-! ### The residual graph `G - U` as a graph on a subtype -/

section Residual

variable {V : Type*} (G : SimpleGraph V) (S : Finset V)

/-- The graph induced by `G` on the vertex set `S`, as a graph on the subtype. -/
abbrev resGraph : SimpleGraph {v // v ∈ S} := G.comap Subtype.val

lemma exists_sym2_lift {S : Finset V} (e₀ : Sym2 V) (h : ∀ v ∈ e₀, v ∈ S) :
    ∃ e : Sym2 {v // v ∈ S}, Sym2.map Subtype.val e = e₀ := by
  induction e₀ using Sym2.ind with
  | _ a b =>
    exact ⟨s(⟨a, h a (Sym2.mem_mk_left a b)⟩, ⟨b, h b (Sym2.mem_mk_right a b)⟩), rfl⟩

/-- The perfect matchings of `G` inside `S` are perfect matchings of the residual graph. -/
lemma card_perfFam_le_resGraph [Fintype {v // v ∈ S}] :
    (perfFam G S).card ≤ (perfFam (resGraph G S) Finset.univ).card := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : {v // v ∈ S} → V)) :=
    Sym2.map.injective Subtype.val_injective
  refine Finset.card_le_card_of_injOn
    (fun M => M.preimage (Sym2.map Subtype.val) hinj.injOn) ?_ ?_
  · intro M hM
    rw [Finset.mem_coe, mem_perfFam] at hM
    obtain ⟨hM, hcov⟩ := hM
    rw [mem_matchFam] at hM
    rw [Finset.mem_coe, mem_perfFam, mem_matchFam]
    refine ⟨⟨fun e he => ⟨?_, fun v _ => Finset.mem_univ v⟩, ?_⟩, ?_⟩
    · rw [Finset.mem_preimage] at he
      have := (hM.1 _ he).1
      rw [SimpleGraph.edgeSet_comap]
      exact this
    · intro e he f hf hef v hv hv'
      rw [Finset.mem_preimage] at he hf
      exact hM.2 _ he _ hf (fun h => hef (hinj h)) v.1 (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
        (Sym2.mem_map.mpr ⟨v, hv', rfl⟩)
    · apply Finset.eq_univ_of_forall
      intro x
      have hx : x.1 ∈ cover M := by rw [hcov]; exact x.2
      obtain ⟨e₀, he₀, hxe⟩ := mem_cover.mp hx
      obtain ⟨e, rfl⟩ := exists_sym2_lift e₀ (hM.1 e₀ he₀).2
      refine mem_cover.mpr ⟨e, Finset.mem_preimage.mpr he₀, ?_⟩
      obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxe
      rwa [← Subtype.ext hyx]
  · intro M hM M' hM' hMM'
    rw [Finset.mem_coe, mem_perfFam, mem_matchFam] at hM hM'
    have key : ∀ N N' : Finset (Sym2 V), (∀ e ∈ N, ∀ v ∈ e, v ∈ S) →
        N.preimage (Sym2.map Subtype.val) hinj.injOn
          = N'.preimage (Sym2.map Subtype.val) hinj.injOn → N ⊆ N' := by
      intro N N' hN hNN' e₀ he₀
      obtain ⟨e, rfl⟩ := exists_sym2_lift e₀ (hN e₀ he₀)
      have : e ∈ N.preimage (Sym2.map Subtype.val) hinj.injOn := Finset.mem_preimage.mpr he₀
      rw [hNN'] at this
      exact Finset.mem_preimage.mp this
    exact Finset.Subset.antisymm (key M M' (fun e he => (hM.1.1 e he).2) hMM')
      (key M' M (fun e he => (hM'.1.1 e he).2) hMM'.symm)

variable [Fintype V] [DecidableRel G.Adj] [Fintype {v // v ∈ S}]
  [DecidableRel (resGraph G S).Adj]

lemma resGraph_degree (x : {v // v ∈ S}) :
    (resGraph G S).degree x = (S.filter fun v => G.Adj x.1 v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext v
  simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
    Finset.mem_filter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨⟨v, hv⟩, hadj, rfl⟩

lemma resGraph_degree_le (x : {v // v ∈ S}) : (resGraph G S).degree x ≤ G.degree x.1 := by
  rw [resGraph_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro v hv
  rw [SimpleGraph.mem_neighborFinset]
  exact (Finset.mem_filter.mp hv).2

lemma degree_le_resGraph_degree_add (x : {v // v ∈ S}) :
    G.degree x.1 ≤ (resGraph G S).degree x + (Fintype.card V - S.card) := by
  rw [resGraph_degree, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_compl]
  calc (G.neighborFinset x.1).card
      ≤ ((S.filter fun v => G.Adj x.1 v) ∪ Sᶜ).card := by
        apply Finset.card_le_card
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
        by_cases hvS : v ∈ S
        · exact Or.inl ⟨hvS, hv⟩
        · exact Or.inr hvS
    _ ≤ _ := Finset.card_union_le _ _

variable [DecidableEq V] [DecidableEq {v // v ∈ S}]

lemma resGraph_adjMatrix_apply (x y : {v // v ∈ S}) :
    (resGraph G S).adjMatrix ℝ x y = G.adjMatrix ℝ x.1 y.1 := by
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj]

lemma adjMatrix_pow_nonneg (n : ℕ) (u v : V) : 0 ≤ (G.adjMatrix ℝ ^ n) u v := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact Nat.cast_nonneg _

lemma resGraph_adjMatrix_pow_le (n : ℕ) (x y : {v // v ∈ S}) :
    ((resGraph G S).adjMatrix ℝ ^ n) x y ≤ (G.adjMatrix ℝ ^ n) x.1 y.1 := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
    exact le_refl _
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ z, ((resGraph G S).adjMatrix ℝ ^ n) x z * (resGraph G S).adjMatrix ℝ z y
        ≤ ∑ z : {v // v ∈ S}, (G.adjMatrix ℝ ^ n) x.1 z.1 * G.adjMatrix ℝ z.1 y.1 := by
          apply Finset.sum_le_sum
          intro z _
          rw [resGraph_adjMatrix_apply]
          apply mul_le_mul_of_nonneg_right (ih x z)
          rw [SimpleGraph.adjMatrix_apply]
          split_ifs <;> norm_num
      _ = ∑ v ∈ S, (G.adjMatrix ℝ ^ n) x.1 v * G.adjMatrix ℝ v y.1 :=
          (Finset.sum_subtype S (fun _ => Iff.rfl)
            (fun v => (G.adjMatrix ℝ ^ n) x.1 v * G.adjMatrix ℝ v y.1)).symm
      _ ≤ ∑ v, (G.adjMatrix ℝ ^ n) x.1 v * G.adjMatrix ℝ v y.1 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro v _ _
          apply mul_nonneg (adjMatrix_pow_nonneg G n _ _)
          rw [SimpleGraph.adjMatrix_apply]
          split_ifs <;> norm_num

/-- Closed walks of the residual graph are closed walks of `G`. -/
lemma trace_resGraph_pow_le (n : ℕ) :
    Matrix.trace ((resGraph G S).adjMatrix ℝ ^ n) ≤ Matrix.trace (G.adjMatrix ℝ ^ n) := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply]
  calc ∑ x, ((resGraph G S).adjMatrix ℝ ^ n) x x
      ≤ ∑ x : {v // v ∈ S}, (G.adjMatrix ℝ ^ n) x.1 x.1 :=
        Finset.sum_le_sum fun x _ => resGraph_adjMatrix_pow_le G S n x x
    _ = ∑ v ∈ S, (G.adjMatrix ℝ ^ n) v v :=
        (Finset.sum_subtype S (fun _ => Iff.rfl) (fun v => (G.adjMatrix ℝ ^ n) v v)).symm
    _ ≤ ∑ v, (G.adjMatrix ℝ ^ n) v v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => adjMatrix_pow_nonneg G n v v)

end Residual

/-- The trace of the square of the adjacency matrix is the sum of the degrees. -/
lemma trace_adjMatrix_sq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    Matrix.trace (H.adjMatrix ℝ ^ 2) = ∑ v, (H.degree v : ℝ) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply, pow_two, SimpleGraph.adjMatrix_mul_self_apply_self]

/-! ### The permanent gap of the residual graph is bounded -/

lemma logFactDiv_le_succ (m : ℕ) : logFactDiv m ≤ logFactDiv (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [logFactDiv]
  · unfold logFactDiv
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_div_iff₀ hm' (by positivity), log_factorial_succ]
    have h : Real.log (m.factorial : ℝ) ≤ m * Real.log ((m : ℝ) + 1) := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      calc (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
        _ ≤ ((m : ℝ) + 1) ^ m := by gcongr; linarith
    push_cast
    nlinarith

lemma logFactDiv_mono : Monotone logFactDiv := monotone_nat_of_le_succ logFactDiv_le_succ

/-- `log (d!) / d ≥ log d - 1`. -/
lemma log_sub_one_le_logFactDiv {d : ℕ} (hd : 1 ≤ d) : Real.log d - 1 ≤ logFactDiv d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Real.pow_div_factorial_le_exp (x := (d : ℝ)) hd'.le d
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at h2
  unfold logFactDiv
  rw [le_div_iff₀ hd']
  have h3 : (Real.log d - 1) * d = d * Real.log d - d := by ring
  rw [h3]
  linarith

/-- If the residual graph has at least `c Z / (2dr)^{2L}` perfect matchings (`p` of them), then
its permanent gap is at most a constant. -/
lemma gapB0_le {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d r L : ℕ} {c p : ℝ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hc : 0 < c)
    (hcard : Fintype.card W + 2 * L = 2 * d * r)
    (hdeg : ∀ v, H.degree v ≤ d)
    (hp : c * normZ d r L ≤ ((2 * d * r : ℕ) : ℝ) ^ (2 * L) * p)
    (hperm : p ^ 2 ≤ ((suppPerms H).card : ℝ)) :
    gapB0 H (suppPerms H) ≤ 2 * L + 4 * L * Real.log (2 * r) - 2 * Real.log c := by
  have hZ := normZ_pos (d := d) (by omega) r L
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN0 : 0 < 2 * d * r := by positivity
  have hN : (0 : ℝ) < ((2 * d * r : ℕ) : ℝ) ^ (2 * L) := pow_pos (Nat.cast_pos.mpr hN0) _
  have hp0 : 0 < p := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hc hZ) hp) hN.le
  have h1 : ∑ v, logFactDiv (H.degree v) ≤ (Fintype.card W : ℝ) * logFactDiv d := by
    calc ∑ v, logFactDiv (H.degree v) ≤ ∑ _v : W, logFactDiv d :=
          Finset.sum_le_sum fun v _ => logFactDiv_mono (hdeg v)
      _ = (Fintype.card W : ℝ) * logFactDiv d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : 2 * Real.log p ≤ Real.log ((suppPerms H).card : ℝ) := by
    have h := Real.log_le_log (by positivity) hperm
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have h3 : Real.log c + Real.log (normZ d r L)
      ≤ ((2 * L : ℕ) : ℝ) * Real.log ((2 * d * r : ℕ) : ℝ) + Real.log p := by
    have h := Real.log_le_log (mul_pos hc hZ) hp
    rwa [Real.log_mul hc.ne' hZ.ne', Real.log_mul hN.ne' hp0.ne', Real.log_pow] at h
  have h4 : Real.log (normZ d r L) = r * Real.log (d.factorial : ℝ) + L * Real.log d := by
    unfold normZ
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h5 : Real.log ((2 * d * r : ℕ) : ℝ) = Real.log (2 * r) + Real.log d := by
    push_cast
    rw [show (2 : ℝ) * d * r = (2 * r) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have h6 := log_sub_one_le_logFactDiv hd
  have h7 := mul_logFactDiv d
  have h8 : (Fintype.card W : ℝ) = 2 * d * r - 2 * L := by
    have h : ((Fintype.card W + 2 * L : ℕ) : ℝ) = ((2 * d * r : ℕ) : ℝ) := by rw [hcard]
    push_cast at h
    linarith
  have h9 : (Fintype.card W : ℝ) * logFactDiv d
      = 2 * r * Real.log (d.factorial : ℝ) - 2 * L * logFactDiv d := by
    rw [h8, ← h7]
    ring
  have h10 : (L : ℝ) * (Real.log d - 1) ≤ L * logFactDiv d :=
    mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg L)
  unfold gapB0
  rw [h4, h5] at h3
  push_cast at h3
  nlinarith

/-! ### Lemma 6.5, spectral half, from the two spectral tests -/

/-- The spectral half of Lemma 6.5 from `CoarseSpectralTest`, `FineSpectralTest` and
`PermGePerfSq`: average over the vacancy sets, bound the permanent gap of the residual graph,
count the eigenvalues near one, compare closed walks of length four. -/
theorem fourthTrace_of (hC : CoarseSpectralTest) (hF : FineSpectralTest) (hP : PermGePerfSq) :
    FourthTraceOfManyMatchings := by
  intro r L hr hL c hc
  obtain ⟨δ₀, M, dF, hδ₀, hfine⟩ := hF (2 * L) (2 * r)
    (2 * L + 4 * L * Real.log (2 * r) - 2 * Real.log c)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨δ, hδ, hδle, hδr4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ 1 / (4 * r) :=
    ⟨min δ₀ (1 / (4 * r)), lt_min hδ₀ (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hδr : 2 * (r : ℝ) * δ ≤ 1 / 2 := by
    calc 2 * (r : ℝ) * δ ≤ 2 * r * (1 / (4 * r)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  have hδ1 : δ ≤ 1 / 4 := by
    have h1 : (1 : ℝ) / (4 * r) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  obtain ⟨dC, hcoarse⟩ := hC (2 * L) (2 * r)
    (2 * L + 4 * L * Real.log (2 * r) - 2 * Real.log c) (δ ^ 2 / 4) (by positivity)
  refine ⟨4 * r * M,
    max (max dF dC) (max (max (16 * L * r + 8 * L) (Nat.ceil (2 * M))) (max L 1)), ?_⟩
  intro V _ _ G _ d hd hreg hV hmany
  simp only [max_le_iff] at hd
  obtain ⟨⟨hdF, hdC⟩, ⟨hds, hdM⟩, hdL, hd1⟩ := hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hZ := normZ_pos (d := d) (by omega) r L
  -- the vacancy set
  have hLN : L ≤ d * r := le_trans hdL (Nat.le_mul_of_pos_right d hr)
  have hsum := matchCount_eq_sum_vacancy G (N := d * r) (L := L) (by rw [hV]; ring) hLN
  have hPcard : ((Finset.univ : Finset V).powersetCard (2 * L)).card
      = (2 * d * r).choose (2 * L) := by
    rw [Finset.card_powersetCard, Finset.card_univ, hV]
  have h2L : 2 * L ≤ 2 * d * r := by
    have : 2 * d * r = 2 * (d * r) := by ring
    omega
  have hPne : ((Finset.univ : Finset V).powersetCard (2 * L)).Nonempty := by
    rw [← Finset.card_pos, hPcard]
    exact Nat.choose_pos h2L
  obtain ⟨U, hU, hUp⟩ : ∃ U ∈ (Finset.univ : Finset V).powersetCard (2 * L),
      c * normZ d r L
        ≤ ((2 * d * r : ℕ) : ℝ) ^ (2 * L) * ((perfFam G (Finset.univ \ U)).card : ℝ) := by
    apply Finset.exists_le_of_sum_le hPne
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hm : (matchCount G (d * r - L) : ℝ)
        = ∑ U ∈ (Finset.univ : Finset V).powersetCard (2 * L),
            ((perfFam G (Finset.univ \ U)).card : ℝ) := by
      rw [hsum]
      push_cast
      rfl
    rw [← hm]
    have hch : (((Finset.univ : Finset V).powersetCard (2 * L)).card : ℝ)
        ≤ ((2 * d * r : ℕ) : ℝ) ^ (2 * L) := by
      rw [hPcard]
      exact_mod_cast Nat.choose_le_pow _ _
    have hcZ : 0 ≤ c * normZ d r L := (mul_pos hc hZ).le
    calc (((Finset.univ : Finset V).powersetCard (2 * L)).card : ℝ) * (c * normZ d r L)
        ≤ ((2 * d * r : ℕ) : ℝ) ^ (2 * L) * (c * normZ d r L) :=
          mul_le_mul_of_nonneg_right hch hcZ
      _ ≤ ((2 * d * r : ℕ) : ℝ) ^ (2 * L) * (matchCount G (d * r - L) : ℝ) :=
          mul_le_mul_of_nonneg_left hmany (by positivity)
  have hScard : (Finset.univ \ U).card + 2 * L = 2 * d * r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hV,
      (Finset.mem_powersetCard.mp hU).2]
    omega
  -- fix one `Fintype` instance on the vertex type of the residual graph
  have instW : Fintype {v // v ∈ Finset.univ \ U} := inferInstance
  have hWcard : Fintype.card {v // v ∈ Finset.univ \ U} = (Finset.univ \ U).card :=
    Fintype.card_coe (Finset.univ \ U)
  -- the residual graph
  have hdegle : ∀ x, (resGraph G (Finset.univ \ U)).degree x ≤ d := fun x =>
    (resGraph_degree_le G _ x).trans (hreg x.1).le
  have hdegge : ∀ x, d ≤ (resGraph G (Finset.univ \ U)).degree x + 2 * L := fun x => by
    have h := degree_le_resGraph_degree_add G (Finset.univ \ U) x
    rw [hreg x.1, hV] at h
    omega
  have hperm : ((perfFam G (Finset.univ \ U)).card : ℝ) ^ 2
      ≤ ((suppPerms (resGraph G (Finset.univ \ U))).card : ℝ) := by
    have h1 := card_perfFam_le_resGraph G (Finset.univ \ U)
    have h2 := hP {v // v ∈ Finset.univ \ U} (resGraph G (Finset.univ \ U))
    calc ((perfFam G (Finset.univ \ U)).card : ℝ) ^ 2
        ≤ ((perfFam (resGraph G (Finset.univ \ U)) Finset.univ).card : ℝ) ^ 2 := by
          gcongr
      _ ≤ ((suppPerms (resGraph G (Finset.univ \ U))).card : ℝ) := by exact_mod_cast h2
  have hgap := gapB0_le (resGraph G (Finset.univ \ U)) hd1 hr hc
    (by rw [hWcard]; exact hScard) hdegle hUp hperm
  have hne : (suppPerms (resGraph G (Finset.univ \ U))).Nonempty := by
    rw [← Finset.card_pos]
    have hN0 : 0 < 2 * d * r := by positivity
    have hN : (0 : ℝ) < ((2 * d * r : ℕ) : ℝ) ^ (2 * L) := pow_pos (Nat.cast_pos.mpr hN0) _
    have hp0 : (0 : ℝ) < ((perfFam G (Finset.univ \ U)).card : ℝ) :=
      pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hc hZ) hUp) hN.le
    have : (0 : ℝ) < ((suppPerms (resGraph G (Finset.univ \ U))).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hperm
    exact_mod_cast this
  have hκ : Fintype.card {v // v ∈ Finset.univ \ U} ≤ 2 * r * d := by
    rw [hWcard]
    have : 2 * d * r = 2 * r * d := by ring
    omega
  have hdegs : ∀ v, d ≤ (resGraph G (Finset.univ \ U)).degree v + 2 * L
      ∧ (resGraph G (Finset.univ \ U)).degree v ≤ d := fun v => ⟨hdegge v, hdegle v⟩
  have hco := hcoarse {v // v ∈ Finset.univ \ U} (resGraph G (Finset.univ \ U)) d hdC hκ hdegs
    hne hgap
  have hfi := hfine {v // v ∈ Finset.univ \ U} (resGraph G (Finset.univ \ U)) d hdF hκ hdegs
    hne hgap
  -- the eigenvalues of the residual adjacency matrix, divided by `d`
  have hA : ((resGraph G (Finset.univ \ U)).adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact SimpleGraph.transpose_adjMatrix _
  have hpow : ∀ k : ℕ,
      Matrix.trace ((resGraph G (Finset.univ \ U)).adjMatrix ℝ ^ k) / (d : ℝ) ^ k
        = ∑ i, (hA.eigenvalues i / d) ^ k := by
    intro k
    rw [trace_pow_eq_sum_eigenvalues hA, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow]
  have hcoarse' : ∑ i, (hA.eigenvalues i / d) ^ 2 * (1 - (hA.eigenvalues i / d) ^ 2) ^ 2
      ≤ δ ^ 2 / 4 := by
    have h : ∑ i, (hA.eigenvalues i / d) ^ 2 * (1 - (hA.eigenvalues i / d) ^ 2) ^ 2
        = coarseDefect (resGraph G (Finset.univ \ U)) d := by
      unfold coarseDefect
      rw [hpow 2, hpow 4, hpow 6, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    exact hco
  have hfine' : ∀ i, 1 - δ ≤ |hA.eigenvalues i / d| → 1 - (hA.eigenvalues i / d) ^ 2 ≤ M / d := by
    intro i hi
    have hne0 : (⇑(hA.eigenvectorBasis i) : {v // v ∈ Finset.univ \ U} → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
    have hev := hA.mulVec_eigenvectorBasis i
    have hμd : hA.eigenvalues i = hA.eigenvalues i / d * d := by field_simp
    rw [hμd] at hev
    have h := hfi (hA.eigenvalues i / d) _ hne0 hev (by linarith)
    rw [le_div_iff₀ hd0]
    linarith
  have hsq : 2 * (r : ℝ) - (4 * L * r + 2 * L) / d ≤ ∑ i, (hA.eigenvalues i / d) ^ 2 := by
    rw [← hpow 2, trace_adjMatrix_sq]
    have h1 : (Fintype.card {v // v ∈ Finset.univ \ U} : ℝ) * ((d : ℝ) - 2 * L)
        ≤ ∑ v, ((resGraph G (Finset.univ \ U)).degree v : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro v _
      have h : ((d : ℕ) : ℝ) ≤ (((resGraph G (Finset.univ \ U)).degree v + 2 * L : ℕ) : ℝ) := by
        exact_mod_cast hdegge v
      push_cast at h
      linarith
    have h2 : (Fintype.card {v // v ∈ Finset.univ \ U} : ℝ) = 2 * d * r - 2 * L := by
      rw [hWcard]
      have h : (((Finset.univ \ U).card + 2 * L : ℕ) : ℝ) = ((2 * d * r : ℕ) : ℝ) := by
        rw [hScard]
      push_cast at h
      linarith
    rw [h2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h3 : (2 * (r : ℝ) - (4 * L * r + 2 * L) / d) * (d : ℝ) ^ 2
        = 2 * r * (d : ℝ) ^ 2 - (4 * L * r + 2 * L) * d := by
      field_simp
    rw [h3]
    nlinarith [sq_nonneg (L : ℝ)]
  have hs : (4 * (L : ℝ) * r + 2 * L) / d ≤ 1 / 4 := by
    rw [div_le_iff₀ hd0]
    have h : ((16 * L * r + 8 * L : ℕ) : ℝ) ≤ d := by exact_mod_cast hds
    push_cast at h
    linarith
  have hx : M / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd0]
    have h : 2 * M ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hdM)
    linarith
  have hmain := sum_pow_four_ge (fun i => hA.eigenvalues i / d) r hδ hδr hδ1
    (by linarith : 4 * (δ ^ 2 / 4) ≤ δ ^ 2) hx hs hcoarse' hfine' hsq
  rw [← hpow 4] at hmain
  have htr := trace_resGraph_pow_le G (Finset.univ \ U) 4
  rw [le_div_iff₀ (by positivity)] at hmain
  have h4 : (2 * (r : ℝ) - 4 * r * (M / d)) * (d : ℝ) ^ 4
      = 2 * r * (d : ℝ) ^ 4 - 4 * r * M * (d : ℝ) ^ 3 := by
    field_simp
  linarith

/-! ### Lemma 6.5 from its two halves -/

/-- Lemma 6.5 from `FourthTraceOfManyMatchings` and `PartitionOfFourthTrace`. -/
theorem partition_of (h4 : FourthTraceOfManyMatchings) (hR : PartitionOfFourthTrace) :
    PartitionOfManyMatchings := by
  intro r L hr hL c hc
  obtain ⟨C, d1, h1⟩ := h4 r L hr hL c hc
  obtain ⟨C', d2, h2⟩ := hR r hr C
  refine ⟨C', max d1 d2, ?_⟩
  intro V _ G _ d hd hreg hV hmany
  exact h2 V G d (le_of_max_le_right hd) hreg hV
    (h1 V G d (le_of_max_le_left hd) hreg hV hmany)

/-! ### The final deduction (proof of Theorem 6.1) -/

/-- Theorem 6.1 from Lemma 6.5, the clique case and the balanced count of Lemma 6.6, the
reassignment of Section 6.6, Lemma 6.7 and Lemma 6.8. -/
theorem fixedParameters_of_lemmas
    (hPart : PartitionOfManyMatchings) (hClique : CliqueLoss) (hRe : PartnerDegreeReassign)
    (hLoss : StrictLossAtPositiveDensity) (hFirst : FirstEditScale) (hBal : BalancedCount) :
    FixedParameters := by
  intro r L hr hL
  have hc0 : 0 < tcoef r L 0 := tcoef_zero_pos hr L
  obtain ⟨C1, d1, h1⟩ := hPart r L hr hL (tcoef r L 0 / 2) (by positivity)
  obtain ⟨d2, h2⟩ := hClique r L hr hL C1 (tcoef r L 0 / 4) (by positivity)
  obtain ⟨C2, d3, h3⟩ := hRe r hr C1
  obtain ⟨η, d4, hη, h4⟩ := hFirst r L hr hL C2
  obtain ⟨δ, d5, hδ, h5⟩ := hLoss r L hr hL C2 η hη
  obtain ⟨d6, h6⟩ := hBal r L hr hL (min (tcoef r L 0 / 4) (δ / 2))
    (lt_min (by positivity) (by positivity))
  refine ⟨max (max (max d1 d2) (max d3 d4)) (max (max d5 d6) 1), ?_⟩
  intro V _ G _ d hd hreg hV
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨hd1, hd2⟩, hd3, hd4⟩, ⟨hd5, hd6⟩, hd7⟩ := hd
  have hZ : 0 < normZ d r L := normZ_pos (by omega) r L
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : (matchCount (blockGraph d r) (d * r - L) : ℝ) < matchCount G (d * r - L) := by
    exact_mod_cast hlt
  have hb := h6 d hd6
  rw [abs_le] at hb
  have hε1 : min (tcoef r L 0 / 4) (δ / 2) ≤ tcoef r L 0 / 4 := min_le_left _ _
  have hε2 : min (tcoef r L 0 / 4) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hp1 := mul_le_mul_of_nonneg_right hε1 hZ.le
  have hp2 := mul_le_mul_of_nonneg_right hε2 hZ.le
  have hp3 := mul_pos hc0 hZ
  have hp4 := mul_pos hδ hZ
  -- the benchmark count is at least `(c₀ - ε) Z`
  have hmany : tcoef r L 0 / 2 * normZ d r L ≤ (matchCount G (d * r - L) : ℝ) := by
    nlinarith [hb.1]
  obtain ⟨τ, cls, hτ, hstr⟩ := h1 V G d hd1 hreg hV hmany
  by_cases hfix : ∃ i, τ i = i
  · -- a clique cell
    have h7 := h2 V G d hd2 hreg hV τ cls hτ hstr hfix
    nlinarith [hb.1]
  · rw [not_exists] at hfix
    obtain ⟨e, he, hpart⟩ := exists_pairing τ hτ hfix
    have hstr' := isCellStructure_comp G hτ hfix he hpart hstr
    obtain ⟨cls', hstr'', hdeg⟩ := h3 V G d hd3 hreg hV (e ∘ cls) hstr'
    by_cases hA : ((addedEdges G (modelGraph cls' partner)).card : ℝ) ≤ η * (d : ℝ)
    · exact absurd (h4 V G d hd4 hreg hV cls' hstr''.1 hA) (not_le.mpr hlt)
    · have h7 := h5 V G d hd5 hreg hV cls' hstr'' hdeg (le_of_lt (not_le.mp hA))
      nlinarith [hb.1]

/-! ### The balanced count from (D.11) -/

/-- The balanced count of Lemma 6.6 from `ResidualAsymptotic` (with `h = 0`, `T = ∅`, on the
vertex set of the benchmark) and `ModelCountBalanced`. -/
theorem balancedCount_of (hRes : ResidualAsymptotic) (hMod : ModelCountBalanced) :
    BalancedCount := by
  intro r L hr hL ε hε
  obtain ⟨C', d1, h1⟩ := hRes r L hr hL 0 0
  refine ⟨max (max d1 1) (Nat.ceil (C' / ε)), ?_⟩
  intro d hd
  simp only [max_le_iff] at hd
  obtain ⟨⟨hd1, hd0⟩, hdc⟩ := hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hZ := normZ_pos (d := d) (by omega) r L
  -- the labelling of the benchmark by pair and side
  have hsize : ∀ x, (classOf (fun p : Fin r × (Fin d ⊕ Fin d) => (p.1, p.2.isLeft)) x).card
      = d := by
    rintro ⟨i, b⟩
    cases b
    · have h : classOf (fun p : Fin r × (Fin d ⊕ Fin d) => (p.1, p.2.isLeft)) (i, false)
          = sideR i := by
        ext p
        rw [mem_classOf, mem_sideR]
        rcases p with ⟨j, x | y⟩ <;> simp
      rw [h, card_sideR]
    · have h : classOf (fun p : Fin r × (Fin d ⊕ Fin d) => (p.1, p.2.isLeft)) (i, true)
          = sideL i := by
        ext p
        rw [mem_classOf, mem_sideL]
        rcases p with ⟨j, x | y⟩ <;> simp
      rw [h, card_sideL]
  have hcells : CellSizes (fun p : Fin r × (Fin d ⊕ Fin d) => (p.1, p.2.isLeft)) d 0 := by
    intro x
    rw [hsize x]
    simp
  have hcharge : chargeSum (fun p : Fin r × (Fin d ⊕ Fin d) => (p.1, p.2.isLeft)) Finset.univ
      = 0 := by
    funext j
    simp [chargeSum, Finset.sum_apply, charge, Fintype.sum_prod_type]
  have h := h1 (Fin r × (Fin d ⊕ Fin d)) d hd1 (card_blockGraph_vertices d r) _ hcells ∅ (by simp)
  have hsd : ∀ inst : DecidableEq (Fin r × (Fin d ⊕ Fin d)),
      @SDiff.sdiff _ (@Finset.instSDiff _ inst) Finset.univ (∅ : Finset _) = Finset.univ :=
    fun inst => @Finset.sdiff_empty _ inst _
  rw [hsd, matchCountIn_univ, hMod r d _ _ hsize, hcharge] at h
  simp only [chargeSum, Finset.sum_empty, sub_zero, pow_zero, one_mul, Nat.sub_zero] at h
  have hCd : C' / (d : ℝ) ≤ ε := by
    rw [div_le_iff₀ hd']
    have h2 : C' / ε ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hdc)
    rw [div_le_iff₀ hε] at h2
    linarith
  have h3 : (matchCount (blockGraph d r) (d * r - L) : ℝ) - tcoef r L 0 * normZ d r L
      = ((matchCount (blockGraph d r) (d * r - L) : ℝ) / normZ d r L - tcoef r L 0)
        * normZ d r L := by
    field_simp
  rw [h3, abs_mul, abs_of_pos hZ]
  exact mul_le_mul_of_nonneg_right (h.trans hCd) hZ.le

/-! ### Theorem 6.1 -/

/-- **Theorem 6.1 (fixed parameters) from the lemmas of Section 6.**

`CoarseSpectralTest` (Lemma 6.3), `FineSpectralTest` (Lemma 6.4), `PermGePerfSq` and
`PartitionOfFourthTrace` (the two unproved halves of Lemma 6.5), `CliqueLoss` and
`BalancedCount` (Lemma 6.6), `PartnerDegreeReassign` (Section 6.6), `EditSeriesApprox` and
`EditSeriesStrictLoss` (the two halves of Lemma 6.7) and `FirstEditScale` (Lemma 6.8). -/
theorem fixedParameters_of
    (hCoarse : CoarseSpectralTest) (hFine : FineSpectralTest) (hPerm : PermGePerfSq)
    (hRound : PartitionOfFourthTrace) (hClique : CliqueLoss) (hBal : BalancedCount)
    (hRe : PartnerDegreeReassign) (hApprox : EditSeriesApprox) (hLoss : EditSeriesStrictLoss)
    (hFirst : FirstEditScale) : FixedParameters :=
  fixedParameters_of_lemmas (partition_of (fourthTrace_of hCoarse hFine hPerm) hRound) hClique
    hRe (strictLoss_of hApprox hLoss) hFirst hBal

/-- **Theorem 6.1 from the finest set of propositions**: Lemmas 6.3 and 6.4 are replaced by
their probabilistic cores and `RevealWindow`, and the balanced count is obtained from (D.11). -/
theorem fixedParameters_of_cores
    (hWin : RevealWindow) (hCol : RevealColumnBound) (hLab : RevealLabelBound)
    (hPerm : PermGePerfSq) (hRound : PartitionOfFourthTrace) (hClique : CliqueLoss)
    (hRes : ResidualAsymptotic) (hMod : ModelCountBalanced) (hRe : PartnerDegreeReassign)
    (hApprox : EditSeriesApprox) (hLoss : EditSeriesStrictLoss) (hFirst : FirstEditScale) :
    FixedParameters :=
  fixedParameters_of (coarseSpectralTest_of hWin hCol) (fineSpectralTest_of hWin hLab) hPerm
    hRound hClique (balancedCount_of hRes hMod) hRe hApprox hLoss hFirst

end Fixed

end UpperMatching
