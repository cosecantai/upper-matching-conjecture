import UpperMatching.Basic
import UpperMatching.Block
import UpperMatching.RealRoots
import UpperMatching.Perfect
import UpperMatching.Fourier

/-!
# Sections 4 and 5: shared definitions

The definitions used by the statements of Sections 4 and 5 of the article (Parts C and E of
`proof.md`), with their basic properties.

* `Inst`: a `d`-regular graph on `2 d r` vertices; `Inst.FG`, `Inst.FH` are the two matching
  polynomials over `ℝ`, and `Inst.N = d r`.
* `pmean`, `pvar`, `pprob`, `pchar`: mean, variance, point probabilities and characteristic
  function of the size law of a real polynomial at activity `x`.
* `Inst.deficit` (`D`), `Inst.relDeficit` (`δ`), `Inst.meanGap` (`Δ`), `Inst.fourierInt` (`I`),
  `Inst.IsSaddle`, and `Inst.C1 ε k x`, the inequality `I(x) ≤ ε δ(x) p_H(x, k)`.
* `Negl`, `PolyBdd`: "negligible" and "polynomially bounded" sequences (`proof.md`, line 404).
* The matching law at a real activity: `Inst.Z`, `Inst.expect`, `Inst.freeProb`,
  `Inst.freeDeg` (`c_v`), `Inst.commonFree` (`t_*`), `Inst.W`.
* `Inst.T` (triangles), `Inst.U` (three-edge paths with nonadjacent ends), `Inst.walk5`,
  `Inst.badEdges`, `Inst.b0`, `Inst.EditWithin`.
* `logDerivCoeff`, `Inst.ell`: coefficients of `z F'(z) / F(z)` as a formal power series.
* `Inst.mIn` (`min(k, N - k)`), `Inst.vac` (`N - k`), and `HoldsC1`: (C.1) along a sequence.

The style of Sections 4 and 5 is sequential: every statement that involves a little-oh, a
negligible or a polynomially bounded quantity is a statement about an arbitrary sequence
`ℕ → Inst` (so it applies to subsequences), and its conclusion holds for all large indices.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

/-! ### The size law of a real polynomial -/

/-- The mean `x P'(x) / P(x)` of the law with weights `[z^j]P · x^j`. -/
noncomputable def pmean (P : ℝ[X]) (x : ℝ) : ℝ := x * (derivative P).eval x / P.eval x

/-- The variance of the law with weights `[z^j]P · x^j`:
`x² P''(x)/P(x) + μ - μ²` with `μ = pmean P x`. -/
noncomputable def pvar (P : ℝ[X]) (x : ℝ) : ℝ :=
  x ^ 2 * (derivative (derivative P)).eval x / P.eval x + pmean P x - pmean P x ^ 2

/-- The probability `[z^j]P · x^j / P(x)` of the value `j`. -/
noncomputable def pprob (P : ℝ[X]) (x : ℝ) (j : ℕ) : ℝ := P.coeff j * x ^ j / P.eval x

/-- The characteristic function `P(x e^{it}) / P(x)`. -/
noncomputable def pchar (P : ℝ[X]) (x t : ℝ) : ℂ := circleValue P x t / ((P.eval x : ℝ) : ℂ)

lemma pmean_pow (P : ℝ[X]) (r : ℕ) {x : ℝ} (hP : P.eval x ≠ 0) :
    pmean (P ^ r) x = r * pmean P x := by
  unfold pmean
  rcases r with _ | n
  · simp
  · rw [derivative_pow]
    simp only [eval_mul, eval_pow, eval_C, Nat.add_one_sub_one]
    field_simp
    ring

/-- A polynomial with nonnegative coefficients is largest, on a circle about `0`, at the positive
point. -/
lemma norm_circleValue_le (P : ℝ[X]) (hP : ∀ j, 0 ≤ P.coeff j) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    ‖circleValue P x t‖ ≤ P.eval x := by
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree < P.natDegree + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  rw [circleValue, Polynomial.eval_eq_sum_range' hdeg, Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
  have hw : ‖(x : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = x := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hc : (algebraMap ℝ ℂ) (P.coeff j) = ((P.coeff j : ℝ) : ℂ) := rfl
  rw [Polynomial.coeff_map, hc, norm_mul, norm_pow, hw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hP j)]

lemma norm_pchar_le_one (P : ℝ[X]) (hP : ∀ j, 0 ≤ P.coeff j) {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < P.eval x) (t : ℝ) : ‖pchar P x t‖ ≤ 1 := by
  rw [pchar, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_one hpos]
  exact norm_circleValue_le P hP hx t

lemma continuous_pchar (P : ℝ[X]) (x : ℝ) : Continuous fun t : ℝ => pchar P x t := by
  unfold pchar
  exact (continuous_circleValue P x).div_const _

/-- The value at a real point of the matching polynomial of an induced subgraph. -/
lemma eval_map_matchPoly {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : ℝ) :
    ((matchPoly G S).map (algebraMap ℚ ℝ)).eval x = ∑ M ∈ matchFam G S, x ^ M.card := by
  simp [matchPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]

lemma eval_map_matchPoly_pos {V : Type*} (G : SimpleGraph V) (S : Finset V) {x : ℝ}
    (hx : 0 ≤ x) : 0 < ((matchPoly G S).map (algebraMap ℚ ℝ)).eval x := by
  rw [eval_map_matchPoly]
  have h1 : (1 : ℝ) ≤ ∑ M ∈ matchFam G S, x ^ M.card := by
    have := Finset.single_le_sum (f := fun M : Finset (Sym2 V) => x ^ M.card)
      (fun M _ => pow_nonneg hx _) (empty_mem_matchFam (G := G) S)
    simpa using this
  linarith

/-! ### Instances -/

/-- An instance of the problem: a `d`-regular graph on `2 d r` vertices.  The vertex type lives
in `Type`, as in the pinned statements of `Statement.lean`. -/
structure Inst where
  /-- the vertex type -/
  V : Type
  [fin : Fintype V]
  /-- the graph -/
  G : SimpleGraph V
  [dec : DecidableRel G.Adj]
  /-- the degree -/
  d : ℕ
  /-- the number of blocks of the benchmark -/
  r : ℕ
  hreg : G.IsRegularOfDegree d
  hV : Fintype.card V = 2 * d * r

attribute [instance] Inst.fin Inst.dec

namespace Inst

variable (Γ : Inst)

/-- `N = d r`, half the number of vertices: the largest possible matching size. -/
def N : ℕ := Γ.d * Γ.r

/-- The matching polynomial of `G` over `ℝ`. -/
noncomputable def FG : ℝ[X] := (matchPoly Γ.G Finset.univ).map (algebraMap ℚ ℝ)

/-- The matching polynomial `b^r` of the benchmark `r · K_{d,d}` over `ℝ`. -/
noncomputable def FH : ℝ[X] := (blockPoly Γ.d ^ Γ.r).map (algebraMap ℚ ℝ)

end Inst

/-- The matching polynomial of one block `K_{d,d}` over `ℝ`. -/
noncomputable def blockR (d : ℕ) : ℝ[X] := (blockPoly d).map (algebraMap ℚ ℝ)

namespace Inst

variable (Γ : Inst)

lemma FH_eq_pow : Γ.FH = blockR Γ.d ^ Γ.r := by
  rw [FH, blockR, Polynomial.map_pow]

lemma FH_eq_matchPoly :
    Γ.FH = (matchPoly (blockGraph Γ.d Γ.r) Finset.univ).map (algebraMap ℚ ℝ) := by
  rw [FH, matchPoly_blockGraph]

lemma FG_coeff (k : ℕ) : Γ.FG.coeff k = (matchCount Γ.G k : ℝ) := by
  rw [FG, Polynomial.coeff_map, matchPoly_coeff]
  simp

lemma FH_coeff (k : ℕ) : Γ.FH.coeff k = (matchCount (blockGraph Γ.d Γ.r) k : ℝ) := by
  rw [FH_eq_matchPoly, Polynomial.coeff_map, matchPoly_coeff]
  simp

lemma FG_coeff_nonneg (k : ℕ) : 0 ≤ Γ.FG.coeff k := by
  rw [FG_coeff]; exact Nat.cast_nonneg _

lemma FH_coeff_nonneg (k : ℕ) : 0 ≤ Γ.FH.coeff k := by
  rw [FH_coeff]; exact Nat.cast_nonneg _

lemma FG_eval (x : ℝ) : Γ.FG.eval x = ∑ M ∈ matchFam Γ.G Finset.univ, x ^ M.card :=
  eval_map_matchPoly _ _ _

lemma FG_eval_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Γ.FG.eval x :=
  eval_map_matchPoly_pos _ _ hx

lemma FH_eval_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Γ.FH.eval x := by
  rw [FH_eq_matchPoly]
  exact eval_map_matchPoly_pos _ _ hx

lemma blockR_eval_pos (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < (blockR d).eval x := by
  have h := eval_map_matchPoly_pos (blockGraph d 1) Finset.univ hx
  rwa [matchPoly_blockGraph, pow_one] at h

/-! ### Deficits and the Fourier quantities (`proof.md`, lines 259–284) -/

/-- The log deficit `D(x) = log (F_H(x) / F_G(x))`. -/
noncomputable def deficit (x : ℝ) : ℝ := Real.log (Γ.FH.eval x / Γ.FG.eval x)

/-- The relative deficit `δ(x) = 1 - F_G(x) / F_H(x) = 1 - e^{-D(x)}`. -/
noncomputable def relDeficit (x : ℝ) : ℝ := 1 - Γ.FG.eval x / Γ.FH.eval x

/-- The gap of the means `Δ(x) = μ_H(x) - μ_G(x) = x D'(x)`. -/
noncomputable def meanGap (x : ℝ) : ℝ := pmean Γ.FH x - pmean Γ.FG x

/-- `I(x) = (1 - δ(x)) ∫_{-π}^{π} |φ_H(x, t) - φ_G(x, t)| dt / (2π)`. -/
noncomputable def fourierInt (x : ℝ) : ℝ :=
  Γ.FG.eval x / Γ.FH.eval x *
    ((∫ t in (-π)..π, ‖pchar Γ.FH x t - pchar Γ.FG x t‖) / (2 * π))

/-- `x` is a saddle for the size `k`: `x > 0` and the mean size of the benchmark at activity `x`
is `k`.  (For `0 < k < N` such an `x` exists and is unique; when `N = 0` every `x > 0` is a
saddle for `k = 0`.) -/
def IsSaddle (k : ℕ) (x : ℝ) : Prop := 0 < x ∧ pmean Γ.FH x = k

/-- The inequality (C.1) with the explicit factor `ε`:
`I(x) ≤ ε · δ(x) · p_H(x, k)`.  With `ε = 1` this is the Fourier criterion. -/
def C1 (ε : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  Γ.fourierInt x ≤ ε * (Γ.relDeficit x * pprob Γ.FH x k)

lemma relDeficit_eq {x : ℝ} (hx : 0 ≤ x) : Γ.relDeficit x = 1 - Real.exp (-Γ.deficit x) := by
  have hG := Γ.FG_eval_pos hx
  have hH := Γ.FH_eval_pos hx
  rw [relDeficit, deficit, ← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos hH hG)), inv_div]

lemma exp_neg_deficit {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-Γ.deficit x) = Γ.FG.eval x / Γ.FH.eval x := by
  have := Γ.relDeficit_eq hx
  rw [relDeficit] at this
  linarith

/-- The Fourier criterion (`proof.md`, lines 273–277): the inequality (C.1) with factor `1` at a
positive activity gives `m_k(G) ≤ m_k(H)`. -/
theorem matchCount_le_of_C1 {k : ℕ} {x : ℝ} (hx : 0 < x) (h : Γ.C1 1 k x) :
    matchCount Γ.G k ≤ matchCount (blockGraph Γ.d Γ.r) k := by
  have hc := coeff_le_of_fourier Γ.FG Γ.FH hx (Γ.FG_eval_pos hx.le) (Γ.FH_eval_pos hx.le) k
    (by
      have h' := h
      simp only [C1, fourierInt, relDeficit, pprob, pchar, one_mul] at h'
      exact h')
  rw [FG_coeff, FH_coeff] at hc
  exact_mod_cast hc

/-- If the two matching polynomials coincide, (C.1) holds trivially: both sides are zero. -/
lemma C1_of_eq (h : Γ.FG = Γ.FH) (ε : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : Γ.C1 ε k x := by
  have hH := Γ.FH_eval_pos hx
  simp only [C1, fourierInt, relDeficit, h, sub_self, norm_zero,
    intervalIntegral.integral_zero, zero_div, mul_zero, div_self hH.ne', zero_mul, le_refl]

end Inst

/-! ### Negligible and polynomially bounded sequences (`proof.md`, line 404) -/

/-- `f` is negligible with respect to the parameter `m`: for every `A`, `|f n| · (m n)^A ≤ 1` for
all large `n`.  When `m → ∞` this says `f = o(m^{-A})` for every fixed `A`. -/
def Negl (f m : ℕ → ℝ) : Prop := ∀ A : ℕ, ∀ᶠ n in atTop, |f n| * m n ^ A ≤ 1

/-- `f` is polynomially bounded with respect to the parameter `m`: for some `A`,
`|f n| ≤ (m n)^A` for all large `n`.  When `m → ∞` this says `f = O(m^A)` for some fixed `A`. -/
def PolyBdd (f m : ℕ → ℝ) : Prop := ∃ A : ℕ, ∀ᶠ n in atTop, |f n| ≤ m n ^ A

lemma Negl.comp {f m : ℕ → ℝ} (h : Negl f m) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Negl (f ∘ φ) (m ∘ φ) := fun A => hφ.tendsto_atTop.eventually (h A)

lemma PolyBdd.comp {f m : ℕ → ℝ} (h : PolyBdd f m) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    PolyBdd (f ∘ φ) (m ∘ φ) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, hφ.tendsto_atTop.eventually hA⟩

lemma Negl.congr_param {f m m' : ℕ → ℝ} (h : Negl f m) (hm : ∀ᶠ n in atTop, m n = m' n) :
    Negl f m' := by
  intro A
  filter_upwards [h A, hm] with n h1 h2
  rwa [← h2]

lemma Negl.congr {f f' m : ℕ → ℝ} (h : Negl f m) (hf : ∀ᶠ n in atTop, f n = f' n) :
    Negl f' m := by
  intro A
  filter_upwards [h A, hf] with n h1 h2
  rwa [← h2]

/-- A sequence dominated by a constant multiple of a negligible sequence is negligible. -/
lemma Negl.of_le {f g m : ℕ → ℝ} (h : Negl f m) (hm : Tendsto m atTop atTop) (C : ℝ)
    (hg : ∀ᶠ n in atTop, |g n| ≤ C * |f n|) : Negl g m := by
  intro A
  filter_upwards [h (A + 1), hg, hm.eventually_ge_atTop (max C 1)] with n h1 h2 h3
  have hm1 : 1 ≤ m n := (le_max_right _ _).trans h3
  have hmC : C ≤ m n := (le_max_left _ _).trans h3
  have hmA : 0 ≤ m n ^ A := pow_nonneg (by linarith) _
  calc |g n| * m n ^ A ≤ (C * |f n|) * m n ^ A := mul_le_mul_of_nonneg_right h2 hmA
    _ = C * (|f n| * m n ^ A) := by ring
    _ ≤ m n * (|f n| * m n ^ A) :=
        mul_le_mul_of_nonneg_right hmC (mul_nonneg (abs_nonneg _) hmA)
    _ = |f n| * m n ^ (A + 1) := by ring
    _ ≤ 1 := h1

/-- A negligible sequence tends to zero. -/
lemma Negl.tendsto_zero {f m : ℕ → ℝ} (h : Negl f m) (hm : Tendsto m atTop atTop) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp hm)
  filter_upwards [h 1, hm.eventually_gt_atTop 0] with n h1 h2
  rw [pow_one] at h1
  simp only [Function.comp_apply]
  rw [← one_div, le_div_iff₀ h2]
  exact h1

namespace Inst

variable (Γ : Inst)

/-! ### The matching law at a real activity (`proof.md`, lines 357–360, 422–425) -/

/-- The partition function `∑_M y^{|M|}` of the graph `G - S`. -/
noncomputable def Z (y : ℝ) (S : Finset Γ.V) : ℝ := ∑ M ∈ matchFam Γ.G Sᶜ, y ^ M.card

/-- The expectation of `f(M)` for a random matching `M` of `G` with probability proportional to
`y^{|M|}`. -/
noncomputable def expect (y : ℝ) (f : Finset (Sym2 Γ.V) → ℝ) : ℝ :=
  (∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * f M) / ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card

/-- The probability that `v` is free (not covered) in a random matching of `G - S`; it is used
for `v ∉ S`. -/
noncomputable def freeProb (y : ℝ) (S : Finset Γ.V) (v : Γ.V) : ℝ :=
  Γ.Z y (insert v S) / Γ.Z y S

/-- `c_v(M)`: the number of neighbours of `v` not covered by `M`. -/
noncomputable def freeDeg (M : Finset (Sym2 Γ.V)) (v : Γ.V) : ℕ :=
  (Finset.univ.filter fun w => Γ.G.Adj v w ∧ w ∉ cover M).card

/-- `t_*(M; u, v)`: the number of common neighbours of `u` and `v` not covered by `M`. -/
noncomputable def commonFree (M : Finset (Sym2 Γ.V)) (u v : Γ.V) : ℕ :=
  (Finset.univ.filter fun w => Γ.G.Adj u w ∧ Γ.G.Adj v w ∧ w ∉ cover M).card

/-- `W_{uv} = ((a - b)² + t) / ((1 + a)(1 + b))` with `a = c_u`, `b = c_v`, `t = t_*`. -/
noncomputable def Wedge (M : Finset (Sym2 Γ.V)) (u v : Γ.V) : ℝ :=
  (((Γ.freeDeg M u : ℝ) - Γ.freeDeg M v) ^ 2 + Γ.commonFree M u v) /
    ((1 + Γ.freeDeg M u) * (1 + Γ.freeDeg M v))

/-- `W(M) = ∑_{uv ∈ M} W_{uv}`.  The sum runs over ordered pairs, each edge of `M` occurs
twice, and `W_{uv} = W_{vu}`. -/
noncomputable def W (M : Finset (Sym2 Γ.V)) : ℝ :=
  (∑ u : Γ.V, ∑ v : Γ.V, if s(u, v) ∈ M then Γ.Wedge M u v else 0) / 2

lemma Z_empty (y : ℝ) : Γ.Z y ∅ = Γ.FG.eval y := by
  rw [Z, FG_eval, Finset.compl_empty]

lemma Z_eq_eval (y : ℝ) (S : Finset Γ.V) :
    Γ.Z y S = ((matchPoly Γ.G Sᶜ).map (algebraMap ℚ ℝ)).eval y :=
  (eval_map_matchPoly _ _ _).symm

lemma Z_pos {y : ℝ} (hy : 0 ≤ y) (S : Finset Γ.V) : 0 < Γ.Z y S := by
  rw [Z_eq_eval]; exact eval_map_matchPoly_pos _ _ hy

lemma Wedge_comm (M : Finset (Sym2 Γ.V)) (u v : Γ.V) : Γ.Wedge M u v = Γ.Wedge M v u := by
  have ht : Γ.commonFree M u v = Γ.commonFree M v u := by
    unfold commonFree
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  unfold Wedge
  rw [ht]
  ring

/-! ### Local defects (`proof.md`, lines 329, 432, 456) -/

/-- `T`: the number of triangles of `G` (unordered). -/
noncomputable def T : ℕ := Set.ncard {t : Finset Γ.V | Γ.G.IsNClique 3 t}

/-- `U`: the number of ordered quadruples `(v₀, v₁, v₂, v₃)` of four distinct vertices with
`v₀ ∼ v₁ ∼ v₂ ∼ v₃` and `v₀ ≁ v₃` (each such path is counted in both directions). -/
noncomputable def U : ℕ :=
  Set.ncard {p : Γ.V × Γ.V × Γ.V × Γ.V |
    Γ.G.Adj p.1 p.2.1 ∧ Γ.G.Adj p.2.1 p.2.2.1 ∧ Γ.G.Adj p.2.2.1 p.2.2.2 ∧
      ¬ Γ.G.Adj p.1 p.2.2.2 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.1 ≠ p.2.2.2}

/-- The number of walks with five edges from `u` to `v`; it is `d⁵ (P⁵)_{uv}` for `P` the
adjacency matrix divided by `d`. -/
noncomputable def walk5 (u v : Γ.V) : ℕ :=
  Set.ncard {p : Γ.V × Γ.V × Γ.V × Γ.V |
    Γ.G.Adj u p.1 ∧ Γ.G.Adj p.1 p.2.1 ∧ Γ.G.Adj p.2.1 p.2.2.1 ∧ Γ.G.Adj p.2.2.1 p.2.2.2 ∧
      Γ.G.Adj p.2.2.2 v}

/-- The bad edges: the edges `uv` with `d (P⁵)_{uv} < 1 - 1/40`, that is with fewer than
`(39/40) d⁴` walks with five edges between the ends.  (The walk count is symmetric in `u, v`.) -/
def badEdges : Set (Sym2 Γ.V) :=
  {e | ∃ u v, e = s(u, v) ∧ Γ.G.Adj u v ∧ 40 * Γ.walk5 u v < 39 * Γ.d ^ 4}

/-- `b₀`: the number of bad edges. -/
noncomputable def b0 : ℕ := Γ.badEdges.ncard

/-- The benchmark can be labelled on the vertices of `G` with at most `a` edges of `G` outside
it.  (Both graphs are `d`-regular on the same vertices, so the number of edges of the labelled
benchmark outside `G` is the same.) -/
def EditWithin (a : ℕ) : Prop :=
  ∃ H' : SimpleGraph Γ.V, Nonempty (H' ≃g blockGraph Γ.d Γ.r) ∧
    (Γ.G.edgeSet \ H'.edgeSet).ncard ≤ a

end Inst

/-! ### Formal logarithmic derivatives (`proof.md`, lines 336–351) -/

/-- The coefficient of `z^j` in the formal power series `z F'(z) / F(z)`; for `F(0) = 1` it is
`j [z^j] log F(z)`. -/
noncomputable def logDerivCoeff (F : ℚ[X]) (j : ℕ) : ℚ :=
  PowerSeries.coeff j
    (((X * derivative F : ℚ[X]) : PowerSeries ℚ) * ((F : ℚ[X]) : PowerSeries ℚ)⁻¹)

/-- `j [z^j] D(z)` for the formal series `D = log F_H - log F_G`. -/
noncomputable def Inst.ell (Γ : Inst) (j : ℕ) : ℚ :=
  logDerivCoeff (blockPoly Γ.d ^ Γ.r) j - logDerivCoeff (matchPoly Γ.G Finset.univ) j

/-! ### Sequences of instances -/

/-- `m = min(k, N - k)` as a real number. -/
def Inst.mIn (Γ : Inst) (k : ℕ) : ℝ := ((min k (Γ.N - k) : ℕ) : ℝ)

/-- The vacancy count `N - k` as a real number. -/
def Inst.vac (Γ : Inst) (k : ℕ) : ℝ := ((Γ.N - k : ℕ) : ℝ)

/-- "(C.1) holds along the sequence": for every `ε > 0` the inequality
`I(x) ≤ ε δ(x) p_H(x, k)` holds for all large indices. -/
def HoldsC1 (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (S n).C1 ε (k n) (x n)

lemma HoldsC1.comp {S : ℕ → Inst} {k : ℕ → ℕ} {x : ℕ → ℝ} (h : HoldsC1 S k x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : HoldsC1 (S ∘ φ) (k ∘ φ) (x ∘ φ) :=
  fun ε hε => hφ.tendsto_atTop.eventually (h ε hε)

end UpperMatching
