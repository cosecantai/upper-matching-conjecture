import UpperMatching.Fixed.Defs

/-!
# Section 5 (fixed `r`, fixed `L`, `d → ∞`): the statements of the lemmas

One proposition per lemma of Section 5 of the paper (Lemmas 5.2–5.11), in the style of
`FixedParameters` in `UpperMatching/Statement.lean`.  No proposition is proved here.
`UpperMatching/Fixed/Assembly.lean` proves `FixedParameters` from the propositions marked
**(assembly)**; those marked **(import)** are used inside the proofs of other propositions and
are meant to be imported from the file that proves them.

## Conventions

* Every statement has explicit quantifiers: the fixed parameters and the constants of the
  hypotheses come first, then `∃` the constants of the conclusion and a threshold `d₀`, then
  `∀ d ≥ d₀` and the graph.  `C` always bounds the hypotheses, the existential constants depend
  only on what is quantified before them.
* `k = d * r - L` (truncated subtraction; every threshold `d₀` may be taken with `d₀ r > L`), and
  `Z = normZ d r L = (d!)^r d^L`.
* The hypotheses `0 < r`, `0 < L` are kept everywhere they are available in `FixedParameters`.
* Sections 5.1–5.3 are stated for a graph `H` on a finite type `W` (the residual graph
  `G - U`), its adjacency matrix being the symmetric zero-one matrix `A` of the paper; rows and
  columns are both indexed by `W`.  Lemma 5.2 is stated for an arbitrary nonempty family `Ω` of
  supported permutations (Lemma 5.4 needs it for a subfamily), Lemmas 5.3 and 5.4 for the family
  of all supported permutations (all that Lemma 5.5 needs).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

/-! ## Section 5.1: the random reveal (Lemma 5.2) -/

/-- **Lemma 5.2(i), the identity**.
`B_0(Ω) = ∫_0^1 J(p) dp / p` for every nonempty family `Ω` of supported permutations.
`J(p) / p` is a polynomial in `p` (the term `R = ∅` of `J` vanishes), so the integral is a finite
sum.  **(import)**: used in the proofs of `RevealWindow` and `MarginalBound`. -/
def RevealIdentity : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (Ω : Finset (Equiv.Perm W)), Ω.Nonempty → Ω ⊆ suppPerms H →
      gapB0 H Ω = ∫ p in (0 : ℝ)..1, revealJ H Ω p / p

/-- **Lemma 5.2(i), the form used in Lemmas 5.3 and 5.4**.  If `J(p) ≥ m` for all
`p ∈ [a, b] ⊆ (0, 1]` then `B_0(Ω) ≥ m log(b/a)`.  It follows from `RevealIdentity`,
`J ≥ 0` on `[0, 1]` (`RevealDivergenceBounds`) and `∫_a^b dp/p = log(b/a)`; it contains no
integral.  **(import)**: used in the proofs of `CoarseSpectralTest` and `FineSpectralTest`
(`coarseSpectralTest_of`, `fineSpectralTest_of` in the assembly file). -/
def RevealWindow : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (Ω : Finset (Equiv.Perm W)), Ω.Nonempty → Ω ⊆ suppPerms H →
    ∀ a b m : ℝ, 0 < a → a ≤ b → b ≤ 1 →
      (∀ p : ℝ, a ≤ p → p ≤ b → m ≤ revealJ H Ω p) →
        m * Real.log (b / a) ≤ gapB0 H Ω

/-- **Lemma 5.2(ii), the two inequalities**.
For every `σ ∈ Ω` and every set `R` of retained rows,
`K ≥ ½ ∑_{i ∈ R, j ∈ σR} (Q_ij - U_ij)² / (Q_ij + U_ij) ≥ ½ ∑_{j ∈ σR} (1 - T_j)² / (1 + T_j)`;
ratios with zero denominator are zero (the convention of division in `ℝ`).  **(import)**: used in
the proofs of `RevealWindow`, `MarginalBound`, `LabelCost`, `RevealColumnBound`. -/
def RevealDivergenceBounds : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (Ω : Finset (Equiv.Perm W)), Ω ⊆ suppPerms H → ∀ σ ∈ Ω, ∀ R : Finset W,
      (1 / 2 : ℝ) * ∑ j ∈ R.image σ, (1 - revealT H σ R j) ^ 2 / (1 + revealT H σ R j)
        ≤ (1 / 2 : ℝ) * ∑ i ∈ R, ∑ j ∈ R.image σ,
            (revealQ Ω σ R i j - revealU H σ R i j) ^ 2
              / (revealQ Ω σ R i j + revealU H σ R i j)
      ∧ (1 / 2 : ℝ) * ∑ i ∈ R, ∑ j ∈ R.image σ,
            (revealQ Ω σ R i j - revealU H σ R i j) ^ 2
              / (revealQ Ω σ R i j + revealU H σ R i j)
        ≤ revealK H Ω σ R

/-- **Lemma 5.2(iii)**.
`∑_{i,j} (M_ij - P_ij)² / (M_ij + P_ij) ≤ 32 B_0(Ω)` once all degrees are at least an absolute
constant `m₀` (the paper: at least `4`).  **(import)**: used
in the proof of `RevealLabelBound`, for a subfamily of density at least one half. -/
def MarginalBound : Prop :=
  ∃ m₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (Ω : Finset (Equiv.Perm W)), Ω.Nonempty → Ω ⊆ suppPerms H → (∀ v, m₀ ≤ H.degree v) →
      ∑ i, ∑ j, (margM Ω i j - margP H i j) ^ 2 / (margM Ω i j + margP H i j)
        ≤ 32 * gapB0 H Ω

/-- **Lemma 5.2(iv), the label cost**.
For deterministic real column labels `f` with `|f_j| ≤ 1` and a retention probability
`0 < p < 1`: `𝔼|D| ≤ C₁ (√(J(p) 𝔼V) + J(p))` with an absolute constant `C₁`.  The labels are
real numbers and do not depend on `σ` or `R`.  **(import)**: used in the proof of
`RevealLabelBound`. -/
def LabelCost : Prop :=
  ∃ C₁ : ℝ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (Ω : Finset (Equiv.Perm W)), Ω.Nonempty → Ω ⊆ suppPerms H →
    ∀ f : W → ℝ, (∀ j, |f j| ≤ 1) → ∀ p : ℝ, 0 < p → p < 1 →
      revealE Ω p (fun σ R => |labelD H σ R f|)
        ≤ C₁ * (Real.sqrt (revealJ H Ω p * revealE Ω p (fun σ R => labelV H σ R f))
            + revealJ H Ω p)

/-! ## Sections 5.2 and 5.3: the two spectral tests (Lemmas 5.3, 5.4) -/

/-- **(5.12), the probabilistic core of Lemma 5.3(i)**, combined
with the linear algebra (`d⁻² ‖B - BᵗB/d‖_F² ≥ ∑_l s_l² (1 - s_l)²` for every
`σ`): `J(p) ≥ c (1 - p) ∑_l λ_l² (1 - λ_l²)² - C'/d`, uniformly for `p ∈ [p₀, 1/2]`.
The paper has an absolute `c`; here `c` may depend on `C, κ` (it must not depend on `p₀`).
A split point: with `RevealWindow` it gives `CoarseSpectralTest` (`coarseSpectralTest_of`).
Its proof uses `RevealDivergenceBounds` (second inequality) and moment bounds for sums of
independent centred indicators (the good event, the linearization (5.10)). -/
def RevealColumnBound : Prop :=
  ∀ C κ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ p₀ : ℝ, 0 < p₀ →
    ∃ (C' : ℝ) (d₀ : ℕ), ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj] (d : ℕ), d₀ ≤ d → Fintype.card W ≤ κ * d →
      (∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) → (suppPerms H).Nonempty →
      ∀ p : ℝ, p₀ ≤ p → p ≤ 1 / 2 →
        c * (1 - p) * coarseDefect H d - C' / (d : ℝ) ≤ revealJ H (suppPerms H) p

/-- **Lemma 5.3(ii)**.
Let `H` have at most `κ d` vertices, all degrees in `[d - C, d]`, and permanent gap
`B_0 = ∑_v log(d_v!)/d_v - log perm ≤ B`.  Then `∑_l λ_l² (1 - λ_l²)² ≤ ε` for the eigenvalues
`λ_l` of `A/d`, as soon as `d ≥ d₀(C, κ, B, ε)`.  The sum is written with traces
(`coarseDefect`); it is at most four times `∑_l s_l² (1 - s_l)²`, `s_l = |λ_l| ≤ 1`.
**(assembly)**.  Proved in the assembly file from `RevealWindow` and `RevealColumnBound`
(`coarseSpectralTest_of`). -/
def CoarseSpectralTest : Prop :=
  ∀ (C κ : ℕ) (B ε : ℝ), 0 < ε →
    ∃ d₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (d : ℕ), d₀ ≤ d → Fintype.card W ≤ κ * d →
      (∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) → (suppPerms H).Nonempty →
      gapB0 H (suppPerms H) ≤ B →
        coarseDefect H d ≤ ε

/-- **The probabilistic core of Lemma 5.4** ((5.13), (5.15)): if `A/d` has an
eigenvalue `μ` with `|μ| ≥ 1 - δ` and `d (1 - μ²) > M` then `J(p) ≥ c` for every
`p ∈ [p₀, 1/2]`.  Here `c` depends only on `C, κ, B` (the paper: an absolute constant) and
`δ, M, d₀` also on `p₀`.  The uniform version on `[p₀, 1/2]` stated here is what the explicit
estimates give (all `O_p` constants are bounded on `[p₀, 1/2]`).
A split point: with `RevealWindow` it gives `FineSpectralTest` (`fineSpectralTest_of`).
Its proof uses `MarginalBound` (for the subfamily of small slope) and `LabelCost`. -/
def RevealLabelBound : Prop :=
  ∀ (C κ : ℕ) (B : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ p₀ : ℝ, 0 < p₀ →
    ∃ (δ M : ℝ) (d₀ : ℕ), 0 < δ ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (d : ℕ),
        d₀ ≤ d → Fintype.card W ≤ κ * d →
        (∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) → (suppPerms H).Nonempty →
        gapB0 H (suppPerms H) ≤ B →
        ∀ (μ : ℝ) (f : W → ℝ), f ≠ 0 → (H.adjMatrix ℝ).mulVec f = (μ * (d : ℝ)) • f →
          1 - δ ≤ |μ| → M < (d : ℝ) * (1 - μ ^ 2) →
          ∀ p : ℝ, p₀ ≤ p → p ≤ 1 / 2 → c ≤ revealJ H (suppPerms H) p

/-- **Lemma 5.4**.
Under the hypotheses of Lemma 5.3 there are `δ > 0`, `M` and `d₀`, depending only on
`C, κ, B`, such that for `d ≥ d₀` every eigenvalue `μ d` of `A` (with a real eigenvector
`f ≠ 0`) with `|μ| ≥ 1 - δ` satisfies `d (1 - μ²) ≤ M`.  **(assembly)**.  Proved in the
assembly file from `RevealWindow` and `RevealLabelBound` (`fineSpectralTest_of`). -/
def FineSpectralTest : Prop :=
  ∀ (C κ : ℕ) (B : ℝ),
    ∃ (δ M : ℝ) (d₀ : ℕ), 0 < δ ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (d : ℕ),
        d₀ ≤ d → Fintype.card W ≤ κ * d →
        (∀ v, d ≤ H.degree v + C ∧ H.degree v ≤ d) → (suppPerms H).Nonempty →
        gapB0 H (suppPerms H) ≤ B →
        ∀ (μ : ℝ) (f : W → ℝ), f ≠ 0 → (H.adjMatrix ℝ).mulVec f = (μ * (d : ℝ)) • f →
          1 - δ ≤ |μ| → (d : ℝ) * (1 - μ ^ 2) ≤ M

/-! ## Section 5.4: from many matchings to a partition (Lemma 5.5) -/

/-- **Proposition 2.2, the first inequality of (2.1)**.
The supported permutations of the adjacency matrix are at least as many as the ordered pairs of
perfect matchings: superimpose the two matchings and orient the cycles.  **(assembly)**. -/
def PermGePerfSq : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    (perfFam H Finset.univ).card ^ 2 ≤ (suppPerms H).card

/-- **Lemma 5.5(i)**, the spectral half.
If `m_{dr-L}(G) ≥ c (d!)^r d^L` then `tr (A_G/d)⁴ ≥ 2r - C/d`, i.e. `G` has at least
`2 r d⁴ - C d³` closed walks of length four.  Proved in the assembly from `CoarseSpectralTest`,
`FineSpectralTest`, `PermGePerfSq`. -/
def FourthTraceOfManyMatchings : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ c : ℝ, 0 < c →
    ∃ (C : ℝ) (d₀ : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      c * normZ d r L ≤ (matchCount G (d * r - L) : ℝ) →
        2 * (r : ℝ) * (d : ℝ) ^ 4 - C * (d : ℝ) ^ 3 ≤ Matrix.trace (G.adjMatrix ℝ ^ 4)

/-- **Lemma 5.5(ii)**, the combinatorial half.
A `d`-regular graph on `2dr` vertices with at least `2 r d⁴ - C d³` closed walks of length four
has a partition into `2r` classes of sizes `d ± C'`, paired by an involution `τ` (fixed points
allowed: clique cells), with at most `C' d` edges outside the complete model.  **(assembly)**.
Self-contained (good and bad edges, common neighbourhoods). -/
def PartitionOfFourthTrace : Prop :=
  ∀ r : ℕ, 0 < r → ∀ C : ℝ,
    ∃ C' d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      2 * (r : ℝ) * (d : ℝ) ^ 4 - C * (d : ℝ) ^ 3 ≤ Matrix.trace (G.adjMatrix ℝ ^ 4) →
        ∃ (τ : Fin (2 * r) → Fin (2 * r)) (cls : V → Fin (2 * r)),
          Function.Involutive τ ∧ IsCellStructure G d C' cls τ

/-- **Lemma 5.5**, last statement.
If `m_{dr-L}(G) ≥ c (d!)^r d^L` then the vertices partition into `2r` classes of sizes `d ± C`,
paired by an involution possibly with fixed points, and at most `C d` edges of `G` do not join
paired classes.  Proved in the assembly from `FourthTraceOfManyMatchings` and
`PartitionOfFourthTrace`. -/
def PartitionOfManyMatchings : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ c : ℝ, 0 < c →
    ∃ C d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      c * normZ d r L ≤ (matchCount G (d * r - L) : ℝ) →
        ∃ (τ : Fin (2 * r) → Fin (2 * r)) (cls : V → Fin (2 * r)),
          Function.Involutive τ ∧ IsCellStructure G d C cls τ

/-! ## Section 5.5: residual counts (Lemmas 5.6–5.8) -/

/-- **Lemma 5.6, (5.22)**.
The exact signed expansion over the matchings `S` in the set `ℰ = E(G) Δ E(K)` of changed
edges, for any two graphs on the same vertices:
`m_k(G) = ∑_S (∏_{e ∈ S} ε_e) m_{k-|S|}(K - V(S))`.  Only the `S` with `|S| ≤ k` contribute
(with truncated subtraction the restriction is necessary).  **(import)**: used in the proofs of
`CliqueLoss`, `EditSeriesApprox`, `FirstEditScale`. -/
def EditExpansion : Prop :=
  ∀ (V : Type) [Fintype V] (G K : SimpleGraph V) (k : ℕ),
    (matchCount G k : ℤ)
      = ∑ S ∈ (editFam G K).filter (fun S => S.card ≤ k),
          editSign K S * (matchCountIn K (Finset.univ \ cover S) (k - S.card) : ℤ)

/-- **Lemma 5.7(i)**.
For the complete model on any partition into `2r` classes of sizes `d ± C` paired by an
involution (clique cells allowed), and any set `T` of `2h` vertices (the ends of a matching of
`h` edges), `m_{k-h}(K_0 - T) ≤ C₂^{h+1} d^{-h} Z`, uniformly in `h ≤ k`.  It is applied
with `T = V(S)`; the statement needs `|T| = 2h`, i.e. `S` a matching.  **(import)**:
used in the proofs of `CliqueLoss`, `EditSeriesApprox`, `FirstEditScale`. -/
def ResidualBound : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ C : ℕ,
    ∃ (C₂ : ℝ) (d₀ : ℕ), ∀ (V : Type) [Fintype V] (ι : Type) [Fintype ι] (d : ℕ),
      d₀ ≤ d → Fintype.card V = 2 * d * r → Fintype.card ι = 2 * r →
      ∀ (τ : ι → ι) (cls : V → ι), Function.Involutive τ → CellSizes cls d C →
      ∀ (h : ℕ) (T : Finset V), T.card = 2 * h → h ≤ d * r - L →
        (matchCountIn (modelGraph cls τ) (Finset.univ \ T) (d * r - L - h) : ℝ)
          ≤ C₂ ^ (h + 1) * ((d : ℝ)⁻¹) ^ h * normZ d r L

/-- **Lemma 5.8, clique cells**.
If the involution has a fixed point (a clique cell) then `m_{dr-L}(G) ≤ ε Z` for
`d ≥ d₀(r, L, C, ε)`.  **(assembly)**.  Its proof uses `EditExpansion` and the argument of
`ResidualBound` with the factor `(w-1)!!/√(w!) → 0` of the clique cell. -/
def CliqueLoss : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ (C : ℕ) (ε : ℝ), 0 < ε →
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      ∀ (τ : Fin (2 * r) → Fin (2 * r)) (cls : V → Fin (2 * r)),
        Function.Involutive τ → IsCellStructure G d C cls τ → (∃ i, τ i = i) →
          (matchCount G (d * r - L) : ℝ) ≤ ε * normZ d r L

/-- **Lemma 5.7(ii)**.
For a paired labelling with class sizes `d ± C` and a set `T` of `2h` vertices,
`d^h m_{k-h}(K_0 - T) / Z = ⟨T(z) z^{q(T) - b}⟩ + O_h(1/d)`, where `b` is the total charge of
all vertices and `q(T)` that of `T` (`= q(S)` when `T = V(S)` for a matching `S`).
**(import)**: used in the proofs of `EditSeriesApprox`, `FirstEditScale`; the assembly uses it
only through `balancedCount_of`. -/
def ResidualAsymptotic : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ C h : ℕ,
    ∃ (C' : ℝ) (d₀ : ℕ), ∀ (V : Type) [Fintype V] (d : ℕ),
      d₀ ≤ d → Fintype.card V = 2 * d * r →
      ∀ cls : V → Fin r × Bool, CellSizes cls d C →
      ∀ T : Finset V, T.card = 2 * h →
        |(d : ℝ) ^ h * (matchCountIn (modelGraph cls partner) (Finset.univ \ T)
              (d * r - L - h) : ℝ) / normZ d r L
            - tcoef r L (chargeSum cls Finset.univ - chargeSum cls T)| ≤ C' / (d : ℝ)

/-- **The complete model on a balanced paired labelling is the benchmark** (used in
the proofs of Lemma 5.7(iii) and Lemma 5.11: `K_0 ≅ H`).  If all `2r` classes have exactly `d`
vertices, the complete model has the matching counts of `r K_{d,d}`.  **(import)**: used in the
proof of `FirstEditScale`; the assembly uses it only through `balancedCount_of`. -/
def ModelCountBalanced : Prop :=
  ∀ (r d : ℕ) (V : Type) [Fintype V] (cls : V → Fin r × Bool),
    (∀ x, (classOf cls x).card = d) →
      ∀ k, matchCount (modelGraph cls partner) k = matchCount (blockGraph d r) k

/-- **Lemma 5.7(iii), the balanced count**: `m_{dr-L}(H) / Z → c_0 = ⟨T⟩`.
(Only the limit is used.)  **(assembly)**; it also follows
from `ResidualAsymptotic` and `ModelCountBalanced` (`balancedCount_of`). -/
def BalancedCount : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |(matchCount (blockGraph d r) (d * r - L) : ℝ) - tcoef r L 0 * normZ d r L|
        ≤ ε * normZ d r L

/-! ## Sections 5.6 and 5.7: changes on the scale of the degree (Lemmas 5.9, 5.10) -/

/-- **Lemma 5.9(ii), the reassignment**.
A paired cell structure with constant `C` can be changed, by moving `O(1)` vertices, into one
with constant `C'` in which every vertex has at least `γ d` neighbours in its partner class,
`γ = 1/(4r)`.  **(assembly)**.  Self-contained. -/
def PartnerDegreeReassign : Prop :=
  ∀ r : ℕ, 0 < r → ∀ C : ℕ,
    ∃ C' d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      ∀ cls : V → Fin r × Bool, IsCellStructure G d C cls partner →
        ∃ cls' : V → Fin r × Bool, IsCellStructure G d C' cls' partner ∧
          ∀ v, d ≤ 4 * r * partnerDeg G cls' v

/-- **Lemma 5.9(i)**, as two exact identities for a `d`-regular
graph on `2dr` vertices and any paired labelling:
`deg_{E_-}(v) + d = deg_{E_+}(v) + |partner class of v|` for every vertex, and
`|E_-| + r d² = |E_+| + ∑_j |X_j^+| |X_j^-|`.  With class sizes `d ± C` the second gives
`| |E_+| - |E_-| | ≤ r C²` (5.26).  **(import)**: used in the proofs of `EditSeriesApprox`,
`EditSeriesStrictLoss`, `FirstEditScale`. -/
def EditBalance : Prop :=
  ∀ (r : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
    ∀ cls : V → Fin r × Bool,
      (∀ v, ((missingEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card + d
          = ((addedEdges G (modelGraph cls partner)).filter fun e => v ∈ e).card
            + (classOf cls (partner (cls v))).card) ∧
      (missingEdges G (modelGraph cls partner)).card + r * d ^ 2
        = (addedEdges G (modelGraph cls partner)).card
          + ∑ j : Fin r, (classOf cls (j, true)).card * (classOf cls (j, false)).card

/-- **Lemma 5.10(i)**.
`m_k(G)/Z = ⟨T(z) z^{-b} W(z)⟩ + o(1)` for a paired cell structure; the main term is the finite
sum `editSeries` over all matchings in the set of changed edges.  **(assembly)**.  Its proof
uses `EditExpansion`, `ResidualBound`, `ResidualAsymptotic`, `EditBalance`. -/
def EditSeriesApprox : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ (C : ℕ) (ε : ℝ), 0 < ε →
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      ∀ cls : V → Fin r × Bool, IsCellStructure G d C cls partner →
        |(matchCount G (d * r - L) : ℝ) / normZ d r L - editSeries G cls d L| ≤ ε

/-- **Lemma 5.10(ii), the analytic half**.
For a paired cell structure in which every vertex has at least `d/(4r)` neighbours in its
partner class and with at least `η d` added edges, `⟨T(z) z^{-b} W(z)⟩ ≤ c_0 - δ` with
`δ = δ(r, L, C, η) > 0`.  **(assembly)**.  Its proof uses `EditBalance` and the torus integral
representation `tcoef r L w = ⟨T(z) z^{-w}⟩`, `T ≥ 0`. -/
def EditSeriesStrictLoss : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ (C : ℕ) (η : ℝ), 0 < η →
    ∃ (δ : ℝ) (d₀ : ℕ), 0 < δ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
        ∀ cls : V → Fin r × Bool, IsCellStructure G d C cls partner →
          (∀ v, d ≤ 4 * r * partnerDeg G cls v) →
          η * (d : ℝ) ≤ ((addedEdges G (modelGraph cls partner)).card : ℝ) →
            editSeries G cls d L ≤ tcoef r L 0 - δ

/-- **Lemma 5.10**, last statement: strict loss at positive edit density.
If `|E_+| ≥ η d` then `m_k(G) ≤ (c_0 - δ) Z`.  Proved in
the assembly from `EditSeriesApprox` and `EditSeriesStrictLoss`. -/
def StrictLossAtPositiveDensity : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ (C : ℕ) (η : ℝ), 0 < η →
    ∃ (δ : ℝ) (d₀ : ℕ), 0 < δ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
        ∀ cls : V → Fin r × Bool, IsCellStructure G d C cls partner →
          (∀ v, d ≤ 4 * r * partnerDeg G cls v) →
          η * (d : ℝ) ≤ ((addedEdges G (modelGraph cls partner)).card : ℝ) →
            (matchCount G (d * r - L) : ℝ) ≤ (tcoef r L 0 - δ) * normZ d r L

/-! ## Section 5.8: fewer changes (Lemma 5.11) -/

/-- **Lemma 5.11**: the first edit scale.
There is `η = η(r, L, C) > 0` such that, for `d ≥ d₀`, a `d`-regular graph on `2dr` vertices
with a paired labelling of class sizes `d ± C` and at most `η d` added edges satisfies
`m_k(G) ≤ m_k(H)`.  (When there is no added edge, `G` is the
complete model on classes of size `d` and equality holds by `ModelCountBalanced`.)
**(assembly)**.  Its proof uses `EditExpansion`, `ResidualBound`, `ResidualAsymptotic` (for
`h = 1`), `EditBalance`, `ModelCountBalanced`. -/
def FirstEditScale : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L → ∀ C : ℕ,
    ∃ (η : ℝ) (d₀ : ℕ), 0 < η ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
        ∀ cls : V → Fin r × Bool, CellSizes cls d C →
          ((addedEdges G (modelGraph cls partner)).card : ℝ) ≤ η * (d : ℝ) →
            matchCount G (d * r - L) ≤ matchCount (blockGraph d r) (d * r - L)

end Fixed

end UpperMatching
