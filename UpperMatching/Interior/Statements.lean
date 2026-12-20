import UpperMatching.Interior.Defs

/-!
# Sections 3 and 4: the statements

One proposition for each lemma of Sections 3 and 4, stated as propositions in the manner of
`Localization` in `Statement.lean`.  The proofs of the lemmas are in other files; the file
`Interior/Assembly.lean` derives the interior theorem, Lemma 4.2(iv), Theorem 4.3 and
Corollary 4.4 from them.

## Style

Statements with absolute constants are stated with explicit quantifiers.  Every statement that
involves a little-oh, a negligible or a polynomially bounded quantity is sequential: it is about
an arbitrary sequence `S : ℕ → Inst` with sequences of sizes `k`, activities `x` or `y` and a
parameter `m`, and its conclusion holds for all large indices.  Since the sequences are
arbitrary, each statement applies to subsequences.  The uniform statements (`InteriorTheorem`,
`FixedVacancy`, `ManyBlocks`) are obtained from the sequential ones in `Interior/Assembly.lean`
by choosing a violating sequence.

Saddles are not chosen: a statement at the saddle is a statement about every `x` with
`Γ.IsSaddle k x`.  Existence and uniqueness are the separate propositions `SaddleExists` and
`SaddleUnique`.
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

/-! ### Section 2, used as a hypothesis -/

/-- Proposition 2.6: the one-block derivative inequality, coefficientwise.  It is
`oneBlock_coeff_nonneg` of `UpperMatching/OneBlock.lean`. -/
def OneBlockCoeffNonneg : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r : ℕ),
    G.IsRegularOfDegree d → Fintype.card V = 2 * d * r → ∀ k : ℕ,
      0 ≤ ((r : ℚ[X]) * derivative (blockPoly d) * matchPoly G Finset.univ
            - blockPoly d * derivative (matchPoly G Finset.univ)).coeff k

/-! ### §3.1 and Lemma 3.3 -/

/-- Existence of the saddle: for `0 < k < N` there is `x > 0` with `μ_H(x) = k`. -/
def SaddleExists : Prop :=
  ∀ (Γ : Inst) (k : ℕ), 0 < k → k < Γ.N → ∃ x : ℝ, Γ.IsSaddle k x

/-- Uniqueness of the saddle, for `N > 0`. -/
def SaddleUnique : Prop :=
  ∀ (Γ : Inst) (k : ℕ) (x x' : ℝ), 0 < Γ.N → Γ.IsSaddle k x → Γ.IsSaddle k x' → x = x'

/-- Lemma 3.3(i), the block part, equation (3.5).  For one block at any activity `x > 0`, with `q`
the mean size, `g = d - q` the mean number of vacancies and `V` the variance: `x (g² + V) = q` and
`min(g, q)/5 ≤ V ≤ min(g, q)`. -/
def BlockScale : Prop :=
  ∀ (d : ℕ) (x : ℝ), 0 < x →
    x * (((d : ℝ) - pmean (blockR d) x) ^ 2 + pvar (blockR d) x) = pmean (blockR d) x ∧
    min ((d : ℝ) - pmean (blockR d) x) (pmean (blockR d) x) / 5 ≤ pvar (blockR d) x ∧
    pvar (blockR d) x ≤ min ((d : ℝ) - pmean (blockR d) x) (pmean (blockR d) x)

/-- Lemma 3.3(ii), the variance at the saddle: `m/5 ≤ V_H ≤ m` with `m = min(k, N - k)`.  It follows
from `BlockScale`. -/
def SaddleVariance : Prop :=
  ∀ (Γ : Inst) (k : ℕ) (x : ℝ), Γ.IsSaddle k x →
    Γ.mIn k / 5 ≤ pvar Γ.FH x ∧ pvar Γ.FH x ≤ Γ.mIn k

/-- Lemma 3.3(iii), equation (3.6): for both size laws, `|φ_A(x, t)| ≤ exp(-2 V_A sin²(t/2))`.  Its
proof uses `matchPoly_factor`. -/
def CharFnBound : Prop :=
  ∀ (Γ : Inst) (x t : ℝ), 0 < x →
    ‖pchar Γ.FG x t‖ ≤ Real.exp (-2 * pvar Γ.FG x * Real.sin (t / 2) ^ 2) ∧
    ‖pchar Γ.FH x t‖ ≤ Real.exp (-2 * pvar Γ.FH x * Real.sin (t / 2) ^ 2)

/-- Lemma 3.3(iv), the central mass: there are `c > 0` and `K` with `p_H(x, k) ≥ c / √m` at every
saddle with `m = min(k, N - k) ≥ K`.  Its proof uses `BlockScale`, `SaddleVariance` and
`CharFnBound`. -/
def CentralMass : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ (Γ : Inst) (k : ℕ) (x : ℝ), Γ.IsSaddle k x →
    K ≤ k → k + K ≤ Γ.N → c ≤ pprob Γ.FH x k * Real.sqrt (Γ.mIn k)

/-! ### Lemma 3.4 -/

/-- Lemma 3.4: on any sequence of saddles with `m = min(k, N - k) → ∞` and `D(x) ≥ m^{-A}` for a
fixed `A`, (3.4) holds.  Its proof uses `OneBlockCoeffNonneg`, `CentralMass`, `SaddleVariance`,
`CharFnBound` and `matchPoly_factor`. -/
def LargeDeficit : Prop :=
  ∀ (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ), (∀ n, (S n).IsSaddle (k n) (x n)) →
    Tendsto (fun n => (S n).mIn (k n)) atTop atTop →
    (∃ A : ℕ, ∀ᶠ n in atTop, 1 ≤ (S n).deficit (x n) * (S n).mIn (k n) ^ A) →
    HoldsC1 S k x

/-! ### Lemmas 3.5 and 3.6 -/

/-- The rooted-tree expansion of Lemma 3.5, in coefficient form.  With
`ℓ_j = j [z^j] (log F_H - log F_G)` (`Inst.ell`): `ℓ_1 = ℓ_2 = 0`, `ℓ_3 = 3T`,
`|ℓ_4 - U/2| ≤ C₀ d T`, and `|ℓ_j| ≤ C₀ B^j (T d^{j-3} + U d^{j-4})` for `j ≥ 5`; moreover
`|j [z^j] log F_A| ≤ B^j N d^j` for both graphs.  This is the common input of `SmallActivityGap` and
`FixedSize`. -/
def TreeExpansion : Prop :=
  ∃ C₀ B : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ ∀ Γ : Inst,
    Γ.ell 1 = 0 ∧ Γ.ell 2 = 0 ∧ Γ.ell 3 = 3 * (Γ.T : ℚ) ∧
    |((Γ.ell 4 : ℚ) : ℝ) - (Γ.U : ℝ) / 2| ≤ C₀ * Γ.d * Γ.T ∧
    (∀ j : ℕ, 5 ≤ j → |((Γ.ell j : ℚ) : ℝ)|
      ≤ C₀ * B ^ j * ((Γ.T : ℝ) * (Γ.d : ℝ) ^ (j - 3) + (Γ.U : ℝ) * (Γ.d : ℝ) ^ (j - 4))) ∧
    (∀ j : ℕ, 1 ≤ j →
      |((logDerivCoeff (matchPoly Γ.G Finset.univ) j : ℚ) : ℝ)| ≤ B ^ j * Γ.N * (Γ.d : ℝ) ^ j ∧
      |((logDerivCoeff (blockPoly Γ.d ^ Γ.r) j : ℚ) : ℝ)| ≤ B ^ j * Γ.N * (Γ.d : ℝ) ^ j)

/-- Lemma 3.6(i): a graph with no triangle and no three-edge path with nonadjacent ends is a
disjoint union of copies of `K_{d,d}`; in particular the two matching polynomials coincide. -/
def NoDefect : Prop :=
  ∀ Γ : Inst, Γ.T = 0 → Γ.U = 0 → matchPoly Γ.G Finset.univ = blockPoly Γ.d ^ Γ.r

/-- Equations (3.22)–(3.23) with the constants `ρ, c, C`: for `0 < d x ≤ ρ`,
`D(x) ≥ c (T x³ + U x⁴)`, and for `|t| ≤ π` there is a logarithm `w` of
`F_H(x e^{it}) / F_G(x e^{it})` with `|w - D(x)| ≤ C |t| D(x)`.  (The number `w` is the value at
`x e^{it}` of the analytic continuation of `D`.) -/
def C5 (ρ c C : ℝ) : Prop :=
  ∀ (Γ : Inst) (x : ℝ), 0 < x → Γ.d * x ≤ ρ →
    c * (Γ.T * x ^ 3 + Γ.U * x ^ 4) ≤ Γ.deficit x ∧
    ∀ t : ℝ, |t| ≤ π → ∃ w : ℂ,
      circleValue Γ.FH x t = circleValue Γ.FG x t * Complex.exp w ∧
      ‖w - ((Γ.deficit x : ℝ) : ℂ)‖ ≤ C * |t| * Γ.deficit x

/-- Lemma 3.6(ii): (3.22)–(3.23) hold with absolute constants `ρ, c, C > 0`.  Its proof uses
`TreeExpansion`. -/
def SmallActivityGap : Prop :=
  ∃ ρ c C : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < C ∧ C5 ρ c C

/-- Lemma 3.6(iii), the small-activity application: for any constants for which (3.22)–(3.23) hold,
on any sequence of saddles with `m → ∞`, `d x ≤ ρ` and `D(x) → 0`, (3.4) holds.  Its proof uses
`CentralMass`, `SaddleVariance` and `CharFnBound`. -/
def SmallActivity : Prop :=
  ∀ ρ c C : ℝ, 0 < ρ → 0 < c → 0 < C → C5 ρ c C →
    ∀ (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ), (∀ n, (S n).IsSaddle (k n) (x n)) →
      Tendsto (fun n => (S n).mIn (k n)) atTop atTop →
      (∀ᶠ n in atTop, (S n).d * x n ≤ ρ) →
      Tendsto (fun n => (S n).deficit (x n)) atTop (𝓝 0) →
      HoldsC1 S k x

/-! ### Lemma 3.7 -/

/-- Lemma 3.7, equation (3.25): for a real activity `0 < y ≤ d`, `E W ≤ 200 d (d/y)² Δ(y)`.  Its
proof uses `BlockScale` (the identity). -/
def Mismatch : Prop :=
  ∀ (Γ : Inst) (y : ℝ), 0 < y → y ≤ Γ.d →
    Γ.expect y Γ.W ≤ 200 * Γ.d * ((Γ.d : ℝ) / y) ^ 2 * Γ.meanGap y

/-! ### Lemmas 3.8 and 3.9 -/

/-- The hypotheses of Lemmas 3.8 and 3.9: `m → ∞`, activities `0 < y ≤ d`, `1/d` negligible, `d/y`
polynomially bounded and `E W / d` negligible. -/
structure LocalRegime (S : ℕ → Inst) (y m : ℕ → ℝ) : Prop where
  tendsto : Tendsto m atTop atTop
  pos : ∀ n, 0 < y n
  le : ∀ n, y n ≤ (S n).d
  inv_d : Negl (fun n => 1 / ((S n).d : ℝ)) m
  ratio : PolyBdd (fun n => ((S n).d : ℝ) / y n) m
  EW : Negl (fun n => (S n).expect (y n) (S n).W / (S n).d) m

/-- Lemma 3.8(i), vertices: in `G` with at most `l` vertices deleted the probability that a
remaining vertex is free lies between `1/(P d)` and `P/d`, with `P ≥ 1` polynomially bounded. -/
def BoundedDeletion : Prop :=
  ∀ (S : ℕ → Inst) (y m : ℕ → ℝ), LocalRegime S y m → ∀ l : ℕ,
    ∃ P : ℕ → ℝ, (∀ n, 1 ≤ P n) ∧ PolyBdd P m ∧
      ∀ᶠ n in atTop, ∀ A : Finset (S n).V, A.card ≤ l → ∀ v : (S n).V, v ∉ A →
        1 / (P n * (S n).d) ≤ (S n).freeProb (y n) A v ∧
        (S n).freeProb (y n) A v ≤ P n / (S n).d

/-- Lemma 3.8(ii), edges: the probability that the random matching contains `l` given disjoint edges
lies between `1/(P d^l)` and `P/d^l`, and conditionally on this each vertex has at most `P` free
neighbours in expectation.  It follows from `BoundedDeletion` (with the budget `3 l`). -/
def BoundedDeletionEdges : Prop :=
  ∀ (S : ℕ → Inst) (y m : ℕ → ℝ), LocalRegime S y m → ∀ l : ℕ,
    ∃ P : ℕ → ℝ, (∀ n, 1 ≤ P n) ∧ PolyBdd P m ∧
      ∀ᶠ n in atTop, ∀ L ∈ matchFam (S n).G Finset.univ, L.card ≤ l →
        1 / (P n * ((S n).d : ℝ) ^ L.card)
            ≤ (S n).expect (y n) (fun M => if L ⊆ M then 1 else 0) ∧
        (S n).expect (y n) (fun M => if L ⊆ M then 1 else 0)
            ≤ P n / ((S n).d : ℝ) ^ L.card ∧
        ∀ v : (S n).V,
          (S n).expect (y n) (fun M => if L ⊆ M then ((S n).freeDeg M v : ℝ) else 0)
            ≤ P n * (S n).expect (y n) (fun M => if L ⊆ M then 1 else 0)

/-- Lemma 3.9: under the hypotheses of Lemma 3.8 the number `b₀` of bad edges has `b₀/d` negligible.
Its proof uses `BoundedDeletion` and `BoundedDeletionEdges`. -/
def SparseBadEdges : Prop :=
  ∀ (S : ℕ → Inst) (y m : ℕ → ℝ), LocalRegime S y m →
    Negl (fun n => ((S n).b0 : ℝ) / (S n).d) m

/-! ### Lemmas 3.10 and 3.11 -/

/-- Lemma 3.10: there are `θ > 0` and `d₀` such that for `d ≥ d₀`, if `b₀ ≤ θ d`, `T ≤ θ d³` and
`U ≤ θ d⁴`, then the benchmark can be labelled on the vertices of `G` so that it contains every good
edge; hence at most `b₀` edges of `G` are outside it. -/
def Rounding : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ d₀ : ℕ, ∀ Γ : Inst, d₀ ≤ Γ.d →
    (Γ.b0 : ℝ) ≤ θ * Γ.d → (Γ.T : ℝ) ≤ θ * (Γ.d : ℝ) ^ 3 → (Γ.U : ℝ) ≤ θ * (Γ.d : ℝ) ^ 4 →
    Γ.EditWithin Γ.b0

/-- Lemma 3.11: for any parameter `m → ∞` and activities `x > 0` with `1/d` negligible, `d/x`
polynomially bounded and `D(x)` negligible, the benchmark can be labelled on the vertices of `G`
with `a₀` changed edges and `a₀/d` negligible.  Proved in `Interior/Assembly.lean`
(`editStability_of`) from `OneBlockCoeffNonneg`, `Mismatch`, `SparseBadEdges`, `SmallActivityGap`
and `Rounding`. -/
def EditStability : Prop :=
  ∀ (S : ℕ → Inst) (x m : ℕ → ℝ), Tendsto m atTop atTop → (∀ n, 0 < (S n).d) →
    (∀ n, 0 < x n) →
    Negl (fun n => 1 / ((S n).d : ℝ)) m →
    PolyBdd (fun n => ((S n).d : ℝ) / x n) m →
    Negl (fun n => (S n).deficit (x n)) m →
    ∃ a : ℕ → ℕ, Negl (fun n => (a n : ℝ) / (S n).d) m ∧
      ∀ᶠ n in atTop, (S n).EditWithin (a n)

/-! ### Lemma 3.12 -/

/-- Lemma 3.12: at saddles with `m = N - k → ∞`, `1/d` negligible and a labelling with `a₀/d`
negligible, (3.4) holds.  Its proof uses `BlockScale`, `CentralMass`, `SaddleVariance`,
`CharFnBound` and the factorization of the block polynomial (`matchPoly_factor` for the block). -/
def SignedEdits : Prop :=
  ∀ (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ),
    (∀ n, (S n).IsSaddle (k n) (x n)) →
    Tendsto (fun n => (S n).vac (k n)) atTop atTop →
    Negl (fun n => 1 / ((S n).d : ℝ)) (fun n => (S n).vac (k n)) →
    Negl (fun n => (a n : ℝ) / (S n).d) (fun n => (S n).vac (k n)) →
    (∀ᶠ n in atTop, (S n).EditWithin (a n)) →
    HoldsC1 S k x

/-! ### Theorem 3.2 -/

/-- Theorem 3.2, equation (3.4): uniformly as `m = min(k, N - k) → ∞`, `I(x) = o(1) δ(x) p_H(x, k)`
at the saddle.  Proved in `Interior/Assembly.lean` (`interiorTheorem_of`). -/
def InteriorTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ (Γ : Inst) (k : ℕ) (x : ℝ), Γ.IsSaddle k x →
    K ≤ k → k + K ≤ Γ.N → Γ.C1 ε k x

/-- Theorem 3.2, the coefficient bound: there is `K` with `m_k(G) ≤ m_k(H)` for `K ≤ k ≤ N - K`.
Proved in `Interior/Assembly.lean` (`interiorBound_of`). -/
def InteriorBound : Prop :=
  ∃ K : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
    G.IsRegularOfDegree d → Fintype.card V = 2 * d * r → K ≤ k → k + K ≤ d * r →
      matchCount G k ≤ matchCount (blockGraph d r) k

/-! ### Proposition 4.1 -/

/-- Proposition 4.1: for every fixed size `k` there is `N₀` with `m_k(G) ≤ m_k(H)` for all inputs
with `N = d r ≥ N₀`.  Its proof uses `TreeExpansion`, `NoDefect` and `matchCount_le_two_eq`. -/
def FixedSize : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ), G.IsRegularOfDegree d → Fintype.card V = 2 * d * r → N₀ ≤ d * r →
      matchCount G k ≤ matchCount (blockGraph d r) k

/-! ### Lemma 4.2 and Theorem 4.3 -/

/-- Lemma 4.2(i), the reference probability: on a sequence of saddles with a constant number
`s₀ ≥ 1` of vacancies and `r → ∞`, `p_H(x, k) → e^{-s₀} s₀^{s₀} / s₀!`.  Its proof uses the
factorization of the block polynomial. -/
def PoissonMass : Prop :=
  ∀ s₀ : ℕ, 0 < s₀ → ∀ (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ),
    (∀ n, (S n).IsSaddle (k n) (x n)) → (∀ n, k n + s₀ = (S n).N) →
    Tendsto (fun n => (S n).r) atTop atTop →
    Tendsto (fun n => pprob (S n).FH (x n) (k n)) atTop
      (𝓝 (Real.exp (-(s₀ : ℝ)) * (s₀ : ℝ) ^ s₀ / (s₀.factorial : ℝ)))

/-- Lemma 4.2(ii), deficits bounded away from `0` and `∞`: on a sequence of saddles with a constant
number `s₀ ≥ 1` of vacancies, `r → ∞` and `η ≤ D(x) ≤ D₁`, the two characteristic functions are
close: `∫_{-π}^{π} |φ_H - φ_G| dt → 0`.  Its proof uses `OneBlockCoeffNonneg` and
`matchPoly_factor`. -/
def BoundedDeficit : Prop :=
  ∀ s₀ : ℕ, 0 < s₀ → ∀ (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ),
    (∀ n, (S n).IsSaddle (k n) (x n)) → (∀ n, k n + s₀ = (S n).N) →
    Tendsto (fun n => (S n).r) atTop atTop →
    (∃ η D₁ : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      η ≤ (S n).deficit (x n) ∧ (S n).deficit (x n) ≤ D₁) →
    Tendsto (fun n => ∫ t in (-π)..π, ‖pchar (S n).FH (x n) t - pchar (S n).FG (x n) t‖)
      atTop (𝓝 0)

/-- Lemma 4.2(iii), small deficits after labelling: on a sequence of saddles with a constant number
`s₀ ≥ 1` of vacancies, `r → ∞`, `d → ∞` and a labelling with `a₀/d → 0`, (3.4) holds.  Its proof
uses `BlockScale`, `PoissonMass` and the factorization of the block polynomial. -/
def FewVacanciesEdits : Prop :=
  ∀ s₀ : ℕ, 0 < s₀ → ∀ (S : ℕ → Inst) (k : ℕ → ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ),
    (∀ n, (S n).IsSaddle (k n) (x n)) → (∀ n, k n + s₀ = (S n).N) →
    Tendsto (fun n => (S n).r) atTop atTop →
    Tendsto (fun n => (S n).d) atTop atTop →
    Tendsto (fun n => (a n : ℝ) / (S n).d) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (S n).EditWithin (a n)) →
    HoldsC1 S k x

/-- Lemma 4.2(iv), a fixed number of vacancies: for every `s₀ ≥ 1` and `ε > 0`, (3.4) holds with the
factor `ε` at every saddle with `N - k = s₀` and `r ≥ R`.  Proved in `Interior/Assembly.lean`
(`fixedVacancy_of`). -/
def FixedVacancy : Prop :=
  ∀ s₀ : ℕ, 0 < s₀ → ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (Γ : Inst) (k : ℕ) (x : ℝ),
    Γ.IsSaddle k x → k + s₀ = Γ.N → R ≤ Γ.r → Γ.C1 ε k x

/-- Theorem 4.3: for `0 < k < N`, uniformly as `min(k, r + N - k) → ∞`, `I(x) = o(1) δ(x) p_H(x, k)`
at the saddle.  Proved in `Interior/Assembly.lean` (`manyBlocks_of`). -/
def ManyBlocks : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ (Γ : Inst) (k : ℕ) (x : ℝ), Γ.IsSaddle k x →
    0 < k → k < Γ.N → K ≤ k → K ≤ Γ.r + (Γ.N - k) → Γ.C1 ε k x

/-- Theorem 4.3, the coefficient bound: there is `K'` with `m_k(G) ≤ m_k(H)` whenever `0 < k < N`,
`k ≥ K'` and `r + N - k ≥ K'`.  Proved in `Interior/Assembly.lean` (`manyBlocksBound_of`). -/
def ManyBlocksBound : Prop :=
  ∃ K : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
    G.IsRegularOfDegree d → Fintype.card V = 2 * d * r → 0 < k → k < d * r →
    K ≤ k → K ≤ r + (d * r - k) →
      matchCount G k ≤ matchCount (blockGraph d r) k

end UpperMatching
