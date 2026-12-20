# The Upper Matching Conjecture for all sufficiently large graphs

**One cutoff for every degree and matching size, formally verified in Lean 4.**

There is an absolute constant `n₀` such that for every `n ≥ n₀`, every positive
degree `d` with `2d ∣ n`, and every matching size `k`, any `d`-regular graph on
`n` vertices has at most as many `k`-edge matchings as the disjoint union of
`n/(2d)` copies of `K_{d,d}`. This includes nonbipartite graphs.

[Davies, Jenssen and Perkins](https://arxiv.org/abs/2004.06695) proved the result
with a threshold that could depend on `d`. The theorem here gives a single
threshold even when `d` grows with `n`. The proof gives no numerical value for
`n₀`, and the full all-orders conjecture remains open.

> **[Breaking the Square-Root Barrier for Upper Matching](paper/breaking_the_square_root_barrier.pdf)** · [LaTeX source](paper/breaking_the_square_root_barrier.tex)
>
> Why does a square root appear when we estimate the number of matchings of
> a given size? This two-page note works through an example with disjoint
> four-cycles and explains how the [Lean 4 theorem](UpperMatching/Main.lean)
> reduces the earlier factor $2\sqrt{n}$ to the sharp factor $1$ for all $n \ge n_0$.

| Resource | Link |
|---|---|
| Paper | [The upper matching conjecture for all but finitely many regular graphs](paper/upper_matching.pdf) |
| Lean 4 / Mathlib proof | [`UpperMatching.upper_matching_of_large_order`](UpperMatching/Main.lean) |
| Versioned release | [v1.0](https://github.com/cosecantai/upper-matching-conjecture/releases/tag/v1.0) |

## Related results

- **Kahn’s independent-set conjecture, at every admissible order.** The same
  union of complete bipartite graphs maximizes the number of independent sets
  of each size among regular graphs of the given degree and order.
  [Paper and Lean proof](https://github.com/cosecantai/kahns-conjecture)
- **Near-perfect matchings, at every admissible order.** For `d ≥ 3` and
  `r ≥ 2`, a separate, independently reviewed result proves the upper matching
  inequality at sizes `dr − 1` and `dr − 2`. The review covers the written
  proof and its finite certificates.
  [Cosecant proof and review](https://cosecant.ai/evidence/ea2a503e-7777-5a92-f593-9e856c8d294c?workspace=ws-9412bb5fc65f1424efedce8227062591)

## The theorem (`UpperMatching/Main.lean`)

```lean
theorem upper_matching_of_large_order :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
      G.IsRegularOfDegree d → Fintype.card V = 2 * d * r → n₀ ≤ Fintype.card V →
        matchCount G k ≤ matchCount (blockGraph d r) k
```

The three definitions that occur in the statement, besides Mathlib notions, are in
`UpperMatching/Statement.lean`:

```lean
/-- `M` is a set of `k` edges of `G`, no two of which share a vertex. -/
def IsMatchingOfSize (G : SimpleGraph V) (k : ℕ) (M : Finset (Sym2 V)) : Prop :=
  M.card = k ∧ (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f

/-- `m_k(G)`: the number of matchings of `G` with exactly `k` edges. -/
noncomputable def matchCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Set.ncard {M : Finset (Sym2 V) | IsMatchingOfSize G k M}

/-- The disjoint union of `r` copies of the complete bipartite graph `K_{d,d}`. -/
def blockGraph (d r : ℕ) : SimpleGraph (Fin r × (Fin d ⊕ Fin d)) where
  Adj p q := p.1 = q.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj p.2 q.2
```

`blockGraph` is the definition `Kahn.blockGraph` of
[cosecantai/kahns-conjecture](https://github.com/cosecantai/kahns-conjecture). The development
proves that `blockGraph d r` is `d`-regular (`blockGraph_isRegular`), that it has `2dr` vertices
(`card_blockGraph_vertices`), that its matching polynomial is `(∑_j C(d,j)² j! Xʲ)^r`
(`matchPoly_blockGraph`), and that it has `(d!)^r` perfect matchings
(`matchCount_blockGraph_perfect`). For the definition of `matchCount` it proves
`matchCount G 0 = 1` (`matchCount_zero`), `matchCount G 1 = G.edgeFinset.card`
(`matchCount_one`), `matchCount G k = 0` when `2k` exceeds the number of vertices
(`matchCount_eq_zero_of_lt`), and the agreement with Mathlib's `SimpleGraph.Subgraph.IsMatching`
(`isMatchingOfSize_iff_subgraph`).

Theorem A is the combination of two statements, which are theorems of the development together
with the case of perfect matchings:

```lean
/-- Proposition 2.2: perfect matchings. -/
theorem matchCount_perfect_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) :
    matchCount G (d * r) ≤ d.factorial ^ r

/-- Corollary 4.4: a violation has boundedly many blocks and boundedly many vacancies. -/
theorem localization :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
      G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      matchCount (blockGraph d r) k < matchCount G k →
        1 ≤ r ∧ r ≤ C ∧ k < d * r ∧ d * r - k ≤ C

/-- Theorem 5.1: fixed block count and vacancy count, large degree. -/
theorem fixed_parameters (r L : ℕ) (hr : 0 < r) (hL : 0 < L) :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
        matchCount G (d * r - L) ≤ matchCount (blockGraph d r) (d * r - L)
```

They are in `UpperMatching/Perfect.lean`, `UpperMatching/Interior/Localization.lean` and
`UpperMatching/Fixed/FixedParameters.lean`.

## Status

* Lean `v4.36.0`, Mathlib `v4.36.0`.
* No `sorry`, no `admit`, no `native_decide`, no user-declared `axiom` anywhere.
* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of
  `UpperMatching.upper_matching_of_large_order`, `UpperMatching.matchCount_perfect_le`,
  `UpperMatching.localization` and `UpperMatching.fixed_parameters`.

## Layout

The development has three parts. The files directly in `UpperMatching/` contain the definitions
and Section 2 of the paper. `UpperMatching/Interior/` contains Sections 3 and 4 and
`UpperMatching/Fixed/` contains Section 5. In each of these two folders, `Defs.lean` has the
definitions, `Statements.lean` states every lemma of the paper as a proposition
(`def … : Prop`), `Assembly.lean` proves the final statement of the part from these
propositions, and each of the remaining files proves one of them.

| File | Content | Paper |
|---|---|---|
| `UpperMatching/Statement.lean` | `IsMatchingOfSize`, `matchCount`, `blockGraph`; the four named statements as propositions; Theorem A from Corollary 4.4 and Theorem 5.1 (`upperMatchingOfLargeOrder_of`) | §1, §6 |
| `UpperMatching/Basic.lean` | matchings inside a finite vertex set (`matchFam`), the matching polynomial `matchPoly G S`, `blockPoly`; `matchCount_zero`, `matchCount_one`, `matchCount_eq_zero_of_lt` | §1 |
| `UpperMatching/Subgraph.lean` | `isMatchingOfSize_iff_subgraph` | §1 |
| `UpperMatching/Block.lean` | disjoint unions and vertex deletion (`matchPoly_union`, `matchPoly_insert`); the benchmark graph (`blockGraph_isRegular`, `matchPoly_blockGraph`, `matchCount_blockGraph_perfect`); sizes at most 2 (`matchCount_le_two_eq`) | (1.1), Lemma 2.1 |
| `UpperMatching/Perfect.lean` | `matchCount_perfect_le` | Proposition 2.2 |
| `UpperMatching/RealRoots.lean` | `matchPoly_erase`; real factors (`matchPoly_factor`, `matchPoly_factor_of_degree_le`) | Lemma 2.3 |
| `UpperMatching/OneBlock.lean`, `OneBlock/` | `OneBlock.sum_free`, `OneBlock.sum_fdeg`, `OneBlock.exchange_nn`; `OneBlock.exists_dual`; `oneBlock_coeff_nonneg` | Lemmas 2.4, 2.5, Proposition 2.6 |
| `UpperMatching/Fourier.lean` | coefficient extraction on the circle (`integral_circleValue`); `coeff_le_of_fourier` | Lemma 3.1 |
| `Interior/Defs.lean` | instances `Inst`; the size law (`pmean`, `pvar`, `pprob`, `pchar`); `deficit`, `fourierInt`, `IsSaddle`, the criterion `C1`; `Negl`, `PolyBdd`, `HoldsC1`; `EditWithin` | §3.1 |
| `Interior/Statements.lean` | the propositions of Sections 3 and 4 | §3, §4 |
| `Interior/Assembly.lean` | `interiorTheorem_of`, `editStability_of`, `fixedVacancy_of`, `manyBlocks_of`, `localization_of` | Theorem 3.2, Lemma 3.11, Lemma 4.2, Theorem 4.3, Corollary 4.4 |
| `Interior/Bernoulli.lean`, `Interior/Saddle.lean` | the size law as a sum of independent trials; `saddleExists`, `saddleUnique`, `charFnBound`, `saddleVariance_of` | §3.1, Lemma 3.3 |
| `Interior/BlockScale.lean`, `Interior/CentralMass.lean` | `blockScale`, `centralMass` | Lemma 3.3 |
| `Interior/LargeDeficit.lean`, `Interior/LargeDef/` | `largeDeficit_of` | Lemma 3.4 |
| `Interior/Tree.lean`, `Interior/Tree/` | `treeExpansion` | Lemma 3.5 |
| `Interior/NoDefect.lean`, `Interior/SmallActivityGap.lean`, `Interior/SmallActivity.lean` | `noDefect`, `smallActivityGap_of`, `smallActivity_of` | Lemma 3.6 |
| `Interior/Mismatch.lean`, `Interior/Mismatch/` | `mismatch` | Lemma 3.7 |
| `Interior/Deletion.lean`, `Interior/Deletion/` | `boundedDeletion`, `boundedDeletionEdges` | Lemma 3.8 |
| `Interior/SparseBadEdges.lean`, `Interior/BadEdges/` | `sparseBadEdges_of` | Lemma 3.9 |
| `Interior/Rounding.lean`, `Interior/Round/` | `rounding` | Lemma 3.10 |
| `Interior/SignedEdits.lean`, `Interior/FewVacanciesEdits.lean`, `Interior/Edits/` | `signedEdits_of`, `fewVacanciesEdits_of` | Lemma 3.12, Lemma 4.2 |
| `Interior/FixedSize.lean` | `fixedSize_of` | Proposition 4.1 |
| `Interior/PoissonMass.lean`, `Interior/BoundedDeficit.lean`, `Interior/Poisson/` | `poissonMass`, `boundedDeficit` | Lemma 4.2 |
| `Interior/Section3.lean`, `Interior/Results.lean` | the propositions proved, with their hypotheses discharged | |
| `Interior/Localization.lean` | `localization` | Corollary 4.4 |
| `Fixed/Defs.lean` | the count as a sum over vacancies (`matchCount_eq_sum_vacancy`); cells and the model graph (`modelGraph`, `IsCellStructure`); charges and `tcoef`; changed edges and `editSeries`; supported permutations, `gapB0`, the reveal quantities, `coarseDefect` | §5 |
| `Fixed/Statements.lean` | the propositions of Section 5 | §5 |
| `Fixed/Assembly.lean` | `coarseSpectralTest_of`, `fineSpectralTest_of`, `fourthTrace_of`, `partition_of`, `strictLoss_of`, `fixedParameters_of_lemmas`, `fixedParameters_of_cores` | Lemmas 5.3, 5.4, 5.5, 5.10, Theorem 5.1 |
| `Fixed/Reveal.lean`, `Fixed/MarginalBound.lean`, `Fixed/LabelCost.lean` | `revealIdentity`, `revealWindow`, `revealDivergenceBounds`, `marginalBound`, `labelCost` | Lemma 5.2 |
| `Fixed/RevealColumnBound.lean`, `Fixed/Column/` | `revealColumnBound_of` | Lemma 5.3 |
| `Fixed/RevealLabelBound.lean`, `Fixed/Label/` | `revealLabelBound_of` | Lemma 5.4 |
| `Fixed/PermGePerfSq.lean`, `Fixed/PartitionOfFourthTrace.lean`, `Fixed/Partition/` | `permGePerfSq`, `partitionOfFourthTrace` | Lemma 5.5 |
| `Fixed/EditExpansion.lean` | `editExpansion` | Lemma 5.6 |
| `Fixed/ResidualBound.lean`, `Fixed/ResidualAsymptotic.lean`, `Fixed/ModelCountBalanced.lean`, `Fixed/Residual/` | `residualBound`, `residualAsymptotic`, `modelCountBalanced` | Lemma 5.7 |
| `Fixed/CliqueLoss.lean` | `cliqueLoss` | Lemma 5.8 |
| `Fixed/EditBalance.lean`, `Fixed/PartnerDegreeReassign.lean` | `editBalance`, `partnerDegreeReassign` | Lemma 5.9 |
| `Fixed/EditSeriesApprox.lean`, `Fixed/EditSeriesStrictLoss.lean`, `Fixed/Loss/` | `editSeriesApprox_of`, `editSeriesStrictLoss` | Lemma 5.10 |
| `Fixed/FirstEditScale.lean`, `Fixed/FirstScale/` | `firstEditScale_of` | Lemma 5.11 |
| `Fixed/Results.lean` | the propositions proved, with their hypotheses discharged | |
| `Fixed/FixedParameters.lean` | `fixed_parameters` | Theorem 5.1 |
| `UpperMatching/Main.lean` | `upper_matching_of_large_order` | Theorem 1.1 |

## Differences from the paper's proofs

Every numbered result of the paper is a theorem of the development. The statements agree up
to the points listed first; the proofs follow the paper except where listed after that.

**Statements.**

* **Divisibility and small cases.** The hypothesis `2d ∣ n` is written
  `Fintype.card V = 2 * d * r`. `upper_matching_of_large_order` has no assumption `1 ≤ d`; for
  `d = 0` or `r = 0` the graph has no vertices and both sides are equal.
* **Vertex sets.** The paper deletes vertices and passes to subgraphs. In Lean the graph is
  fixed, and `matchFam G S`, `matchPoly G S` count the matchings inside a finite vertex set
  `S`. Lemma 2.3 is proved for vertex sets with at most `2ℓ` vertices and degrees at most `d`
  (`matchPoly_factor_of_degree_le`).
* **The size of a random matching.** The paper speaks of the random matching at activity `x`.
  In Lean the mean, variance, point probabilities and characteristic function of its size are
  defined from the polynomial: `pmean P x = x P'(x)/P(x)`,
  `pvar P x = x² P''(x)/P(x) + μ − μ²`, `pprob P x j = [zʲ]P · xʲ/P(x)`,
  `pchar P x t = P(x e^{it})/P(x)`. No probability space is used in Sections 3 and 4.
* **Sequences of instances.** The statements of Sections 3 and 4 about sequences of instances
  use `Inst`, `Negl`, `PolyBdd` and `HoldsC1` of `Interior/Defs.lean`. Lemma 3.11 is the
  proposition `EditStability`, proved as `editStability_of` from Proposition 2.6 and
  Lemmas 3.6, 3.7, 3.9 and 3.10.
* **Explicit constants.** Where the paper states a constant, the proposition in
  `Statements.lean` asserts that a constant exists, and the form with the constant is a
  separate lemma or the witness in the proof:

  | Paper | Constant | Lean |
  |---|---|---|
  | Lemma 3.3(iv) | `1/40`, `K = 5` | witnesses in `centralMass_of`; `Central.pprob_mul_sqrt_ge` |
  | Lemma 3.5 | absolute `C₀`, `B` | `treeExpansion`, with `C₀ = 200000`, `B = 128` |
  | Lemma 3.10 | `20 b₀ ≤ d`, `100 T ≤ d³`, `100 U ≤ d⁴` | `Round.editWithin_of_le` |
  | Lemma 4.2(i), (ii) | the stated error terms | `Poisson.abs_pprob_FH_sub_poisson_le`, `Poisson.norm_pchar_FH_sub_FG_le` |
  | Lemma 5.2(iii), (iv) | `4` and `4` | `Marginal.revealJ_ge`, `Label0.abs_labelD_le` |
  | Lemma 5.3(i) | absolute `c` | `revealColumnBound_of`, with `c = 1/128` for all `C`, `κ` |
  | Lemma 5.4 | `δ = 1/10`, absolute `c` | `Label.revealJ_ge_of_mode` (hypothesis `9/10 ≤ \|μ\|`) |

  The constants of Lemmas 5.5(ii), 5.7(ii) and 5.8 in the paper's proofs are not those of the
  Lean proofs; the statements only assert their existence. The constant of a cell structure
  is a real number in the paper and a natural number in Lean.
* **Exact identities.** The identity (2.7) of Lemma 2.4 and the formula (2.13) of
  Proposition 2.6 are `MismatchAux.dual_sum_eq_matched` and `MismatchAux.oneBlock_identity`
  in `Interior/Mismatch/Exchange.lean`; the first is a sum over ordered pairs, which is twice
  the sum of the paper. `OneBlock.exchange_nn` and `oneBlock_coeff_nonneg` are the
  coefficientwise inequalities.
* **Lemma 3.8.** The paper has one constant `P` for parts (i) and (ii); `boundedDeletion` and
  `boundedDeletionEdges` have one each.

**Proofs.**

* **The polynomial of `K_{d,d}` (1.1).** `matchPoly_blockGraph` is proved by vertex deletion
  and the identity `K(a+1, b) = K(a, b) + b x K(a, b−1)` for the polynomials of `K_{a,b}`.
* **Proposition 2.2.** The paper proves `pm(G)² ≤ perm(A) ≤ ∏ (d_v!)^{1/d_v}`, the second
  inequality by entropy. The Lean proof of `matchCount_perfect_le` shows
  `2 log p(S) ≤ ∑_{w ∈ S} log(d_w!)/d_w` for the perfect matchings inside a finite vertex set
  by induction on the set (`two_log_card_perfFam_le`), with the convexity of `x log x` and the
  concavity of `m ↦ log(m!)/m`; no permanent occurs. The first inequality is
  `Fixed.permGePerfSq`, which Section 5 uses; the second has no separate statement.
* **Lemma 2.3.** The paper uses `Ψ_A(y) = ∑ (−1)ʲ m_j y^{|A|−2j}`. The Lean proof evaluates the
  matching polynomial at `t` with `t y² = −1` and runs the same induction on the ratios.
* **Lemma 3.3(i).** The paper uses the ratio of consecutive weights. The Lean proof uses the
  differential equation `P' + (2d−1) X P' = d² P + X² P''` of the block polynomial and its
  derivative.
* **Lemma 3.4.** The paper expands in Chebyshev polynomials, works on the arc
  `|t| ≤ m^{-1/3}` and integrates over `[x/e, x]`. The Lean proof has the same four steps in
  the Joukowski variable `s = (α/4)(ζ + ζ⁻¹ − 2)`, with degree `ℓ = ⌈2(A+2) log m⌉`, the arc
  `|t| ≤ ℓ⁻⁸` and the mean value theorem on `[x/2, x]`.
* **Lemma 3.5.** The paper uses plane trees, tree maps and a hybrid sum. In Lean the tree
  count is defined by recursion on the order, a state being a vertex and its list of
  ancestors; every `d`-regular graph is compared with a model count that `blockGraph` attains,
  and the difference is bounded by a potential summed over extension paths.
* **Lemma 3.7.** The paper normalizes the real dual. Lean keeps the polynomial dual of
  Lemma 2.5 evaluated at `y`.
* **Lemma 3.9.** The paper counts one orientation of each bad edge and uses the
  Cauchy–Schwarz inequality. The Lean proof counts ordered pairs and uses the pointwise
  inequality `J m ≤ J²/(2μ) + μ m²/2`.
* **Lemma 3.12.** The paper pairs the changed edges by a bijection and uses half-integer
  powers and the Cauchy–Schwarz inequality. The Lean proof bounds the squared residual and
  uses the operator identities `eval_L3`, `eval_L2`, `Q3_eq`, `Q2_eq`.
* **Proposition 4.1.** The paper carries the first-order form (4.3) through the induction.
  The Lean proof carries two-sided bounds for `(m_j(H) − m_j(G))/Mʲ`, `M = Nd`.
* **Lemma 5.2(i).** The paper uses random reveal times. The Lean proof uses
  `p (d/dp) E_p F = E_p ∑_{i∈R} (F(R) − F(R∖i))` for product Bernoulli measures and the
  fundamental theorem of calculus.
* **Lemma 5.5(ii).** Same argument; a vertex is good when `100 D_u ≤ d³` in the paper and when
  `32 D_u ≤ d³` in Lean.
* **Lemma 5.7(i).** The paper bounds the residual counts through the uncovered sets and
  `∏ √(w_X!)`. The Lean proof bounds them by the matching polynomial at `x = d`.
* **Lemma 5.10(ii).** The paper expands a relaxed product, with the threshold `d^{3/4}` for
  vertices of high incidence, and takes the mean over the torus. The Lean proof removes
  vertices one at a time by `W(E) = W(E − v) + ∑_{e ∋ v} w_e W(E − V(e))`, has the threshold
  `d/q` with a constant `q`, and replaces the torus by a finite grid of roots of unity of an
  order that exceeds every exponent.
* **Lemma 5.11.** For the first-order term the paper uses the inequality (5.30) for means
  over the torus. The Lean proof uses a counting inequality for words of a given total charge
  (`FirstScale.tcoef_add_le`), which gives `δ = 1/(2L)!`.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib; after that the build takes a few minutes.

## License

The Lean code in this repository is licensed under the Apache License 2.0; see
[`LICENSE`](LICENSE). Copyright 2026 Coresource AI, Inc.

The paper (the `.tex` and `.pdf` files in `paper/`) is not covered by that license.
Copyright 2026 Coresource AI, Inc. All rights reserved.
