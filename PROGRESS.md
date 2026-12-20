# Progress

One row per statement of the article "Independent sets and matchings in regular graphs"
(Sections 3 to 7) and of the proof of record (`proof.md`, 884 lines).

Status values: `done` (proved, no `sorry`, on `main`), `in progress`, `not started`.

## Milestones

| Milestone | Content | Status |
|---|---|---|
| M0 | Skeleton: pinned statements, definitions, sanity lemmas | done |
| M1 | Article Section 3 (paper Section 2) | done |
| M2 | Article Section 6 (paper Section 5), `fixed_parameters` | done |
| M3 | Article Section 4 (paper Section 3) | done |
| M4 | Article Section 5 (paper Section 4), `localization` | done |
| M5 | Article Section 7 (paper Section 6), `upper_matching_of_large_order`; axioms check; clean-clone build | done |
| M6 | Paper `paper/upper_matching.tex` (57 pages), `paper/README.txt`, `README.md` | done |
| M7 | Release checklist and owner sign-off | done |

Open `sorry`: none. Open entries in `GAPS.md`: none.

## The paper

`paper/upper_matching.tex` leaves out Section 2 of the article, so its numbering is shifted:

| Article | Paper |
|---|---|
| Section 3; §3.1, Proposition 3.1, Lemmas 3.2–3.4, Proposition 3.5 | Section 2; Lemma 2.1, Proposition 2.2, Lemmas 2.3–2.5, Proposition 2.6 |
| Section 4; §4.1, Theorem 4.1, Lemmas 4.2, 4.3 | Section 3; Lemma 3.1, Theorem 3.2, Lemmas 3.3, 3.4 |
| Lemma 4.4 | Lemmas 3.5, 3.6 |
| Lemmas 4.5–4.7 | Lemmas 3.7–3.9 |
| Lemma 4.8 | Lemmas 3.10, 3.11 |
| Lemma 4.9 | Lemma 3.12 |
| Section 5; Proposition 5.1, Theorem 5.2, Corollary 5.3 | Section 4; Proposition 4.1, Lemma 4.2 and Theorem 4.3, Corollary 4.4 |
| Section 6; Theorem 6.1, Lemmas 6.2–6.5 | Section 5; Theorem 5.1, Lemmas 5.2–5.5 |
| §6.6 (edit expansion, residual counts, clique loss, balance) | Lemmas 5.6–5.9 |
| Lemmas 6.7, 6.8 | Lemmas 5.10, 5.11 |
| Section 7 | Section 6 |

Every numbered result of the paper is a theorem of the development; the table of files in
`README.md` gives the declaration for each. The statements of the paper were compared with the
Lean statements result by result, and the differences that remain are listed in `README.md`
under "Differences from the paper's proofs".

The rest of this file uses the numbering of the article.

## Definitions and sanity lemmas

| Item | Lean declaration | File | Status |
|---|---|---|---|
| Matching of size `k`, `m_k(G)`, benchmark graph | `IsMatchingOfSize`, `matchCount`, `blockGraph` | `Statement.lean` | done |
| Matchings inside a vertex set, matching polynomial | `matchFam`, `matchPoly`, `blockPoly` | `Basic.lean` | done |
| Coefficients of the matching polynomial | `matchPoly_coeff`, `matchCount_eq_card` | `Basic.lean` | done |
| `m_0 = 1` | `matchCount_zero` | `Basic.lean` | done |
| `m_1 = |E|` | `matchCount_one` | `Basic.lean` | done |
| `m_k = 0` for `2k > |V|` | `matchCount_eq_zero_of_lt` | `Basic.lean` | done |
| Agreement with `SimpleGraph.Subgraph.IsMatching` | `isMatchingOfSize_iff_subgraph` | `Subgraph.lean` | done |
| Benchmark is `d`-regular on `2dr` vertices | `blockGraph_isRegular`, `card_blockGraph_vertices` | `Block.lean` | done |
| Matching polynomial of the benchmark | `matchPoly_blockGraph`, `matchCount_blockGraph_perfect` | `Block.lean` | done |
| Disjoint unions, vertex deletion | `matchPoly_union`, `matchPoly_insert`, `matchPoly_erase` | `Block.lean`, `RealRoots.lean` | done |

## Article statements

| Article | proof.md lines | Content | Lean declaration | File | Status |
|---|---|---|---|---|---|
| §3.1 | 164–170 | Sizes 0, 1, 2 agree | `matchCount_one_of_regular`, `matchCount_two_of_regular`, `matchCount_le_two_eq` | `Block.lean` | done |
| Prop. 3.1 | 172–182 | Perfect matchings, `m_N(G) ≤ (d!)^r` | `matchCount_perfect_le`, `two_log_card_perfFam_le` | `Perfect.lean` | done |
| Lemma 3.2 | 184–196 | Real factors `∏(1 + x_i z)`, `0 ≤ x_i ≤ d²` | `matchPoly_factor`, `matchPoly_factor_of_degree_le` | `RealRoots.lean` | done |
| Lemma 3.3 | 204–217 | Free-degree tails | `OneBlock.sum_free`, `OneBlock.sum_fdeg`, `OneBlock.exchange_nn` | `OneBlock/Exchange.lean` | done |
| Lemma 3.4 | 219–239 | Polynomial dual on a path | `OneBlock.exists_dual` | `OneBlock/Dual.lean` | done |
| Prop. 3.5 | 241–253 | One-block derivative inequality | `oneBlock_coeff_nonneg` | `OneBlock.lean` | done |
| §4.1 | 273–277 | Coefficient extraction on the circle, Fourier criterion | `integral_circleValue`, `coeff_le_of_fourier` | `Fourier.lean` | done |
| §4.1 | 257–286 | Activity law, deficits, saddle (definitions) | `Inst`, `pmean`, `pvar`, `pprob`, `pchar`, `deficit`, `C1`, `IsSaddle` | `Interior/Defs.lean` | done |
| §4.1 | 271 | Size law as a sum of independent trials | `Bernoulli.*`, `Inst.exists_factor_FG`, `Inst.exists_factor_FH` | `Interior/Bernoulli.lean` | done |
| §4.1 | 273, 299 | Saddle exists and is unique | `saddleExists : SaddleExists` (leaf), `saddleUnique` | `Interior/Saddle.lean` | done |
| Lemma 4.2 | 290–299 | Block scale (C.2) | `blockScale : BlockScale` (leaf) | `Interior/BlockScale.lean` | done |
| Lemma 4.2 | 290–304 | Variance at the saddle, bound (C.3) | `saddleVariance`, `charFnBound` | `Interior/Saddle.lean`, `Interior/Results.lean` | done |
| Lemma 4.2 | 290, 305 | Central mass | `centralMass : CentralMass` | `Interior/CentralMass.lean` | done |
| Lemma 4.3 | 307–325 | Deficits above an inverse power | `largeDeficit : LargeDeficit` (leaf) | `Interior/LargeDeficit.lean`, `Interior/LargeDef/`, `Interior/Localization.lean` | done |
| Lemma 4.4 | 336–350 | Rooted-tree expansion | `treeExpansion : TreeExpansion` (shared input) | `Interior/Tree.lean`, `Interior/Tree/` | done |
| Lemma 4.4 | 329–351 | Gap (C.5) | `smallActivityGap : SmallActivityGap` (leaf) | `Interior/SmallActivityGap.lean`, `Interior/Results.lean` | done |
| Lemma 4.4 | 334, 351 | No defect implies equality | `noDefect : NoDefect` (leaf) | `Interior/NoDefect.lean` | done |
| Lemma 4.4 | 353 | Small-activity application | `smallActivity : SmallActivity` (leaf) | `Interior/SmallActivity.lean`, `Interior/Results.lean` | done |
| Lemma 4.5 | 355–400 | Free-neighbour mismatch (C.6) | `mismatch : Mismatch` (leaf) | `Interior/Mismatch.lean`, `Interior/Mismatch/` | done |
| Lemma 4.6 | 402–428 | Bounded-deletion probabilities | `boundedDeletion`, `boundedDeletionEdges` | `Interior/Deletion.lean`, `Interior/Deletion/` | done |
| Lemma 4.7 | 430–452 | Sparse set of bad edges | `sparseBadEdges : SparseBadEdges` (leaf) | `Interior/SparseBadEdges.lean`, `Interior/BadEdges/`, `Interior/Results.lean` | done |
| Lemma 4.8 | 463–471 | Rounding to blocks, deterministic part | `rounding : Rounding` (leaf) | `Interior/Rounding.lean`, `Interior/Round/` | done |
| Lemma 4.8 | 454–461 | Edit stability from Lemmas 4.4–4.8 | `editStability_of` | `Interior/Assembly.lean` | done |
| Lemma 4.9 | 473–521 | Signed edits | `signedEdits : SignedEdits` (leaf) | `Interior/SignedEdits.lean`, `Interior/Edits/`, `Interior/Localization.lean` | done |
| Theorem 4.1 | 523–531 | Interior sizes, from the leaves | `interiorTheorem_of`, `interiorBound_of` | `Interior/Assembly.lean` | done |
| Prop. 5.1 | 535–561 | Each fixed size | `fixedSize : FixedSize` (leaf) | `Interior/FixedSize.lean`, `Interior/Results.lean` | done |
| Theorem 5.2 | 575 | Reference probability, Poisson limit | `poissonMass : PoissonMass` (leaf) | `Interior/PoissonMass.lean`, `Interior/Poisson/Basic.lean` | done |
| Theorem 5.2 | 577–583 | Deficits bounded away from 0 and ∞ | `boundedDeficit : BoundedDeficit` (leaf) | `Interior/BoundedDeficit.lean` | done |
| Theorem 5.2 | 587–595 | Small deficits after labelling | `fewVacanciesEdits : FewVacanciesEdits` (leaf) | `Interior/FewVacanciesEdits.lean`, `Interior/Edits/`, `Interior/Localization.lean` | done |
| Theorem 5.2 | 563–595 | Many blocks, from the leaves | `fixedVacancy_of`, `manyBlocks_of`, `manyBlocksBound_of` | `Interior/Assembly.lean` | done |
| Cor. 5.3 | 597–610 | Localization | `localization` (pinned), `localization_of` | `Interior/Localization.lean`, `Interior/Assembly.lean` | done |
| §6.1 | 612–653 | Definitions: vacancy sum, cells, charges, edits, reveal sums | `matchCount_eq_sum_vacancy`, `tcoef`, `editSeries`, `gapB0`, `coarseDefect`, `revealJ` | `Fixed/Defs.lean` | done |
| Lemma 6.2 | 638–657 | Reveal identity (D.1) and divergence bounds | `revealIdentity : RevealIdentity`, `revealDivergenceBounds : RevealDivergenceBounds` (shared inputs) | `Fixed/Reveal.lean` | done |
| Lemma 6.2 | 688, 727 | Window form of the reveal identity | `revealWindow : RevealWindow` (leaf) | `Fixed/Reveal.lean` | done |
| Lemma 6.2 | 645–665 | Marginal bound (D.2), label cost | `marginalBound : MarginalBound`, `labelCost : LabelCost` (shared inputs) | `Fixed/MarginalBound.lean`, `Fixed/LabelCost.lean` | done |
| Lemma 6.3 | 674–688 | Column bound for the coarse test | `revealColumnBound : RevealColumnBound` (leaf) | `Fixed/RevealColumnBound.lean`, `Fixed/Column/`, `Fixed/Results.lean` | done |
| Lemma 6.3 | 667–688 | Coarse spectral test | `coarseSpectralTest : CoarseSpectralTest` | `Fixed/Assembly.lean`, `Fixed/Results.lean` | done |
| Lemma 6.4 | 694–727 | Label bound for the fine test | `revealLabelBound : RevealLabelBound` (leaf) | `Fixed/RevealLabelBound.lean`, `Fixed/Label/`, `Fixed/FixedParameters.lean` | done |
| Lemma 6.4 | 690–727 | Fine spectral test | `fineSpectralTest : FineSpectralTest` | `Fixed/Assembly.lean`, `Fixed/FixedParameters.lean` | done |
| Lemma 6.5 | 737, 178 | Supported permutations bound the square of the perfect count | `permGePerfSq : PermGePerfSq` (leaf) | `Fixed/PermGePerfSq.lean` | done |
| Lemma 6.5 | 745–753 | Partition from the fourth trace | `partitionOfFourthTrace : PartitionOfFourthTrace` (leaf) | `Fixed/PartitionOfFourthTrace.lean`, `Fixed/Partition/` | done |
| Lemma 6.5 | 729–753 | Partition into near-complete cells, from the leaves | `fourthTrace_of`, `partition_of` | `Fixed/Assembly.lean` | done |
| Lemma 6.6 | 757–763 | Signed edit expansion (D.9) | `editExpansion : EditExpansion` | `Fixed/EditExpansion.lean` | done |
| Lemma 6.6 | 765–783 | Residual bound (D.10), clique loss | `residualBound : ResidualBound` (shared input), `cliqueLoss : CliqueLoss` (leaf) | `Fixed/ResidualBound.lean`, `Fixed/CliqueLoss.lean`, `Fixed/Residual/` | done |
| Lemma 6.6 | 771–789 | Residual asymptotic (D.11) | `residualAsymptotic : ResidualAsymptotic` (leaf) | `Fixed/ResidualAsymptotic.lean`, `Fixed/Residual/` | done |
| Lemma 6.6 | 779, 833 | Balanced model count | `modelCountBalanced : ModelCountBalanced` (leaf) | `Fixed/ModelCountBalanced.lean` | done |
| §6.6 | 793 | Partner-degree reassignment | `partnerDegreeReassign : PartnerDegreeReassign` (leaf) | `Fixed/PartnerDegreeReassign.lean` | done |
| §6.6 | 795–800 | Edit balance (D.12) | `editBalance : EditBalance` | `Fixed/EditBalance.lean` | done |
| Lemma 6.7 | 804–812 | Edit series approximation (D.13) | `editSeriesApprox : EditSeriesApprox` (leaf) | `Fixed/EditSeriesApprox.lean`, `Fixed/Results.lean` | done |
| Lemma 6.7 | 812–827 | Strict loss of the edit series (D.14) | `editSeriesStrictLoss : EditSeriesStrictLoss` (leaf) | `Fixed/EditSeriesStrictLoss.lean`, `Fixed/Loss/`, `Fixed/FixedParameters.lean` | done |
| Lemma 6.8 | 829–837 | First edit scale | `firstEditScale : FirstEditScale` (leaf) | `Fixed/FirstEditScale.lean`, `Fixed/FirstScale/`, `Fixed/Results.lean` | done |
| Theorem 6.1 | 612–841 | Fixed parameters | `fixed_parameters` (pinned), `Fixed.fixedParameters : FixedParameters` | `Fixed/Assembly.lean`, `Fixed/FixedParameters.lean` | done |
| Theorem A (§7) | 843–853 | Theorem A, from Cor. 5.3 and Theorem 6.1 | `upper_matching_of_large_order` (pinned), `upperMatchingOfLargeOrder_of` | `Main.lean`, `Statement.lean` | done |

Theorem A (`upper_matching_of_large_order`, in `Main.lean`) is proved, with `localization`,
`fixed_parameters` and `matchCount_perfect_le`; `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for each of the four.

A fresh clone of `main` builds from scratch (all 114 modules, about five minutes
with the compiled Mathlib in place), and the axiom check gives the same result there.

`Localization` is proved in `Interior/Assembly.lean` from the propositions marked (leaf), which are
stated in `Interior/Statements.lean`. A leaf is `done` when a theorem of that type is on `main`.
Statements with little-oh are sequential: they are about arbitrary sequences of instances.

`FixedParameters` is proved in `Fixed/Assembly.lean` (`fixedParameters_of_cores`) from the
propositions marked (leaf) in the Section 6 rows, stated in `Fixed/Statements.lean` with explicit
quantifiers.

## Differences from the article's proofs

These refer to the article and its numbering. The paper follows the Lean proof in several of
these places; `README.md` lists the differences between the paper and the Lean proofs.

- **One-block polynomial (§3).** The article counts a `j`-matching of `K_{d,d}` as two `j`-sets and
  a bijection. The Lean proof uses the vertex-deletion recursion and the identity
  `K(a+1, b) = K(a, b) + b x K(a, b-1)` for the polynomials of `K_{a,b}`. The perfect count
  `(d!)^r` is read off the top coefficient.
- **Proposition 3.1.** The article squares the count (pairs of perfect matchings give supported
  permutations) and applies the entropy proof of Brègman's bound. The Lean proof shows the general
  inequality `2 log p(S) ≤ ∑_{w ∈ S} log(d_w!)/d_w` for the perfect matchings inside any finite
  vertex set by induction on the set, with the convexity of `x log x` and the concavity of
  `m ↦ log(m!)/m`. No permutation or permanent occurs.
- **Lemma 3.2.** The article uses `Ψ_A(y) = ∑ (-1)^j m_j y^{|A|-2j}`. The Lean proof evaluates the
  matching polynomial at `t` with `t y² = -1` and runs the same induction on the ratios; the
  factorization is obtained by splitting over `ℂ` and descending to `ℝ`. It is stated for induced
  vertex sets with a degree bound; the regular case is a corollary.

- **Lemma 3.4.** The article proves the sign of the dual differences from a determinant expanded
  over rooted forests. The Lean proof solves the recurrence in closed form,
  `f_i = ∑_t C(d-1-i, t) t! x^t μ(d-1-t, d-2-t)` with `μ(a, b)` the matching polynomial of
  `K_{a,b}`, and reads the sign off Pascal's rule.
- **Lemma 3.3 and Proposition 3.5.** The polynomials `A_i` and `T_j` are not formed and there is
  no summation by parts. The Lean proof works with the dual sum over pairs (matching, free vertex),
  moves both halves to sums over a matching, a free vertex and an ordered pair of its free
  neighbours, and symmetrizes; `exchange_nn` is the dual form of `T_0 = 0`, `T_j ≽ 0`.

- **Lemma 4.2.** The moments of the size law are written as `x^j P^{(j)}(x)/P(x)` and shown
  additive over products of polynomials; no probability space is used. The identity
  `x(g² + V) = q` comes from the differential equation `P' + (2d-1) X P' = d² P + X² P''` of the
  block polynomial, and the second identity from its derivative.
- **Lemma 4.5.** The real dual is the polynomial dual of Lemma 3.4 evaluated at `y`, left
  un-normalized, so the last row of (C.7) needs no separate check. The exchange identity is a
  polynomial identity that keeps the triangle term dropped in Section 3.
- **Lemma 6.5 (`PermGePerfSq`).** The article counts `2^q` pairs against `2^q` permutations for
  each union with `q` cycles. The Lean proof is an explicit injection from ordered pairs of perfect
  matchings to supported permutations: on each cycle of the union the least vertex fixes the
  direction.
- **Balanced model count.** No isomorphism with the benchmark is built; the matching polynomial of
  the model is computed as `blockPoly d ^ r` directly.

- **Lemma 4.4, (C.5).** Convergence and exponentiation of the logarithm series are proved by an
  ODE argument (`F exp(-g)` has zero derivative on the disk); the estimates use one termwise bound
  instead of splitting the series at orders 3, 4 and at least 5.
- **Lemma 4.8, rounding.** No normalised matrix, square roots or positive semidefiniteness: one
  inequality `‖d s - 2b‖² ≥ 0` with the contraction `‖A f‖² ≤ d² ‖f‖²` gives `9d/10` common
  neighbours (the article has `4d/5`). The upper bound `5d/4` on class sizes and the equality of
  paired class sizes are not used. The four "for large m" become `0 < d`, `20 b₀ ≤ d`,
  `100 T ≤ d³`, `100 U ≤ d⁴`.
- **Proposition 5.1.** No interpolation `P_u` and no integration: the recurrence
  `j m_j = ∑ c_i m_{j-i}` for both graphs, subtracted and normalised by powers of `M = N d`, gives
  two-sided bounds for `m_j(H) - m_j(G)` by induction on `j`. Neither the equality case of
  Lemma 4.4 nor the low counts of Section 3.1 are used.

- **Lemma 4.2, central mass.** The article proves the limit `p_H √V_H → 1/√(2π)` by dominated
  convergence. The Lean proof gives only the lower bound that is used, with explicit constants
  (`c = 1/40`, `K = 5`): `cos u ≥ 1 - u²/2` and the mean being exactly `k` bound the kernel below
  by `1 - V t²/2` near `0`, and (C.3) bounds the tail; no third moment and no limit.

- **Lemma 4.6.** No explicit coupling: the bound `|∑_X p_S - ∑_X p_{S+v}| ≤ 1 - p_S(v)` is proved
  by induction from a mixture identity, giving a change of at most `l` after `l` deletions (the
  article has `2l`). The switching arguments are replaced by one bijection giving the weight of
  the matchings that contain given edges and miss given vertices, and the vertex recursion.

- **Lemma 6.2, reveal identity.** No random reveal times and no Beta integrals: the identity
  `p (d/dp) E_p F = E_p ∑_{i∈R} (F(R) - F(R∖i))` for product Bernoulli measures turns `J(p)/p` into
  the derivative of a polynomial, and (D.1) is the fundamental theorem of calculus. The uniform
  relative rank is replaced by invariance under a transposition. The scalar inequality behind the
  first divergence bound is proved from two bounds on the logarithm. No degree hypothesis is used.

- **Lemma 6.5, partition from the fourth trace.** Codegrees only, with `c(u,v) = |N(u) ∩ N(v)|` and
  `D_u = ∑_v c(u,v)(d - c(u,v))`: a vertex is good when `32 D_u ≤ d³`, two good vertices have
  `c ≥ 3d/4` or `c < d/4`, and `c ≥ d/2` is an equivalence relation on good vertices. The article
  uses good edges and the relation of sharing a good neighbour. The pairing comes from
  `D_u = ∑_{x,y ∈ N(u)} (d - c(x,y))` and a majority label; the lower bound on class sizes from
  `∑_v c(u,v) = d²`. Everything is double counting in `ℕ`, with explicit constants
  (`C' = 68⌈C⌉`, `d₀ = 1000(⌈C⌉ + 1)(r + 1)`).

- **Theorem 5.2, Poisson limit and bounded deficits.** Explicit bounds for each instance instead
  of limits along subsequences. The factors of `F_H` are indexed by block, so that every vacancy
  probability is at most `s₀/r`. The Poisson limit comes from
  `|∏(1 + (z-1) q_i) - exp((z-1) ∑ q_i)| ≤ 8 ∑ q_i²` on the closed unit disc. For bounded
  deficits no derivative is taken: `D(x/(1+v)) = D(x) + L_H(v) - L_G(v)` with
  `L(v) = ∑ log(1 + v q_j)`, the article's `f(v) = log(1+v) - v/(1+v)` is replaced by
  `g(w) = 2 log(1+w) - log(1+2w)`, and `v = √r`, `v = r^{1/4}` replace "a large fixed `u`". The
  lower bound `η ≤ D` of the statement is not used.

- **Lemma 4.7.** All ordered bad pairs `(u, v)` are counted instead of one orientation per bad
  edge, so the symmetry of the walk count is not needed. Step 1 uses only an injection of the
  excluded tuples into the walks. The Cauchy–Schwarz step is replaced by the pointwise inequality
  `J m ≤ J²/(2μ) + μ m²/2` with `m = min(1, W/d)`; no square roots. Explicit constants:
  `d ≥ 800`, `L = ⌈8P⌉`, `K = 640 P (L+2)²(L+3)²`. Only the edge form of Lemma 4.6 with three
  deleted edges is used.

- **(D.13), edit series approximation.** The number of matchings with `h` changed edges is bounded
  by `binom(|ℰ|, h)` with `|ℰ| ≤ (2C + 2rC + rC²) d`; no bound on changed edges per vertex, so the
  reassignment of line 793 and the first identity of (D.12) are not used here. The truncation at
  a fixed order is replaced by a finite set of orders outside which the exponential series is
  small. Sets `S` with more than `k` edges, absent from the exact expansion, are absorbed in the
  tail.

- **Lemma 4.4, rooted-tree expansion.** No plane trees as objects: the tree count `tl n v anc` is
  defined by recursion on the order, splitting off the first child and its subtree, with a state
  being a vertex and its list of ancestors. The benchmark is not analysed separately: every
  `d`-regular graph is compared with a model count with `d - ⌈h/2⌉` children at depth `h`, which
  the block graph attains exactly because it has no triangle and no defective path. The preorder
  hybrid is replaced by a recursion for the difference, bounded by a potential summed over
  extension paths; orders 3 and 4 come from the same recursion with the top term kept exactly.
  Constants `C₀ = 200000`, `B = 128`.

- **Lemma 6.2, (D.2) and the label cost.** The mean of `1/s_i` is obtained from exchangeability of
  the rows and `ℙ(R ∩ D = ∅) = (1-p)^{|D|}` instead of integrating the binomial expansion; the
  parameters `β, γ` replace `θ` (`pθ = β - γ`). The integral of `J(p)/p` over `[1/2, 1]` is
  bounded directly. Degree threshold `m₀ = 4`. The label cost is proved pointwise,
  `|D| ≤ √(8KV) + 4K`, then one Cauchy–Schwarz inequality; `C₁ = 4`.

- **Lemma 4.3.** The Chebyshev expansion is written in the Joukowski variable
  `s = (α/4)(ζ + ζ⁻¹ - 2)`, `α = 1/8`: `ζ^ℓ P(s)` is a polynomial in `ζ` whose coefficients are
  bounded by its maximum on the unit circle, and `|ζ^{±j} - 1| ≤ (1 + 2σ)^j - 1` replaces the bound
  on `T_j(1 + v) - 1`. Degree `ℓ = ⌈2(A+2) log m⌉` and arc `|t| ≤ ℓ^{-8}` (the article:
  `m^{-1/3}`), so that only natural powers occur; (C.4) reads `|L(it) - D| ≤ 156 D/ℓ²`. The
  vacancy bound uses the mean value theorem on `[x/2, x]`; `V_G ≥ m/30` comes from
  `|φ_G(t)|² ≥ 1 - V_G t²`; the Gaussian integral uses one majorant on `[-π, π]`.

- **Lemma 6.8.** Class sizes: a class has more than `2|E_+|` vertices, so one of them is on no
  added edge, and the vertex identity gives that the partner class has at least `d` vertices;
  the sizes sum to `2dr`, so all are `d`, and then `|E_-| = |E_+|`. The bound `A_- = o(d)` is not
  needed first. The order-zero term is exact (`ModelCountBalanced`). First order: instead of
  `⟨T (1 - Re z^q)⟩ > 0` on a box of the torus, a counting inequality: the words of length `2L`
  with total charge `w ≠ 0` are fewer than those with charge `0`
  (`2N(0) - 2N(w) ≥ ∑_u (n(u) - n(u+w))² ≥ 1`), giving `δ = 1/(2L)!`. Orders at least 2 are
  bounded by all subsets of the changed edges, `(1+y)^{2a} - 1 - 2ay ≤ (2ay)²`.

- **Lemma 6.3, column bound.** No good event: the exact identity
  `1/s = 1/m - (s-m)/m² + (s-m)²/(m² s)`, `m = pd`, with the remainder bounded for `s ≥ 1`, and
  the scalar inequality `(1-T)²/(1+T) ≥ (T-1)²/4 - (T-1)⁴/16` replace "`T_j ≤ 3` on the good
  event"; moments of orders 4, 8, 12 of `s_i - pd` (the article: order 14, Markov and a union
  bound). Even moments come from the exponential moment. No conditioning on the column being
  retained. The matrix inequality is proved in trace form without eigenvalues:
  `tr S(1-S)² ≤ 4‖M - S‖_F²` with `S = MᵗM`, by the Schur test. The constant is absolute,
  `c = 1/128`, and `d₀ = 1`; only `p ∈ [p₀, 1]` is used.

- **Lemma 6.7, (D.14).** The torus integral is replaced by the average over a finite grid of
  roots of unity of order `M = 24r(2|V| + 2L + 1)`, which gives the same coefficients because `M`
  exceeds every exponent; no measure theory. The box is explicit: a fraction `(24r)^{-r}` of the
  grid, on which `T ≥ 1/(2L)!` and `Re z^q ≤ cos(π/(6r))`. The bound on `|W(z)|` is proved by the
  recurrence `W(E) = W(E - v) + ∑_{e ∋ v} w_e W(E - V(e))`, removing vertices one at a time,
  instead of expanding a relaxed product; every vertex gets a factor `1 + ∑_{e ∋ v} w_e`. The
  threshold for high incidence is `d/q` with a constant `q` (the article: `d^{3/4}`). Only the
  edge-count identity of (D.12) is used. `δ` does not depend on `C`.

- **Lemma 6.6, (D.10), (D.11) and clique cells.** (D.10): the count is bounded by the matching
  polynomial at `x = d`, `m_n(K₀ - T) d^n ≤ P(d)`, a product over the pieces (`K_{a,b}` or a
  clique `K_a`), instead of choosing the uncovered vertices and bounding perfect matchings by
  `∏ √(w!)`; no sum over vacancy distributions. The induction over the cells is on fourth powers,
  without choosing orbit representatives of the involution. Clique loss:
  `((2j-1)!!)⁴ (2j+1) ≤ ((2j)!)²`, and a truncation of the edit series at a fixed order. (D.11):
  the exact count is a coefficient of `∏ kPoly(a_p, b_p)`, and `tcoef` comes from the multinomial
  theorem; factorial ratios through logarithms. The bound `(2C + Cr) d` on the number of changed
  edges for an arbitrary involution is proved by counting degrees.

- **Lemma 6.4, label bound.** Uniform in the retention probability on `[p₀, 1/2]` with explicit
  constants, so the final step by Fatou's lemma is not needed; `c` is absolute. The column labels
  are `b_j = μ² f_j` (the article: `∑_i A_ij a_i / e_j`), and everything is measured against
  `X = ∑ P_ij (f_j - a_i)²` with `X ≥ (1 - μ²)d/4 - C - 5κC`. No global good event, union bound
  or moments of order 14: only the event `s_i < pd/2` for each row, bounded by the fourth moment.
  The Hölder interpolation is replaced by `|x| ≥ αx² - (4α³/27)x⁴`. The quadratic form is bounded
  by a second-moment induction on the index set. `δ = 1/10`.

- **Lemma 4.9 and the last step of Theorem 5.2, signed edits.** The residual block estimate is
  proved in squared form, `(dx)^{u+v} K_{d-u,d-v}(x)² ≤ 2^{u+v} K_{d,d}(x)²`, which avoids
  half-integer powers. Removed and added edges are not paired: only their equal number is used,
  so `F_H - F_G = ∑_{e added} L_e - R` with two fixed polynomials (an added edge on one side of a
  block, or between two blocks). (C.14) and (C.15) are derived algebraically with the operator
  `θ_n P = nP - XP'` (`a K_{a-1,b} = θ_a K_{a,b}`), not by the free-set argument. One bound for
  the Fourier integral serves both regimes. Explicit constants: remainder `(4a₀/d)²` under
  `8a₀ ≤ d`, and `η ≥ a₀/(10 d (g+1))`.

## Open `sorry` on work branches

None on `main`.
