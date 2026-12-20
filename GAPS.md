# Gaps

Entries for steps of the informal proof that are wrong, unclear, or need an unstated
hypothesis. Each entry: article section and line, `proof.md` line, the exact claim, why it
fails or what is missing, a minimal example if there is one, and the repair if found.

## Open

None.

## To check while formalizing (editorial notes from the study's release record)

None.

## Closed

Steps where the informal proof leaves a hypothesis or a case unstated. Each was filled in the
Lean proof; no statement of the article changes.

- **Section 3.2, `proof.md` line 190.** The identity `R_{A,v} = y - ∑ 1/R_{A-v,w}` needs
  `Ψ_{A-v}(y) ≠ 0`. The nonvanishing is carried in the same induction as the ratio bound
  (`RealRoots.lean`).
- **Lemma 4.4, `proof.md` line 351.** "The path through the given edge proves this for any
  nontrivial pair" needs the two outer vertices to be distinct, which uses `T = 0` (a common
  neighbour of the ends of an edge is a triangle), and the independence of each side also uses
  `T = 0` (`Interior/NoDefect.lean`).
- **Lemma 4.3, `proof.md` line 315.** The bound `O(m)` for the continuation on `|s| ≤ 1/4` uses
  `D ≤ log m` (the case `D ≥ log m` is treated separately, `LargeDef.C1_of_large`); the
  hypothesis is in force there but not repeated.
- **Lemma 4.4, `proof.md` lines 343–347.** The bound of `|c_h - a|` by the number of disagreeing
  ancestors needs a case split when `⌈h/2⌉ > d` (`Tree.dl_le_Xc`); and the last edge of the chain
  contributes `U - R` with `0 ≤ R ≤ 6dT`, not exactly `U` (`Tree.sgnSum_three_sum`), which the
  `O(dT)` term of the statement covers.
- **Lemma 4.4, `proof.md` lines 329–334.** The analytic continuation of `D` to the disk is used
  only through a logarithm `w` of `F_H(x e^{it}) / F_G(x e^{it})` with `|w - D(x)| ≤ C |t| D(x)`;
  the statement `C5` is written in that form.
- **Lemma 4.6, `proof.md` line 420.** The induction for the coupling closes only if the coupling
  is the identity on the event that `v` is free; the construction has this property but it is not
  stated as the inductive invariant. The Lean proof carries the sharper bound
  `1 - p_S(v)` through the induction (`Deletion.sum_freeProb_insert`).
- **Lemma 4.7, `proof.md` line 440.** Among the excluded tuples the coincidence `t = z` is not
  ruled out by `tz ∉ E(G)` and has to be removed as well; the count "at least `d⁴/80`" holds for
  `d ≥ 800` (`BadEdges.geo_count`).
- **Lemma 4.7, `proof.md` line 444.** After the exchange the vertex `s` may gain `z` as well as
  `w`; the bound `W'_{st} ≥ 1/(L+3)²` still holds since `c'_s ≤ L+2`, `c'_t ≤ L+1`
  (`BadEdges.exchange_bound`).
- **Lemma 4.8, `proof.md` line 471.** Distinctness of the vertices of the three-edge paths: the
  ends being different uses that no class is paired with itself, not only that distinct classes
  are disjoint (`Round.not_rel_gn`).
- **Lemma 4.8, `proof.md` line 458.** "For some `y`, `Δ(y) ≤ D(x)/log 2`": the mean value theorem
  on `[Y/2, Y]` gives `Δ(y) ≤ 2 D(x)`, which is what the assembly uses. "`x ≥ ρ/d` eventually"
  uses that `d/x` is polynomially bounded as well as that `1/d` is negligible
  (`editStability_of`).
- **Lemma 4.9, `proof.md` lines 503–515 and 592.** Hypotheses hidden in "eventually": the
  same-side case divides by `d - 1` (no such edge exists when `d = 1`); `gq - V ≥ gd/3` and the
  lower bound for `η` need `q - 1 ≥ d/3`, i.e. `d ≥ 6` and `2g ≤ d`; the remainder bound needs
  `8a₀ ≤ d`. All hold eventually in both regimes (`Edits.core`, `Edits.exists_core`).
- **Theorem 4.1, `proof.md` lines 525–530.** "`D(x) ≥ c₃/d⁴`" needs `d x ≥ ρ`, `d ≥ 1`,
  `T + U ≥ 1` and `ρ ≤ 1`; "`k = rq` exceeds `m` eventually" needs `q ≥ min(1/2, ρ/4) d`, `r ≥ 1`
  and `d ≥ m²` (`saddle_scale` in `Interior/Assembly.lean`).
- **Theorem 5.2, `proof.md` line 573.** "A subsequence with constant `s`" is replaced by a finite
  maximum over the values of `s` below the threshold (`manyBlocks_of`).
- **Lemma 6.5, `proof.md` line 737.** The step needs `perm(A) ≥ pm²`, which is the proposition
  `PermGePerfSq`; "exactly `2r` eigenvalues near `±1`" is used only as "at least `2r`".
- **Lemma 6.6, `proof.md` lines 757–763.** With truncated subtraction the expansion (D.9) is
  restricted to matchings of at most `k` changed edges (`EditExpansion`).
- **Lemma 6.6, clique case.** It needs `|E₋| = O(d)`, which comes from regularity and the edge
  count; `CliqueLoss` assumes regularity and the cell structure.
- **Lemma 6.2, `proof.md` lines 649 and 665, "real column labels".** The identity
  `D = ∑ (U - Q)(f_j - g_i)` holds pointwise for real labels depending on the column only; it
  uses `s_i ≥ 1` for `i ∈ R` (the permutation is supported). `LabelCost` is stated and proved for
  a fixed `f : W → ℝ` with `|f_j| ≤ 1` (`Label0.labelD_eq`).
- **Lemma 6.2, `proof.md` line 663.** The formula for `θ_i` divides by `d_i - 1`, and
  "`θ_i ≤ 1/2` eventually" is proved for `d_i ≥ 4`; `MarginalBound` has the degree threshold
  `m₀ = 4`.
- **Lemma 6.4, `proof.md` lines 694–727, uniformity in the retention probability.** The text
  proves `J(p) ≥ c` for each fixed `p` and concludes by Fatou's lemma. `RevealLabelBound` is
  proved uniformly on `[p₀, 1/2]` with explicit constants bounded on that interval.
- **Lemma 6.4, `proof.md` line 704.** "At least half of the permutations, eventually" needs `μ²`
  bounded away from `1/2` and the energy large compared with `B`; here `δ = 1/10` and
  `X > 1536(|B| + 1)`.
- **Lemma 6.4, `proof.md` line 721.** `|1/s_i - 1/(pd)| ≤ 2|s_i - pd|/(pd)²` holds off the event
  `s_i < pd/2`, and the second-moment bound needs `pd ≥ 1` and `C² ≤ d`; both are in `d₀`.
- **Lemma 6.6, `proof.md` lines 765 and 775, "S of size h".** The bounds (D.10) and (D.11) hold
  for matchings of `h` changed edges, not for arbitrary sets of `h` edges (a star with `h` edges
  has `h + 1` ends and the count is larger by a factor of order `d^{h-1}`). `ResidualBound` and
  `ResidualAsymptotic` are stated and proved for vertex sets with `2h` elements, which is what
  the later proofs use.
- **Lemma 6.6, `proof.md` line 783.** "For fixed `h` the clique improvement is a uniform factor
  `o(1)`" covers bounded `h` only; the series over `h` is truncated at a fixed order
  (`Residual.weighted_exp_sum_le`).
- **Lemma 6.7, `proof.md` line 819, "still allows arbitrary subsets away from high-incidence
  vertices".** The relaxed family is the subsets of `E₀ ∪ ⋃_v E_v` with at most one edge from each
  `E_v`. The Lean proof does not use this expansion: it bounds the weighted matching polynomial
  by a vertex recurrence (`Loss.norm_mpoly_le_exp`).
- **Lemma 6.7, `proof.md` line 821.** `1 - m_v ≥ γ/2` needs `d ≥ 8rC`; it is in the threshold `d₀`
  of `EditSeriesStrictLoss`.
- **Lemma 6.8, `proof.md` line 835.** "By the same box as above" asserts the strict positivity of
  the first-order coefficient without proof in place; it is proved for every nonzero charge by
  a counting inequality (`FirstScale.tcoef_add_le`).
- **Section 6.6, `proof.md` line 793.** A moved vertex ends with `d/(2r) - O(1)` partner
  neighbours, so the bound `d/(4r)` needs `d ≥ 16 r C`; the threshold in `PartnerDegreeReassign`
  covers it (`Reassign.exists_reassign`).
- **Corollary 5.3, `proof.md` line 604.** "By M.0 and the zero convention" does not cover
  `k = N`; that case uses Proposition 3.1 (`localization_of_bounds`).
