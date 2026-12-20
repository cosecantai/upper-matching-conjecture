import UpperMatching.Basic

/-!
# Proposition 2.2: perfect matchings of a regular graph

A `d`-regular graph on `2dr` vertices has at most `(d!)^r` perfect matchings.

The proof given here is a direct induction on the vertex set (in the style of Schrijver's proof
of Brègman's theorem), carried out for perfect matchings of an arbitrary graph: if the subgraph
induced on a finite set `S` has `p > 0` perfect matchings, then

`2 * log p ≤ ∑ w ∈ S, log (d_w !) / d_w`,

where `d_w` is the number of edges inside `S` at `w` (`two_log_card_perfFam_le`).

This is not the route of the paper's proof, which squares the count, injects ordered pairs of
perfect matchings into permutations `σ` with `σ v` adjacent to `v`, and bounds the number of those
by an entropy argument.  Here no permutation and no permanent occurs.  With `p(S)` the number of
perfect matchings inside `S` and `n = |S|`:

* expanding at a vertex `v`, `p(S) = ∑ p(S \ e)` over the `d_v` edges `e` at `v`, and convexity
  of `x log x` gives `p log p ≤ p log d_v + ∑ p(S \ e) log p(S \ e)`
  (`card_mul_log_card_le`);
* summing over `v` and counting by perfect matchings `M`,
  `n p log p ≤ ∑_M (∑_v log d_v + 2 ∑_{e ∈ M} log p(S \ e))`;
* by induction `2 log p(S \ e) ≤ ∑_{w ∉ e} g(d_w - j_e(w))`, where `g m = log (m!) / m` and
  `j_e(w)` is the number of edges at `w` that meet `e`;
* for fixed `M` and `w` the numbers `j_e(w)`, over the edges `e` of `M` not through `w`, add up
  to `d_w - 1` (`sum_card_meet`), and `g` is concave from `1` on (`logFactDiv_concave`), so
  `log d_w + ∑_e g(d_w - j_e(w)) ≤ (n / 2) g(d_w)` (`vertex_bound`).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

/-! ### The function `log (m!) / m` -/

/-- `logFactDiv m = log (m!) / m`, with value `0` at `m = 0`. -/
noncomputable def logFactDiv (m : ℕ) : ℝ := Real.log (m.factorial : ℝ) / (m : ℝ)

lemma mul_logFactDiv (m : ℕ) : (m : ℝ) * logFactDiv m = Real.log (m.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [logFactDiv]
  · have : (m : ℝ) ≠ 0 := by positivity
    rw [logFactDiv]
    field_simp

lemma log_factorial_succ (m : ℕ) :
    Real.log ((m + 1).factorial : ℝ)
      = Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

/-- `2 log m! ≤ m (m+1) log m - m (m-1) log (m+1)`, written for `m + 1`. -/
lemma two_log_factorial_le (m : ℕ) :
    2 * Real.log ((m + 1).factorial : ℝ) ≤
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.log ((m : ℝ) + 1)
        - ((m : ℝ) + 1) * (m : ℝ) * Real.log ((m : ℝ) + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [log_factorial_succ (m + 1)]
    push_cast
    have e1 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    have e2 : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
    rw [e1, e2]
    have h1 : Real.log ((m : ℝ) + 1) + Real.log ((m : ℝ) + 3) ≤
        2 * Real.log ((m : ℝ) + 2) := by
      rw [← Real.log_mul (by positivity) (by positivity), two_mul,
        ← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      nlinarith
    have h2 : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    generalize Real.log ((m : ℝ) + 1) = B at *
    generalize Real.log ((m : ℝ) + 2) = A at *
    generalize Real.log ((m : ℝ) + 3) = C at *
    generalize Real.log ((m + 1).factorial : ℝ) = L at *
    nlinarith

lemma concave_aux (x L a b : ℝ) (hx : 0 < x)
    (h : 2 * L ≤ (x + 1) * (x + 2) * b - (x + 1) * x * a) :
    (a + L) / (x + 2) - L / (x + 1) ≤ L / (x + 1) - (L - b) / x := by
  have key : (L / (x + 1) - (L - b) / x) - ((a + L) / (x + 2) - L / (x + 1))
      = ((x + 1) * (x + 2) * b - (x + 1) * x * a - 2 * L) / (x * (x + 1) * (x + 2)) := by
    field_simp
    ring
  have hnn : 0 ≤ ((x + 1) * (x + 2) * b - (x + 1) * x * a - 2 * L) / (x * (x + 1) * (x + 2)) := by
    apply div_nonneg
    · linarith
    · positivity
  linarith [key, hnn]

/-- The sequence `logFactDiv` is concave from `1` on. -/
lemma logFactDiv_concave (m : ℕ) :
    logFactDiv (m + 3) - logFactDiv (m + 2) ≤ logFactDiv (m + 2) - logFactDiv (m + 1) := by
  have h := two_log_factorial_le (m + 1)
  have e3 := log_factorial_succ (m + 2)
  have e2 := log_factorial_succ (m + 1)
  have E3 : logFactDiv (m + 3) = (Real.log (((m : ℝ) + 1) + 2) +
      Real.log ((m + 1 + 1).factorial : ℝ)) / (((m : ℝ) + 1) + 2) := by
    rw [logFactDiv, show m + 3 = m + 2 + 1 from rfl, e3]
    push_cast
    ring_nf
  have E2 : logFactDiv (m + 2)
      = Real.log ((m + 1 + 1).factorial : ℝ) / (((m : ℝ) + 1) + 1) := by
    rw [logFactDiv]
    push_cast
    ring_nf
  have E1 : logFactDiv (m + 1) = (Real.log ((m + 1 + 1).factorial : ℝ)
      - Real.log (((m : ℝ) + 1) + 1)) / ((m : ℝ) + 1) := by
    rw [logFactDiv, e2]
    push_cast
    ring_nf
  rw [E3, E2, E1]
  apply concave_aux _ _ _ _ (by positivity)
  push_cast at h
  linarith

/-- Increments of `logFactDiv` decrease from `1` on. -/
lemma logFactDiv_step_anti (a k : ℕ) (ha : 1 ≤ a) :
    logFactDiv (a + k + 1) - logFactDiv (a + k) ≤ logFactDiv (a + 1) - logFactDiv a := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h := logFactDiv_concave (a' + k)
    have e1 : a' + 1 + (k + 1) + 1 = a' + k + 3 := by ring
    have e2 : a' + 1 + (k + 1) = a' + k + 2 := by ring
    have e3 : a' + 1 + k + 1 = a' + k + 2 := by ring
    have e4 : a' + 1 + k = a' + k + 1 := by ring
    rw [e1, e2]
    rw [e3, e4] at ih
    linarith

/-- The tangent-line inequality for the concave sequence `logFactDiv`: for `a ≥ 1`,
`logFactDiv a ≤ logFactDiv (a + j) - j * (logFactDiv (a + j) - logFactDiv (a + j - 1))`. -/
lemma logFactDiv_tangent (a j : ℕ) (ha : 1 ≤ a) :
    logFactDiv a ≤
      logFactDiv (a + j) - (j : ℝ) * (logFactDiv (a + j) - logFactDiv (a + j - 1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have e : a + (k + 1) - 1 = a + k := by omega
  rw [e, ← add_assoc]
  clear e hj
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := logFactDiv_step_anti (a + k) 1 (by omega)
    have e1 : a + (k + 1) + 1 = a + k + 1 + 1 := by ring
    have e2 : a + (k + 1) = a + k + 1 := by ring
    rw [e1, e2]
    push_cast at ih ⊢
    nlinarith

/-- `log d + (d - 1) * logFactDiv (d - 1) = d * logFactDiv d` for `d ≥ 1`. -/
lemma log_add_pred_mul_logFactDiv (d : ℕ) (hd : 1 ≤ d) :
    Real.log (d : ℝ) + ((d : ℝ) - 1) * logFactDiv (d - 1) = (d : ℝ) * logFactDiv d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h := mul_logFactDiv m
  rw [mul_logFactDiv, log_factorial_succ]
  simp only [Nat.add_sub_cancel]
  push_cast
  linarith

/-! ### Jensen's inequality for `x log x` -/

/-- `(∑ t) log (∑ t) ≤ (∑ t) log |s| + ∑ t log t` for nonnegative `t`. -/
lemma sum_mul_log_sum_le {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    (∑ i ∈ s, t i) * Real.log (∑ i ∈ s, t i) ≤
      (∑ i ∈ s, t i) * Real.log (s.card : ℝ) + ∑ i ∈ s, t i * Real.log (t i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hT : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg ht
  have hJ := Real.convexOn_mul_log.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := t)
    (fun _ _ => by positivity) (by simp [hc.ne']) (fun i hi => ht i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  rcases hT.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, zero_add]
    exact Finset.sum_nonneg fun i hi => by
      have : t i = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg ht).mp h0.symm i hi
        exact this
      simp [this]
  have hlog : Real.log ((s.card : ℝ)⁻¹ * ∑ i ∈ s, t i)
      = Real.log (∑ i ∈ s, t i) - Real.log (s.card : ℝ) := by
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_inv]
    ring
  rw [hlog] at hJ
  have := mul_le_mul_of_nonneg_left hJ hc.le
  have e1 : (s.card : ℝ) * ((s.card : ℝ)⁻¹ * (∑ i ∈ s, t i)
      * (Real.log (∑ i ∈ s, t i) - Real.log (s.card : ℝ)))
      = (∑ i ∈ s, t i) * (Real.log (∑ i ∈ s, t i) - Real.log (s.card : ℝ)) := by
    field_simp
  have e2 : (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, t i * Real.log (t i))
      = ∑ i ∈ s, t i * Real.log (t i) := by
    field_simp
  rw [e1, e2] at this
  linarith

/-! ### Perfect matchings of an induced subgraph -/

variable {V : Type*} (G : SimpleGraph V)

/-- The perfect matchings of the subgraph of `G` induced on `S`: the matchings inside `S`
that cover `S`. -/
noncomputable def perfFam (S : Finset V) : Finset (Finset (Sym2 V)) :=
  (matchFam G S).filter fun M => cover M = S

/-- The edges of `G` inside `S` at the vertex `v`. -/
noncomputable def edgesAt (S : Finset V) (v : V) : Finset (Sym2 V) :=
  (edgesIn G S).filter fun e => v ∈ e

variable {G}

lemma mem_perfFam {S : Finset V} {M : Finset (Sym2 V)} :
    M ∈ perfFam G S ↔ M ∈ matchFam G S ∧ cover M = S := by
  rw [perfFam, Finset.mem_filter]

lemma mem_edgesAt {S : Finset V} {v : V} {e : Sym2 V} :
    e ∈ edgesAt G S v ↔ e ∈ edgesIn G S ∧ v ∈ e := by
  rw [edgesAt, Finset.mem_filter]

lemma filter_mem_eq_filter_edgesAt {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S)
    (v : V) : (M.filter fun e => v ∈ e) = (edgesAt G S v).filter fun e => e ∈ M := by
  ext e
  simp only [Finset.mem_filter, mem_edgesAt, mem_edgesIn]
  constructor
  · rintro ⟨he, hv⟩
    exact ⟨⟨(mem_matchFam.mp hM).1 e he, hv⟩, he⟩
  · rintro ⟨⟨_, hv⟩, he⟩
    exact ⟨he, hv⟩

/-- In a perfect matching of `S` exactly one edge contains a given vertex of `S`. -/
lemma card_filter_mem_eq_one {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ perfFam G S)
    {v : V} (hv : v ∈ S) : (M.filter fun e => v ∈ e).card = 1 := by
  obtain ⟨hM1, hM2⟩ := mem_perfFam.mp hM
  rw [Finset.card_eq_one]
  have hvc : v ∈ cover M := hM2 ▸ hv
  obtain ⟨e, he, hve⟩ := mem_cover.mp hvc
  refine ⟨e, ?_⟩
  ext f
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hvf⟩
    by_contra hne
    exact (mem_matchFam.mp hM1).2 f hf e he hne v hvf hve
  · rintro rfl
    exact ⟨he, hve⟩

/-- Removing an edge from a perfect matching of `S` gives a perfect matching of the rest. -/
lemma erase_mem_perfFam {S : Finset V} {M : Finset (Sym2 V)} {e : Sym2 V}
    (hM : M ∈ perfFam G S) (he : e ∈ M) : M.erase e ∈ perfFam G (S \ e.toFinset) := by
  obtain ⟨hM1, hM2⟩ := mem_perfFam.mp hM
  obtain ⟨h1, h2⟩ := mem_matchFam.mp hM1
  rw [mem_perfFam, mem_matchFam]
  refine ⟨⟨fun f hf => ?_, fun f hf f' hf' => ?_⟩, ?_⟩
  · rw [Finset.mem_erase] at hf
    refine ⟨(h1 f hf.2).1, fun v hv => ?_⟩
    rw [Finset.mem_sdiff, Sym2.mem_toFinset]
    exact ⟨(h1 f hf.2).2 v hv, fun hve => h2 f hf.2 e he hf.1 v hv hve⟩
  · exact h2 f (Finset.mem_of_mem_erase hf) f' (Finset.mem_of_mem_erase hf')
  · ext v
    rw [mem_cover, Finset.mem_sdiff, Sym2.mem_toFinset, ← hM2, mem_cover]
    constructor
    · rintro ⟨f, hf, hvf⟩
      rw [Finset.mem_erase] at hf
      exact ⟨⟨f, hf.2, hvf⟩, fun hve => h2 f hf.2 e he hf.1 v hvf hve⟩
    · rintro ⟨⟨f, hf, hvf⟩, hve⟩
      exact ⟨f, Finset.mem_erase.mpr ⟨fun h => hve (h ▸ hvf), hf⟩, hvf⟩

/-- Adding an edge inside `S` to a perfect matching of the rest gives a perfect matching of
`S`. -/
lemma insert_mem_perfFam {S : Finset V} {M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ edgesIn G S) (hM : M ∈ perfFam G (S \ e.toFinset)) :
    insert e M ∈ perfFam G S ∧ e ∉ M := by
  obtain ⟨hM1, hM2⟩ := mem_perfFam.mp hM
  obtain ⟨h1, h2⟩ := mem_matchFam.mp hM1
  obtain ⟨heG, heS⟩ := mem_edgesIn.mp he
  have hdisj : ∀ f ∈ M, ∀ v, v ∈ f → v ∉ e := by
    intro f hf v hv
    have := (h1 f hf).2 v hv
    rw [Finset.mem_sdiff, Sym2.mem_toFinset] at this
    exact this.2
  have heM : e ∉ M := by
    intro heM
    induction e using Sym2.ind with
    | _ a b => exact hdisj _ heM a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)
  refine ⟨?_, heM⟩
  rw [mem_perfFam, mem_matchFam]
  refine ⟨⟨fun f hf => ?_, fun f hf f' hf' hne v hv hv' => ?_⟩, ?_⟩
  · rw [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · exact ⟨heG, heS⟩
    · exact ⟨(h1 f hf).1, fun v hv => (Finset.mem_sdiff.mp ((h1 f hf).2 v hv)).1⟩
  · rw [Finset.mem_insert] at hf hf'
    rcases hf with rfl | hf
    · rcases hf' with rfl | hf'
      · exact hne rfl
      · exact hdisj f' hf' v hv' hv
    · rcases hf' with rfl | hf'
      · exact hdisj f hf v hv hv'
      · exact h2 f hf f' hf' hne v hv hv'
  · ext v
    rw [mem_cover]
    constructor
    · rintro ⟨f, hf, hvf⟩
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact heS v hvf
      · exact (Finset.mem_sdiff.mp ((h1 f hf).2 v hvf)).1
    · intro hvS
      by_cases hve : v ∈ e
      · exact ⟨e, Finset.mem_insert_self e M, hve⟩
      · have hv' : v ∈ cover M := by
          rw [hM2, Finset.mem_sdiff, Sym2.mem_toFinset]
          exact ⟨hvS, hve⟩
        obtain ⟨f, hf, hvf⟩ := mem_cover.mp hv'
        exact ⟨f, Finset.mem_insert_of_mem hf, hvf⟩

/-- The perfect matchings of `S` through a given edge `e` correspond to the perfect matchings
of `S` minus the two ends of `e`. -/
lemma card_filter_mem_perfFam {S : Finset V} {e : Sym2 V} (he : e ∈ edgesIn G S) :
    ((perfFam G S).filter fun M => e ∈ M).card = (perfFam G (S \ e.toFinset)).card := by
  apply Finset.card_nbij' (fun M => M.erase e) (fun M => insert e M)
  · intro M hM
    rw [Finset.mem_coe, Finset.mem_filter] at hM
    exact erase_mem_perfFam hM.1 hM.2
  · intro M hM
    rw [Finset.mem_coe] at hM
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨(insert_mem_perfFam he hM).1, Finset.mem_insert_self e M⟩
  · intro M hM
    rw [Finset.mem_coe, Finset.mem_filter] at hM
    exact Finset.insert_erase hM.2
  · intro M hM
    rw [Finset.mem_coe] at hM
    exact Finset.erase_insert (insert_mem_perfFam he hM).2

/-- Double counting pairs (perfect matching, its edge at `v`). -/
lemma sum_perfFam_sum_filter (S : Finset V) (v : V) (F : Sym2 V → ℝ) :
    ∑ M ∈ perfFam G S, ∑ e ∈ M.filter (fun e => v ∈ e), F e
      = ∑ e ∈ edgesAt G S v, ((perfFam G (S \ e.toFinset)).card : ℝ) * F e := by
  calc ∑ M ∈ perfFam G S, ∑ e ∈ M.filter (fun e => v ∈ e), F e
      = ∑ M ∈ perfFam G S, ∑ e ∈ edgesAt G S v, if e ∈ M then F e else 0 := by
        refine Finset.sum_congr rfl fun M hM => ?_
        rw [filter_mem_eq_filter_edgesAt (mem_perfFam.mp hM).1, Finset.sum_filter]
    _ = ∑ e ∈ edgesAt G S v, ∑ M ∈ perfFam G S, if e ∈ M then F e else 0 :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_filter, Finset.sum_const, card_filter_mem_perfFam (mem_edgesAt.mp he).1,
          nsmul_eq_mul]

/-- Expansion of the number of perfect matchings at a vertex. -/
lemma card_perfFam_eq_sum {S : Finset V} {v : V} (hv : v ∈ S) :
    ((perfFam G S).card : ℝ)
      = ∑ e ∈ edgesAt G S v, ((perfFam G (S \ e.toFinset)).card : ℝ) := by
  have h := sum_perfFam_sum_filter (G := G) S v (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finset.sum_const, card_filter_mem_eq_one hM hv]
  simp

/-- The convexity step at one vertex. -/
lemma card_mul_log_card_le {S : Finset V} {v : V} (hv : v ∈ S) :
    ((perfFam G S).card : ℝ) * Real.log ((perfFam G S).card : ℝ) ≤
      ∑ M ∈ perfFam G S, (Real.log ((edgesAt G S v).card : ℝ)
        + ∑ e ∈ M.filter (fun e => v ∈ e),
            Real.log ((perfFam G (S \ e.toFinset)).card : ℝ)) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_perfFam_sum_filter,
    card_perfFam_eq_sum hv]
  exact sum_mul_log_sum_le _ _ fun _ _ => Nat.cast_nonneg _

/-- Each edge of a matching inside `S` is counted from its two ends. -/
lemma sum_sum_filter_mem {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S)
    (F : Sym2 V → ℝ) :
    ∑ v ∈ S, ∑ e ∈ M.filter (fun e => v ∈ e), F e = ∑ e ∈ M, 2 * F e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (S.filter fun v => v ∈ e) = e.toFinset := by
    ext v
    rw [Finset.mem_filter, Sym2.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨((mem_matchFam.mp hM).1 e he).2 v h, h⟩⟩
  rw [this, card_toFinset_of_mem_matchFam hM he]
  norm_num

lemma sum_sum_sdiff_comm (S : Finset V) (M : Finset (Sym2 V)) (H : Sym2 V → V → ℝ) :
    ∑ e ∈ M, ∑ w ∈ S \ e.toFinset, H e w
      = ∑ w ∈ S, ∑ e ∈ M.filter (fun e => w ∉ e), H e w := by
  apply Finset.sum_comm'
  intro e w
  rw [Finset.mem_sdiff, Sym2.mem_toFinset, Finset.mem_filter]
  tauto

/-- The edges at `w` that survive the removal of the ends of `e`. -/
lemma edgesAt_sdiff (S : Finset V) (e : Sym2 V) (w : V) :
    edgesAt G (S \ e.toFinset) w = (edgesAt G S w).filter fun f => ∀ x ∈ f, x ∉ e := by
  ext f
  simp only [mem_edgesAt, mem_edgesIn, Finset.mem_filter, Finset.mem_sdiff, Sym2.mem_toFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨h1, fun v hv => (h2 v hv).1⟩, h3⟩, fun v hv => (h2 v hv).2⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, fun v hv => ⟨h2 v hv, h4 v hv⟩⟩, h3⟩

lemma card_edgesAt_sdiff_add (S : Finset V) (e : Sym2 V) (w : V) :
    (edgesAt G (S \ e.toFinset) w).card
      + ((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card = (edgesAt G S w).card := by
  rw [edgesAt_sdiff, Finset.card_filter_add_card_filter_not]

/-- An edge `f` at `w` that is not in the perfect matching `M` meets exactly one edge of `M`
not through `w`; the edge of `M` at `w` meets none. -/
lemma card_filter_meet {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ perfFam G S) {w : V}
    {f : Sym2 V} (hf : f ∈ edgesAt G S w) :
    ((M.filter fun e => w ∉ e).filter fun e => ¬ ∀ x ∈ f, x ∉ e).card
      = if f ∈ M then 0 else 1 := by
  obtain ⟨hM1, hM2⟩ := mem_perfFam.mp hM
  obtain ⟨h1, h2⟩ := mem_matchFam.mp hM1
  obtain ⟨hfS, hwf⟩ := mem_edgesAt.mp hf
  obtain ⟨hfG, hfS'⟩ := mem_edgesIn.mp hfS
  split_ifs with hfM
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    rw [Finset.mem_filter] at he
    rw [not_not]
    intro x hxf hxe
    have hne : e ≠ f := fun h => he.2 (h ▸ hwf)
    exact h2 e he.1 f hfM hne x hxe hxf
  · obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hwf
    have hadj : G.Adj w x := hfG
    have hwx : w ≠ x := hadj.ne
    have hxS : x ∈ S := hfS' x (Sym2.mem_mk_right w x)
    have hxc : x ∈ cover M := hM2 ▸ hxS
    obtain ⟨e0, he0, hxe0⟩ := mem_cover.mp hxc
    have hwe0 : w ∉ e0 := by
      intro hwe0
      have : e0 = s(w, x) := (Sym2.mem_and_mem_iff hwx).mp ⟨hwe0, hxe0⟩
      exact hfM (this ▸ he0)
    rw [Finset.card_eq_one]
    refine ⟨e0, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨he, hwe⟩, hmeet⟩
      push Not at hmeet
      obtain ⟨y, hyf, hye⟩ := hmeet
      rcases Sym2.mem_iff.mp hyf with rfl | rfl
      · exact absurd hye hwe
      · by_contra hne
        exact h2 e he e0 he0 hne y hye hxe0
    · rintro rfl
      exact ⟨⟨he0, hwe0⟩, fun h => h x (Sym2.mem_mk_right w x) hxe0⟩

/-- Over the edges `e` of a perfect matching not through `w`, the numbers of edges at `w`
destroyed by removing `e` add up to the degree of `w` minus one. -/
lemma sum_card_meet {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ perfFam G S) {w : V}
    (hw : w ∈ S) :
    ∑ e ∈ M.filter (fun e => w ∉ e),
        ((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card + 1
      = (edgesAt G S w).card := by
  have h1 : ∑ e ∈ M.filter (fun e => w ∉ e),
        ((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card
      = ((edgesAt G S w).filter fun f => f ∉ M).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [← Finset.card_filter, card_filter_meet hM hf]
    simp
  have h2 : ((edgesAt G S w).filter fun f => f ∈ M).card = 1 := by
    rw [← filter_mem_eq_filter_edgesAt (mem_perfFam.mp hM).1, card_filter_mem_eq_one hM hw]
  rw [h1, ← h2, add_comm, Finset.card_filter_add_card_filter_not]

/-- The inequality at one vertex `w` and one perfect matching `M`. -/
lemma vertex_bound {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ perfFam G S) {w : V}
    (hw : w ∈ S) :
    Real.log ((edgesAt G S w).card : ℝ)
        + ∑ e ∈ M.filter (fun e => w ∉ e), logFactDiv (edgesAt G (S \ e.toFinset) w).card
      ≤ (M.card : ℝ) * logFactDiv (edgesAt G S w).card := by
  set d := (edgesAt G S w).card with hd
  have hsum := sum_card_meet hM hw
  rw [← hd] at hsum
  have hd1 : 1 ≤ d := by omega
  have hcount : (M.filter fun e => w ∉ e).card + 1 = M.card := by
    rw [← card_filter_mem_eq_one hM hw, add_comm, Finset.card_filter_add_card_filter_not]
  have hterm : ∀ e ∈ M.filter (fun e => w ∉ e),
      logFactDiv (edgesAt G (S \ e.toFinset) w).card ≤ logFactDiv d
        - (((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card : ℝ)
          * (logFactDiv d - logFactDiv (d - 1)) := by
    intro e he
    have hadd := card_edgesAt_sdiff_add (G := G) S e w
    rw [← hd] at hadd
    have hle : ((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card + 1 ≤ d := by
      rw [← hsum]
      exact Nat.add_le_add_right (Finset.single_le_sum
        (f := fun e => ((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card)
        (fun _ _ => Nat.zero_le _) he) 1
    have ht := logFactDiv_tangent (edgesAt G (S \ e.toFinset) w).card
      ((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card (by omega)
    rw [hadd] at ht
    exact ht
  have hS := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
    ← Nat.cast_sum] at hS
  have e1 : ((∑ e ∈ M.filter (fun e => w ∉ e),
      ((edgesAt G S w).filter fun f => ¬ ∀ x ∈ f, x ∉ e).card : ℕ) : ℝ)
      = (d : ℝ) - 1 := by
    rw [← hsum]
    push_cast
    ring
  have e2 : (((M.filter fun e => w ∉ e).card : ℕ) : ℝ) = (M.card : ℝ) - 1 := by
    rw [← hcount]
    push_cast
    ring
  rw [e1, e2] at hS
  have e3 := log_add_pred_mul_logFactDiv d hd1
  nlinarith

/-- **Perfect matchings of an induced subgraph.**  If the subgraph induced on `S` has `p > 0`
perfect matchings then `2 log p ≤ ∑ w ∈ S, log (d_w !) / d_w`, where `d_w` is the number of
edges inside `S` at `w`. -/
theorem two_log_card_perfFam_le (S : Finset V) (hpos : 0 < (perfFam G S).card) :
    2 * Real.log ((perfFam G S).card : ℝ) ≤ ∑ w ∈ S, logFactDiv (edgesAt G S w).card := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hle : (perfFam G (∅ : Finset V)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro M hM M' hM'
      have h := two_mul_card_le (mem_perfFam.mp hM).1
      have h' := two_mul_card_le (mem_perfFam.mp hM').1
      rw [Finset.card_empty] at h h'
      have e : M = ∅ := Finset.card_eq_zero.mp (by omega)
      have e' : M' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [e, e']
    have h1 : (perfFam G (∅ : Finset V)).card = 1 := by omega
    simp [h1]
  have hn : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hne.card_pos
  have hp0 : (0 : ℝ) < ((perfFam G S).card : ℝ) := by exact_mod_cast hpos
  set R : ℝ := ∑ w ∈ S, logFactDiv (edgesAt G S w).card with hR
  -- the bound for one perfect matching
  have hM : ∀ M ∈ perfFam G S,
      ∑ v ∈ S, (Real.log ((edgesAt G S v).card : ℝ)
        + ∑ e ∈ M.filter (fun e => v ∈ e),
            Real.log ((perfFam G (S \ e.toFinset)).card : ℝ)) ≤ (S.card : ℝ) / 2 * R := by
    intro M hM
    obtain ⟨hM1, hM2⟩ := mem_perfFam.mp hM
    have hcard : (S.card : ℝ) = 2 * (M.card : ℝ) := by
      have := card_cover hM1
      rw [hM2] at this
      exact_mod_cast this
    rw [Finset.sum_add_distrib, sum_sum_filter_mem hM1]
    have hIH : ∀ e ∈ M, 2 * Real.log ((perfFam G (S \ e.toFinset)).card : ℝ) ≤
        ∑ w ∈ S \ e.toFinset, logFactDiv (edgesAt G (S \ e.toFinset) w).card := by
      intro e he
      apply ih
      · apply Finset.sdiff_ssubset
        · intro v hv
          exact ((mem_matchFam.mp hM1).1 e he).2 v (Sym2.mem_toFinset.mp hv)
        · rw [← Finset.card_pos, card_toFinset_of_mem_matchFam hM1 he]
          norm_num
      · exact Finset.card_pos.mpr ⟨_, erase_mem_perfFam hM he⟩
    calc ∑ v ∈ S, Real.log ((edgesAt G S v).card : ℝ)
          + ∑ e ∈ M, 2 * Real.log ((perfFam G (S \ e.toFinset)).card : ℝ)
        ≤ ∑ v ∈ S, Real.log ((edgesAt G S v).card : ℝ)
          + ∑ e ∈ M, ∑ w ∈ S \ e.toFinset,
              logFactDiv (edgesAt G (S \ e.toFinset) w).card :=
          add_le_add le_rfl (Finset.sum_le_sum hIH)
      _ = ∑ w ∈ S, (Real.log ((edgesAt G S w).card : ℝ)
            + ∑ e ∈ M.filter (fun e => w ∉ e),
                logFactDiv (edgesAt G (S \ e.toFinset) w).card) := by
          rw [sum_sum_sdiff_comm, Finset.sum_add_distrib]
      _ ≤ ∑ w ∈ S, (M.card : ℝ) * logFactDiv (edgesAt G S w).card :=
          Finset.sum_le_sum fun w hw => vertex_bound hM hw
      _ = (S.card : ℝ) / 2 * R := by
          rw [← Finset.mul_sum, hcard]
          ring
  have h1 : (S.card : ℝ) * (((perfFam G S).card : ℝ) * Real.log ((perfFam G S).card : ℝ)) ≤
      ∑ M ∈ perfFam G S, ∑ v ∈ S, (Real.log ((edgesAt G S v).card : ℝ)
        + ∑ e ∈ M.filter (fun e => v ∈ e),
            Real.log ((perfFam G (S \ e.toFinset)).card : ℝ)) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => card_mul_log_card_le hv
  have h2 := h1.trans (Finset.sum_le_sum hM)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (S.card : ℝ) * ((perfFam G S).card : ℝ)
        * (2 * Real.log ((perfFam G S).card : ℝ))
      ≤ (S.card : ℝ) * ((perfFam G S).card : ℝ) * R := by
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-! ### Regular graphs -/

/-- In a graph on `2N` vertices the matchings with `N` edges are the perfect matchings. -/
lemma filter_card_eq_perfFam [Fintype V] {N : ℕ} (hV : Fintype.card V = 2 * N) :
    ((matchFam G Finset.univ).filter fun M => M.card = N) = perfFam G Finset.univ := by
  ext M
  rw [Finset.mem_filter, mem_perfFam]
  refine and_congr_right fun hM => ?_
  have hc := card_cover hM
  constructor
  · intro h
    apply Finset.eq_univ_of_card
    rw [hc, h, hV]
  · intro h
    rw [h, Finset.card_univ, hV] at hc
    omega

/-- The edges at `w` are counted by the degree. -/
lemma card_edgesAt_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (edgesAt G Finset.univ w).card = G.degree w := by
  rw [← G.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [mem_edgesAt, mem_edgesIn, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  simp

/-- Proposition 2.2: perfect matchings. -/
theorem matchCount_perfect_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) :
    matchCount G (d * r) ≤ d.factorial ^ r := by
  rw [matchCount_eq_card, filter_card_eq_perfFam (by rw [hV, mul_assoc])]
  rcases Nat.eq_zero_or_pos (perfFam G Finset.univ).card with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  have hmain := two_log_card_perfFam_le (G := G) Finset.univ hpos
  have hdeg : ∀ w, (edgesAt G Finset.univ w).card = d := fun w =>
    (card_edgesAt_univ G w).trans (hreg w)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, hV, nsmul_eq_mul] at hmain
  have h2 : ((2 * d * r : ℕ) : ℝ) * logFactDiv d
      = 2 * ((r : ℝ) * Real.log (d.factorial : ℝ)) := by
    rw [← mul_logFactDiv d]
    push_cast
    ring
  rw [h2] at hmain
  have h3 : Real.log ((perfFam G Finset.univ).card : ℝ)
      ≤ Real.log ((d.factorial ^ r : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow]
    linarith
  have hp0 : (0 : ℝ) < ((perfFam G Finset.univ).card : ℝ) := by exact_mod_cast hpos
  have h4 := (Real.log_le_log_iff hp0 (by positivity)).mp h3
  exact_mod_cast h4

/-- Proposition 2.2 in the form of `Statement.lean`. -/
theorem matchCountPerfectLe : MatchCountPerfectLe :=
  fun _ _ G _ d r hreg hV => matchCount_perfect_le G d r hreg hV

end UpperMatching
