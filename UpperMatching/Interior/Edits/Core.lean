import UpperMatching.Interior.Edits.Paired

/-!
# Lemma 4.9: the deterministic estimate for one instance

`proof.md`, lines 477–521.  Let `H` be a copy of the benchmark labelled on the vertices of `G`,
with `a₀ = |E(G) \ E(H)|` and `8 a₀ ≤ d`.  At an activity `x > 0`:

* `split_paired`: `F_H - F_G = ∑_{e ∈ E(G) \ E(H)} L_e - R`, where `L_e` is the contribution of
  the added edge `e` paired with a removed edge and `R` collects the terms of the signed
  expansion with at least two changed edges (the numbers of added and removed edges are equal,
  `card_added_comm`);
* `pair_cases`: each `L_e` is `L2 d r` or `L3 d r`;
* `rem_bound`: equation (C.13), `|R(x e^{it})| ≤ (4 a₀ / d)² F_H(x)`;
* `core`: with `η = ∑_e L_e(x) / F_H(x) ≥ a₀ min(η₂, η₃)`,

  `|δ(x) - η| ≤ (4 a₀/d)²` and
  `(1 - δ(x)) |φ_H(x, t) - φ_G(x, t)| ≤ η β(t) + 2 (4 a₀/d)²` for every `t`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical Real

namespace UpperMatching

namespace Edits

/-! ### Subsets with at least two elements -/

/-- `∑_{T ⊆ s, |T| ≥ 2} y^{|T|} ≤ (|s| y)²` when `|s| y ≤ 1`. -/
lemma sum_pow_card_le {α : Type*} [DecidableEq α] (s : Finset α) {y : ℝ} (hy : 0 ≤ y)
    (hs : (s.card : ℝ) * y ≤ 1) :
    ∑ T ∈ s.powerset.filter (fun T => 2 ≤ T.card), y ^ T.card ≤ ((s.card : ℝ) * y) ^ 2 := by
  have hall : ∑ T ∈ s.powerset, y ^ T.card = (1 + y) ^ s.card := by
    have h := Finset.prod_one_add (f := fun _ : α => y) s
    simp only [Finset.prod_const] at h
    exact h.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not s.powerset (fun T => T.card < 2)
    (fun T => y ^ T.card)
  have hge : s.powerset.filter (fun T => ¬ T.card < 2)
      = s.powerset.filter (fun T => 2 ≤ T.card) :=
    Finset.filter_congr fun T _ => not_lt
  have hnot : (∅ : Finset α) ∉ s.image fun e => ({e} : Finset α) := by
    rw [Finset.mem_image]
    rintro ⟨e, -, he⟩
    exact Finset.singleton_ne_empty e he
  rw [hge, powerset_filter_card_lt_two, Finset.sum_insert hnot,
    Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h), hall] at hsplit
  simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one, Finset.sum_const,
    nsmul_eq_mul] at hsplit
  have h0 : 0 ≤ (s.card : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) hy
  have h1 : (1 + y) ^ s.card ≤ Real.exp ((s.card : ℝ) * y) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) _
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := (s.card : ℝ) * y)
    (by rw [abs_of_nonneg h0]; exact hs)
  have h3 := (abs_le.mp h2).2
  linarith

/-! ### The paired contributions and the remainder -/

section Graphs

variable {V : Type*} [Fintype V]

lemma matchPoly_coeff_nonneg (G : SimpleGraph V) (S : Finset V) (j : ℕ) :
    0 ≤ (matchPoly G S).coeff j := by
  rw [matchPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun M _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

lemma abs_eps_le (G H : SimpleGraph V) (e : Sym2 V) : |((eps G H e : ℚ) : ℝ)| ≤ 1 := by
  unfold eps ind
  split_ifs <;> norm_num

/-- The number of edges, as a matching count. -/
lemma matchCount_one_eq_filter (G : SimpleGraph V) :
    matchCount G 1 = (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet).card := by
  rw [matchCount_one]
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Two graphs with the same number of edges: as many edges are added as removed. -/
lemma card_added_comm {G H : SimpleGraph V} (h : matchCount G 1 = matchCount H 1) :
    (added G H).card = (added H G).card := by
  rw [matchCount_one_eq_filter, matchCount_one_eq_filter] at h
  have h1 : ∀ G H : SimpleGraph V, added G H
      = (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet)
        \ (Finset.univ.filter fun e : Sym2 V => e ∈ H.edgeSet) := by
    intro G H
    ext e
    simp [mem_added]
  rw [h1 G H, h1 H G]
  exact Finset.card_sdiff_comm h

lemma norm_circleValue_sign1 (G H : SimpleGraph V) (e : Sym2 V) {x : ℝ} (hx : 0 < x)
    (t : ℝ) : ‖circleValue ((C (eps G H e) * X).map (algebraMap ℚ ℝ)) x t‖ ≤ x := by
  have h2 : (C (eps G H e) * X : ℚ[X]).map (algebraMap ℚ ℝ) = C ((eps G H e : ℚ) : ℝ) * X := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_ratCast]
  rw [h2, Bernoulli.circleValue_mul, circleValue_C, ← pow_one (X : ℝ[X]), circleValue_X_pow,
    pow_one, norm_mul, norm_mul, norm_exp_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx]
  exact mul_le_of_le_one_left hx.le (abs_eps_le G H e)

/-- On the circle `|z| = x` a product of signed changes times `z^{|T|}` is at most `x^{|T|}`. -/
lemma norm_circleValue_sign (G H : SimpleGraph V) (T : Finset (Sym2 V)) {x : ℝ} (hx : 0 < x)
    (t : ℝ) :
    ‖circleValue ((∏ e ∈ T, (C (eps G H e) * X)).map (algebraMap ℚ ℝ)) x t‖ ≤ x ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [circleValue]
  | insert e T he ih =>
    rw [Finset.prod_insert he, Polynomial.map_mul, Bernoulli.circleValue_mul, norm_mul,
      Finset.card_insert_of_notMem he, pow_succ, mul_comm]
    exact mul_le_mul ih (norm_circleValue_sign1 G H e hx t) (norm_nonneg _) (pow_nonneg hx.le _)

/-- The terms of the signed expansion with at least two changed edges. -/
noncomputable def remq (G H : SimpleGraph V) : ℚ[X] :=
  ∑ T ∈ (editFam G H).filter (fun T => 2 ≤ T.card),
    (∏ e ∈ T, (C (eps G H e) * X)) * matchPoly H (Finset.univ \ cover T)

/-- The contribution of the added edge `e`, paired with a removed edge. -/
noncomputable def pairq (d r : ℕ) (H : SimpleGraph V) (e : Sym2 V) : ℚ[X] :=
  X * (kPoly (d - 1) (d - 1) * blockPoly d ^ (r - 1)) - X * matchPoly H (Finset.univ \ e.toFinset)

variable {G H : SimpleGraph V} {d r : ℕ} (φ : H ≃g blockGraph d r)

include φ

/-- `F_H - F_G = ∑_{e added} L_e - R`. -/
lemma split_paired (h1 : matchCount G 1 = matchCount H 1) :
    matchPoly H Finset.univ - matchPoly G Finset.univ
      = ∑ e ∈ added G H, pairq d r H e - remq G H := by
  have hB : ∀ e ∈ added H G, matchPoly H (Finset.univ \ e.toFinset)
      = kPoly (d - 1) (d - 1) * blockPoly d ^ (r - 1) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_added] at he
      rw [Sym2.toFinset_mk_eq]
      exact resid_cross φ he.1
  rw [expansion_split G H, Finset.sum_congr rfl hB, Finset.sum_const, ← card_added_comm h1,
    remq]
  simp only [pairq, Finset.sum_sub_distrib, Finset.sum_const, Finset.mul_sum, nsmul_eq_mul]
  ring

/-- Each paired contribution is `L2` or `L3`. -/
lemma pair_cases {e : Sym2 V} (he : e ∈ added G H) :
    ((pairq d r H e).map (algebraMap ℚ ℝ) = L2 d r ∧ 1 ≤ r) ∨
      ((pairq d r H e).map (algebraMap ℚ ℝ) = L3 d r ∧ 2 ≤ r) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_added] at he
    have huv : u ≠ v := by
      have h : G.Adj u v := he.1
      exact h.ne
    have hnadj : ¬ H.Adj u v := he.2
    rw [adj_iff φ] at hnadj
    by_cases hb : blk φ u = blk φ v
    · left
      have hs : isL φ u = isL φ v := by
        by_contra hs
        exact hnadj ⟨hb, hs⟩
      refine ⟨?_, (blk φ u).pos⟩
      rw [pairq, Sym2.toFinset_mk_eq, resid_same φ huv hb hs]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      rw [L2]
      simp only [kR, blockR]
      ring
    · right
      have hr : 2 ≤ r := by
        by_contra hr
        have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.mpr (by omega)
        exact hb (Subsingleton.elim _ _)
      refine ⟨?_, hr⟩
      have hpow : blockPoly d ^ (r - 1) = blockPoly d ^ (r - 2) * blockPoly d := by
        rw [← pow_succ]; congr 1; omega
      rw [pairq, Sym2.toFinset_mk_eq, resid_diff φ hb, hpow]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      rw [L3]
      simp only [kR, blockR]
      ring

/-- **Equation (C.13)**: on the circle `|z| = x` the terms with at least two changed edges are
at most `(4 a₀ / d)² F_H(x)`. -/
lemma rem_bound {a₀ : ℕ} (ha : (added G H).card = a₀) (hb : (added H G).card = a₀)
    (had : 8 * a₀ ≤ d) (hd : 0 < d) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖circleValue ((remq G H).map (algebraMap ℚ ℝ)) x t‖
      ≤ (4 * (a₀ : ℝ) / d) ^ 2 * (blockR d).eval x ^ r := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB0 : 0 < (blockR d).eval x := Inst.blockR_eval_pos d hx.le
  have hcard : (added G H ∪ added H G).card = 2 * a₀ := by
    rw [Finset.card_union_of_disjoint (disjoint_added G H), ha, hb]; ring
  -- one term
  have hterm : ∀ T ∈ (editFam G H).filter (fun T => 2 ≤ T.card),
      ‖circleValue (((∏ e ∈ T, (C (eps G H e) * X))
          * matchPoly H (Finset.univ \ cover T)).map (algebraMap ℚ ℝ)) x t‖
        ≤ (2 / (d : ℝ)) ^ T.card * (blockR d).eval x ^ r := by
    intro T hT
    rw [Finset.mem_filter] at hT
    have hTtop := editFam_subset_top G H hT.1
    have hTsub : T ⊆ added G H ∪ added H G := (mem_editFam.mp hT.1).1
    have hTc : T.card ≤ 2 * a₀ := hcard ▸ Finset.card_le_card hTsub
    have hcov : (cover T).card = 2 * T.card := card_cover hTtop
    have hres := resid_bound φ (cover T) hcov (by rw [hcov]; omega) hx.le
    set mp : ℝ[X] := (matchPoly H (Finset.univ \ cover T)).map (algebraMap ℚ ℝ) with hmp
    have hmp0 : ∀ j, 0 ≤ mp.coeff j := fun j => by
      rw [hmp, Polynomial.coeff_map, eq_ratCast]
      exact_mod_cast matchPoly_coeff_nonneg H _ j
    have hmpx : 0 ≤ mp.eval x := (eval_map_matchPoly_pos H _ hx.le).le
    have hsign := norm_circleValue_sign G H T hx t
    rw [Polynomial.map_mul, Bernoulli.circleValue_mul, norm_mul]
    have hmpn := norm_circleValue_le mp hmp0 hx.le t
    have hxp : 0 ≤ x ^ T.card := pow_nonneg hx.le _
    have hdiv : x ^ T.card * mp.eval x ≤ (2 / (d : ℝ)) ^ T.card * (blockR d).eval x ^ r := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd' _)]
      calc x ^ T.card * mp.eval x * (d : ℝ) ^ T.card
          = ((d : ℝ) * x) ^ T.card * mp.eval x := by rw [mul_pow]; ring
        _ ≤ 2 ^ T.card * (blockR d).eval x ^ r := hres
    exact (mul_le_mul hsign hmpn (norm_nonneg _) hxp).trans hdiv
  -- the sum
  have hy : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
  have hsy : (((added G H ∪ added H G).card : ℕ) : ℝ) * (2 / (d : ℝ)) ≤ 1 := by
    rw [hcard, ← mul_div_assoc, div_le_one hd']
    have : ((8 * a₀ : ℕ) : ℝ) ≤ d := by exact_mod_cast had
    push_cast at this ⊢
    linarith
  have hsum := sum_pow_card_le (added G H ∪ added H G) hy hsy
  have hsub : (editFam G H).filter (fun T => 2 ≤ T.card)
      ⊆ (added G H ∪ added H G).powerset.filter (fun T => 2 ≤ T.card) := by
    intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨Finset.mem_powerset.mpr (mem_editFam.mp hT.1).1, hT.2⟩
  rw [remq, Polynomial.map_sum, circleValue_sum]
  calc ‖∑ T ∈ (editFam G H).filter (fun T => 2 ≤ T.card),
          circleValue (((∏ e ∈ T, (C (eps G H e) * X))
            * matchPoly H (Finset.univ \ cover T)).map (algebraMap ℚ ℝ)) x t‖
      ≤ ∑ T ∈ (editFam G H).filter (fun T => 2 ≤ T.card),
          (2 / (d : ℝ)) ^ T.card * (blockR d).eval x ^ r :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ∑ T ∈ (added G H ∪ added H G).powerset.filter (fun T => 2 ≤ T.card),
          (2 / (d : ℝ)) ^ T.card * (blockR d).eval x ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ =>
          mul_nonneg (pow_nonneg hy _) (pow_nonneg hB0.le _)
    _ = (∑ T ∈ (added G H ∪ added H G).powerset.filter (fun T => 2 ≤ T.card),
          (2 / (d : ℝ)) ^ T.card) * (blockR d).eval x ^ r := by rw [Finset.sum_mul]
    _ ≤ (((added G H ∪ added H G).card : ℝ) * (2 / (d : ℝ))) ^ 2 * (blockR d).eval x ^ r :=
        mul_le_mul_of_nonneg_right hsum (pow_nonneg hB0.le _)
    _ = (4 * (a₀ : ℝ) / d) ^ 2 * (blockR d).eval x ^ r := by
        rw [hcard]; push_cast; ring

end Graphs

/-! ### The estimate for one instance -/

/-- **The deterministic part of Lemma 4.9** (`proof.md`, lines 477–521).  For a copy `H'` of the
benchmark labelled on the vertices of `G` with `a₀` added edges, `8 a₀ ≤ d`, and an activity
`x > 0`, there is `η ≥ a₀ min(η₂, η₃)` with `|δ(x) - η| ≤ (4 a₀/d)²` and
`(1 - δ(x)) |φ_H(x, t) - φ_G(x, t)| ≤ η β(t) + 2 (4 a₀/d)²` for every `t`. -/
theorem core (Γ : Inst) {H' : SimpleGraph Γ.V} (φ : H' ≃g blockGraph Γ.d Γ.r) {a₀ : ℕ}
    (ha : (added Γ.G H').card = a₀) (had : 8 * a₀ ≤ Γ.d) (hd : 2 ≤ Γ.d) {x : ℝ} (hx : 0 < x) :
    ∃ η : ℝ, (a₀ : ℝ) * min (eta2 Γ.d x) (eta3 Γ.d x) ≤ η ∧
      |Γ.relDeficit x - η| ≤ (4 * (a₀ : ℝ) / Γ.d) ^ 2 ∧
      ∀ t : ℝ, Γ.FG.eval x / Γ.FH.eval x * ‖pchar Γ.FH x t - pchar Γ.FG x t‖
        ≤ η * beta Γ.d Γ.r x t + 2 * (4 * (a₀ : ℝ) / Γ.d) ^ 2 := by
  have h1 : matchCount Γ.G 1 = matchCount H' 1 := by
    have hG := matchCount_one_of_regular Γ.G Γ.d Γ.r Γ.hreg Γ.hV
    have hB := matchCount_one_of_regular (blockGraph Γ.d Γ.r) Γ.d Γ.r
      (blockGraph_isRegular _ _) (card_blockGraph_vertices _ _)
    have hH : (matchCount H' 1 : ℚ) = (matchCount (blockGraph Γ.d Γ.r) 1 : ℚ) := by
      rw [← matchPoly_coeff, ← matchPoly_coeff, matchPoly_label φ, matchPoly_blockGraph]
    have hH' : matchCount H' 1 = matchCount (blockGraph Γ.d Γ.r) 1 := by exact_mod_cast hH
    rw [hG, hH', hB]
  have hb : (added H' Γ.G).card = a₀ := by rw [← card_added_comm h1, ha]
  have hd0 : 0 < Γ.d := by omega
  have hFH : Γ.FH = blockR Γ.d ^ Γ.r := Γ.FH_eq_pow
  have hFHx : 0 < Γ.FH.eval x := Γ.FH_eval_pos hx.le
  have hFGx : 0 < Γ.FG.eval x := Γ.FG_eval_pos hx.le
  have hFHe : Γ.FH.eval x = (blockR Γ.d).eval x ^ Γ.r := by rw [hFH, eval_pow]
  have hBpow : 0 ≤ (blockR Γ.d).eval x ^ Γ.r := pow_nonneg (Inst.blockR_eval_pos _ hx.le).le _
  set L0 : ℝ[X] := ∑ e ∈ added Γ.G H', (pairq Γ.d Γ.r H' e).map (algebraMap ℚ ℝ) with hL0
  set Rm : ℝ[X] := (remq Γ.G H').map (algebraMap ℚ ℝ) with hRm
  have hid : Γ.FH - Γ.FG = L0 - Rm := by
    have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (split_paired φ h1)
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_sum, matchPoly_label φ] at h
    exact h
  have hdom : ∀ t, Dom Γ.FH x t (beta Γ.d Γ.r x t) L0 := fun t =>
    Dom.sum _ _ fun e he => by
      rcases pair_cases φ he with ⟨h, hr⟩ | ⟨h, hr⟩
      · rw [h, hFH]; exact dom_L2 hd hr hx t
      · rw [h, hFH]; exact dom_L3 hd0 hr hx t
  have hval : (a₀ : ℝ) * min (eta2 Γ.d x) (eta3 Γ.d x) * Γ.FH.eval x ≤ L0.eval x := by
    rw [hL0, Polynomial.eval_finsetSum]
    have hc : (a₀ : ℝ) * min (eta2 Γ.d x) (eta3 Γ.d x) * Γ.FH.eval x
        = ∑ _e ∈ added Γ.G H', min (eta2 Γ.d x) (eta3 Γ.d x) * Γ.FH.eval x := by
      rw [Finset.sum_const, ha, nsmul_eq_mul]; ring
    rw [hc]
    refine Finset.sum_le_sum fun e he => ?_
    rcases pair_cases φ he with ⟨h, hr⟩ | ⟨h, hr⟩
    · rw [h, eval_L2 hd hr hx, hFHe]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hBpow
    · rw [h, eval_L3 hd0 hr hx, hFHe]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hBpow
  have hrem : ∀ t, ‖circleValue Rm x t‖ ≤ (4 * (a₀ : ℝ) / Γ.d) ^ 2 * Γ.FH.eval x := fun t => by
    rw [hFHe]; exact rem_bound φ ha hb had hd0 hx t
  have hremx : |Rm.eval x| ≤ (4 * (a₀ : ℝ) / Γ.d) ^ 2 * Γ.FH.eval x := by
    have h := hrem 0
    rwa [circleValue_zero_right, Complex.norm_real, Real.norm_eq_abs] at h
  have hidx : Γ.FH.eval x - Γ.FG.eval x = L0.eval x - Rm.eval x := by
    have h := congrArg (fun P : ℝ[X] => P.eval x) hid
    simpa using h
  set ρ₀ : ℝ := (4 * (a₀ : ℝ) / Γ.d) ^ 2 with hρ₀
  set fh : ℝ := Γ.FH.eval x with hfh
  set fg : ℝ := Γ.FG.eval x with hfg
  set l0 : ℝ := L0.eval x with hl0
  set rm : ℝ := Rm.eval x with hrm
  refine ⟨l0 / fh, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hFHx]; exact hval
  · have h : Γ.relDeficit x - l0 / fh = -(rm / fh) := by
      rw [Inst.relDeficit, ← hfh, ← hfg]
      field_simp
      linarith
    rw [h, abs_neg, abs_div, abs_of_pos hFHx, div_le_iff₀ hFHx]
    exact hremx
  · intro t
    have hcv : circleValue Γ.FG x t
        = circleValue Γ.FH x t - circleValue L0 x t + circleValue Rm x t := by
      have h := congrArg (fun P : ℝ[X] => circleValue P x t) hid
      simp only [circleValue_sub] at h
      linear_combination -h
    have hfhC : ((fh : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hFHx.ne'
    have hfgC : ((fg : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hFGx.ne'
    have hc : ((fh : ℝ) : ℂ) - ((fg : ℝ) : ℂ) = ((l0 : ℝ) : ℂ) - ((rm : ℝ) : ℂ) := by
      exact_mod_cast hidx
    have hφG : pchar Γ.FG x t
        = (((fh : ℝ) : ℂ) * pchar Γ.FH x t - circleValue L0 x t + circleValue Rm x t)
          / ((fg : ℝ) : ℂ) := by
      rw [pchar, hcv, circleValue_eq_mul_pchar hFHx.ne']
    have hkey : (((fg / fh : ℝ)) : ℂ) * (pchar Γ.FH x t - pchar Γ.FG x t)
        = ((circleValue L0 x t - ((l0 : ℝ) : ℂ) * pchar Γ.FH x t)
            + ((rm : ℝ) : ℂ) * pchar Γ.FH x t - circleValue Rm x t) / ((fh : ℝ) : ℂ) := by
      rw [hφG]
      push_cast
      field_simp
      linear_combination (-(pchar Γ.FH x t)) * hc
    have hφ1 : ‖pchar Γ.FH x t‖ ≤ 1 :=
      norm_pchar_le_one Γ.FH Γ.FH_coeff_nonneg hx.le hFHx t
    have hnorm : fg / fh * ‖pchar Γ.FH x t - pchar Γ.FG x t‖
        = ‖(((fg / fh : ℝ)) : ℂ) * (pchar Γ.FH x t - pchar Γ.FG x t)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hFGx hFHx)]
    rw [hnorm, hkey, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hFHx,
      div_le_iff₀ hFHx]
    have hD := (hdom t).2
    have hR := hrem t
    have hrmφ : ‖((rm : ℝ) : ℂ) * pchar Γ.FH x t‖ ≤ ρ₀ * fh := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |rm| * ‖pchar Γ.FH x t‖ ≤ |rm| * 1 :=
            mul_le_mul_of_nonneg_left hφ1 (abs_nonneg _)
        _ ≤ ρ₀ * fh := by rw [mul_one]; exact hremx
    calc ‖(circleValue L0 x t - ((l0 : ℝ) : ℂ) * pchar Γ.FH x t)
          + ((rm : ℝ) : ℂ) * pchar Γ.FH x t - circleValue Rm x t‖
        ≤ ‖(circleValue L0 x t - ((l0 : ℝ) : ℂ) * pchar Γ.FH x t)
            + ((rm : ℝ) : ℂ) * pchar Γ.FH x t‖ + ‖circleValue Rm x t‖ := norm_sub_le _ _
      _ ≤ ‖circleValue L0 x t - ((l0 : ℝ) : ℂ) * pchar Γ.FH x t‖
            + ‖((rm : ℝ) : ℂ) * pchar Γ.FH x t‖ + ‖circleValue Rm x t‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ l0 * beta Γ.d Γ.r x t + ρ₀ * fh + ρ₀ * fh := add_le_add (add_le_add hD hrmφ) hR
      _ = (l0 / fh * beta Γ.d Γ.r x t + 2 * ρ₀) * fh := by
          field_simp
          ring

end Edits

end UpperMatching
