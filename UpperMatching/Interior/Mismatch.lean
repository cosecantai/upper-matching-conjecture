import UpperMatching.Interior.Statements
import UpperMatching.Interior.Mismatch.Dual
import UpperMatching.Interior.Mismatch.Exchange

/-!
# Lemma 4.5: the quantitative mismatch bound (`proof.md`, C.4, lines 355–400)

`mismatch : Mismatch`: for a `d`-regular graph on `2 d r` vertices and a real activity
`0 < y ≤ d`, `E W ≤ 200 d (d/y)² Δ(y)`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace MismatchAux

open OneBlock

/-! ### The block polynomial at a real activity -/

lemma aeval_mu (a b : ℕ) (y : ℝ) :
    aeval y (mu a b) = ∑ k ∈ Finset.range (a + 1),
      ((a.choose k : ℝ) * (b.choose k : ℝ) * (k.factorial : ℝ)) * y ^ k := by
  simp [mu, map_sum]

/-- `g ≥ 1/2` for `y ≤ d` (`proof.md`, line 392), in the form `b(y) ≤ 2 d (b(y) - y b'(y)/d)`. -/
lemma block_le_two_mul {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 ≤ y) (hyd : y ≤ d) :
    aeval y (blockPoly d) ≤ 2 * d * aeval y (cPoly d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [blockPoly_eq_mu, cPoly, aeval_mu, aeval_mu, Nat.add_sub_cancel]
  have hB : ∑ k ∈ Finset.range (n + 1 + 1),
        (((n + 1).choose k : ℝ) * ((n + 1).choose k : ℝ) * (k.factorial : ℝ)) * y ^ k
      = ∑ k ∈ Finset.range (n + 1),
          (((n + 1).choose k : ℝ) * ((n + 1).choose k : ℝ) * (k.factorial : ℝ)) * y ^ k
        + ((n + 1).factorial : ℝ) * y ^ (n + 1) := by
    rw [Finset.sum_range_succ]
    simp
  have hnn : ∀ k ∈ Finset.range (n + 1 + 1),
      0 ≤ (((n + 1).choose k : ℝ) * (n.choose k : ℝ) * (k.factorial : ℝ)) * y ^ k :=
    fun k _ => by positivity
  have h1 : ∑ k ∈ Finset.range (n + 1),
        (((n + 1).choose k : ℝ) * ((n + 1).choose k : ℝ) * (k.factorial : ℝ)) * y ^ k
      ≤ ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 1 + 1),
          (((n + 1).choose k : ℝ) * (n.choose k : ℝ) * (k.factorial : ℝ)) * y ^ k := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_succ _))
        fun k hk _ => mul_nonneg (Nat.cast_nonneg _) (hnn k hk))
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : (n + 1).choose k ≤ (n + 1) * n.choose k := by
      have h := Nat.choose_mul_succ_eq n k
      have h2 : (n + 1).choose k ≤ (n + 1).choose k * (n + 1 - k) :=
        Nat.le_mul_of_pos_right _ (by omega)
      calc (n + 1).choose k ≤ (n + 1).choose k * (n + 1 - k) := h2
        _ = (n + 1) * n.choose k := by rw [← h, mul_comm]
    have hreal : ((n + 1).choose k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast hnat
    have hw : (0 : ℝ) ≤ ((n + 1).choose k : ℝ) * (k.factorial : ℝ) * y ^ k := by positivity
    calc (((n + 1).choose k : ℝ) * ((n + 1).choose k : ℝ) * (k.factorial : ℝ)) * y ^ k
        = ((n + 1).choose k : ℝ) * (((n + 1).choose k : ℝ) * (k.factorial : ℝ) * y ^ k) := by
          ring
      _ ≤ (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ))
            * (((n + 1).choose k : ℝ) * (k.factorial : ℝ) * y ^ k) :=
          mul_le_mul_of_nonneg_right hreal hw
      _ = ((n + 1 : ℕ) : ℝ)
            * ((((n + 1).choose k : ℝ) * (n.choose k : ℝ) * (k.factorial : ℝ)) * y ^ k) := by
          ring
  have h2 : ((n + 1).factorial : ℝ) * y ^ (n + 1)
      ≤ ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 1 + 1),
          (((n + 1).choose k : ℝ) * (n.choose k : ℝ) * (k.factorial : ℝ)) * y ^ k := by
    have hs := Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega : n < n + 1 + 1))
    rw [Nat.choose_succ_self_right, Nat.choose_self] at hs
    have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hn0)
    rw [Nat.factorial_succ]
    push_cast
    have hw : (0 : ℝ) ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) * y ^ n := by positivity
    have hyd' : y ≤ (n : ℝ) + 1 := by exact_mod_cast hyd
    calc ((n : ℝ) + 1) * (n.factorial : ℝ) * y ^ (n + 1)
        = (((n : ℝ) + 1) * (n.factorial : ℝ) * y ^ n) * y := by ring
      _ ≤ (((n : ℝ) + 1) * (n.factorial : ℝ) * y ^ n) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hyd' hw
      _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) * 1 * (n.factorial : ℝ) * y ^ n) := by ring
  rw [hB]
  linarith

lemma aeval_blockPoly (d : ℕ) (y : ℝ) : aeval y (blockPoly d) = (blockR d).eval y := by
  rw [blockR, eval_map_algebraMap]

lemma aeval_derivative_blockPoly (d : ℕ) (y : ℝ) :
    aeval y (derivative (blockPoly d)) = (derivative (blockR d)).eval y := by
  rw [blockR, derivative_map, eval_map_algebraMap]

/-! ### The real dual (`proof.md`, lines 367–371 and 388–399) -/

/-- The recurrence (C.7) for the values at `y` of the dual polynomials of Lemma 3.4
(not normalized by `b(y)`). -/
lemma real_dual (d : ℕ) (y : ℝ) (f : ℕ → ℚ[X])
    (hrec : ∀ i, i ≤ d →
      ((d - i : ℕ) : ℚ[X]) * f i - X * (i : ℚ[X]) * ((i : ℚ[X]) - 1) * f (i - 1)
        = pPoly d - (i : ℚ[X]) * cPoly d) :
    (d : ℝ) * aeval y (f 0) = aeval y (pPoly d) ∧
    ∀ i, i + 1 ≤ d →
      ((d : ℝ) - (i + 1)) * aeval y (f (i + 1)) - y * (i + 1) * i * aeval y (f i)
        = aeval y (pPoly d) - (i + 1) * aeval y (cPoly d) := by
  constructor
  · have h := congrArg (aeval y) (hrec 0 (Nat.zero_le d))
    simpa using h
  · intro i hi
    have h := congrArg (aeval y) (hrec (i + 1) hi)
    simp only [map_sub, map_mul, map_natCast, aeval_X, Nat.add_sub_cancel, map_one] at h
    rw [Nat.cast_sub hi] at h
    push_cast at h
    linear_combination h

/-- The lower bound for the differences of the dual:
`f_k(y) - f_{k+1}(y) ≥ b(y) y / (100 d³ (k+1) (k+2))`. -/
lemma real_dual_diff {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) (hyd : y ≤ d) (f : ℕ → ℚ[X])
    (hrec : ∀ i, i ≤ d →
      ((d - i : ℕ) : ℚ[X]) * f i - X * (i : ℚ[X]) * ((i : ℚ[X]) - 1) * f (i - 1)
        = pPoly d - (i : ℚ[X]) * cPoly d) :
    ∀ k, k + 2 ≤ d →
      (blockR d).eval y * y / (100 * (d : ℝ) ^ 3) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
        ≤ aeval y (f k) - aeval y (f (k + 1)) := by
  obtain ⟨h0, hS⟩ := real_dual d y f hrec
  have hB := block_le_two_mul hd hy.le hyd
  rw [aeval_blockPoly] at hB
  have hBpos : 0 < (blockR d).eval y := Inst.blockR_eval_pos d hy.le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : 0 ≤ (blockR d).eval y * y / (d : ℝ) ^ 2 := by positivity
  have hF := dual_lower hd hy hyd h0 hS (ε := (blockR d).eval y / (8 * (d : ℝ) ^ 2))
    (by positivity) (by
      have e : 4 * (d : ℝ) * ((blockR d).eval y / (8 * (d : ℝ) ^ 2))
          = (blockR d).eval y / (2 * d) := by
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      linarith)
  refine diff_lower hy hyd h0 hS hF (by positivity) ?_
  have e1 : 3 * (d : ℝ) * ((blockR d).eval y * y / (100 * (d : ℝ) ^ 3))
      = 3 / 100 * ((blockR d).eval y * y / (d : ℝ) ^ 2) := by
    field_simp
  have e2 : 2 * y * ((blockR d).eval y / (8 * (d : ℝ) ^ 2))
      = 1 / 4 * ((blockR d).eval y * y / (d : ℝ) ^ 2) := by
    field_simp
    ring
  rw [e1, e2]
  linarith

/-! ### One matched edge -/

section Graph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma cfn_comm (M : Finset (Sym2 V)) (u v : V) : cfn G M u v = cfn G M v u := by
  ext w
  rw [mem_cfn, mem_cfn]
  tauto

lemma card_cfn_le_left (M : Finset (Sym2 V)) (u v : V) : (cfn G M u v).card ≤ fdeg G M u :=
  Finset.card_le_card fun _ hw => mem_fnb.mpr ⟨(mem_cfn.mp hw).1, (mem_cfn.mp hw).2.2⟩

lemma card_cfn_le_right (M : Finset (Sym2 V)) (u v : V) : (cfn G M u v).card ≤ fdeg G M v :=
  Finset.card_le_card fun _ hw => mem_fnb.mpr ⟨(mem_cfn.mp hw).2.1, (mem_cfn.mp hw).2.2⟩

/-- A matched vertex has a covered neighbour, so at most `d - 1` free neighbours. -/
lemma fdeg_succ_le {d : ℕ} (hdeg : ∀ u, (nb G u).card = d) {M : Finset (Sym2 V)}
    (hM : M ∈ matchFam G Finset.univ) {u v : V} (h : s(u, v) ∈ M) : fdeg G M u + 1 ≤ d := by
  have h1 := card_cnb hdeg M u
  have h2 := fdeg_le hdeg M u
  have hv : v ∈ cnb G M u :=
    mem_cnb.mpr ⟨adj_of_mem_matchFam hM h, mem_cover.mpr ⟨_, h, Sym2.mem_mk_right u v⟩⟩
  have := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- The real summand for the matching `M` and the ordered matched edge `(u, v)`:
`t (F (b - 1) - F b) + a (F b - F a)`. -/
noncomputable def rterm (G : SimpleGraph V) (F : ℕ → ℝ) (M : Finset (Sym2 V)) (u v : V) : ℝ :=
  ((cfn G M u v).card : ℝ) * (F (fdeg G M v - 1) - F (fdeg G M v))
    + (fdeg G M u : ℝ) * (F (fdeg G M v) - F (fdeg G M u))

lemma aeval_term (y : ℝ) (f : ℕ → ℚ[X]) (M : Finset (Sym2 V)) (u v : V) :
    aeval y (term G f M u v) = y ^ M.card * rterm G (fun i => aeval y (f i)) M u v := by
  simp [term, rterm]

end Graph

/-! ### Translation to the definitions of `Interior/Defs.lean` -/

lemma freeDeg_eq (Γ : Inst) (M : Finset (Sym2 Γ.V)) (v : Γ.V) :
    Γ.freeDeg M v = fdeg Γ.G M v := by
  unfold Inst.freeDeg fdeg fnb
  congr

lemma commonFree_eq (Γ : Inst) (M : Finset (Sym2 Γ.V)) (u v : Γ.V) :
    Γ.commonFree M u v = (cfn Γ.G M u v).card := by
  unfold Inst.commonFree cfn
  congr

/-- The bound for one matching: `κ W(M)` is at most the sum of the real summands over the
ordered matched edges (`proof.md`, line 400). -/
lemma W_le (Γ : Inst) {F : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hz : ∀ k, k + 2 ≤ Γ.d → κ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ F k - F (k + 1))
    {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ) :
    κ * Γ.W M ≤ ∑ u : Γ.V, ∑ v : Γ.V, if s(u, v) ∈ M then rterm Γ.G F M u v else 0 := by
  have hdeg := card_nb_of_regular Γ.G Γ.hreg
  have hswap : ∑ u : Γ.V, ∑ v : Γ.V, (if s(u, v) ∈ M then rterm Γ.G F M u v else 0)
      = ∑ u : Γ.V, ∑ v : Γ.V, (if s(u, v) ∈ M then rterm Γ.G F M v u else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Sym2.eq_swap]
  have e : 2 * (κ * Γ.W M)
      = ∑ u : Γ.V, ∑ v : Γ.V, if s(u, v) ∈ M then κ * Γ.Wedge M u v else 0 := by
    rw [Inst.W]
    have e' : ∀ S : ℝ, 2 * (κ * (S / 2)) = κ * S := fun S => by ring
    rw [e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_ite, mul_zero]
  have h2 : 2 * (κ * Γ.W M)
      ≤ ∑ u : Γ.V, ∑ v : Γ.V, (if s(u, v) ∈ M then rterm Γ.G F M u v else 0)
        + ∑ u : Γ.V, ∑ v : Γ.V, (if s(u, v) ∈ M then rterm Γ.G F M v u else 0) := by
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : s(u, v) ∈ M
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      have h' : s(v, u) ∈ M := by rwa [Sym2.eq_swap]
      have hp := pointwise hκ hz (fdeg_succ_le hdeg hM h) (fdeg_succ_le hdeg hM h')
        (card_cfn_le_left M u v) (card_cfn_le_right M u v)
      rw [Inst.Wedge, freeDeg_eq, freeDeg_eq, commonFree_eq]
      unfold rterm
      rw [cfn_comm M v u]
      linarith
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
  linarith

end MismatchAux

open MismatchAux OneBlock in
/-- **Lemma 4.5** (`proof.md`, C.4, equation (C.6)): `E W ≤ 200 d (d/y)² Δ(y)`. -/
theorem mismatch : Mismatch := by
  intro Γ y hy hyd
  have hd : 1 ≤ Γ.d := by
    rcases Nat.eq_zero_or_pos Γ.d with h | h
    · rw [h, Nat.cast_zero] at hyd
      linarith
    · exact h
  have hd0 : (0 : ℝ) < Γ.d := by exact_mod_cast hd
  obtain ⟨f, hrec, -⟩ := exists_dual Γ.d
  have hz := real_dual_diff hd hy hyd f hrec
  have hBpos : 0 < (blockR Γ.d).eval y := Inst.blockR_eval_pos Γ.d hy.le
  have hZpos : 0 < Γ.FG.eval y := Γ.FG_eval_pos hy.le
  have hκ : 0 ≤ (blockR Γ.d).eval y * y / (100 * (Γ.d : ℝ) ^ 3) := by positivity
  -- the identity at the real activity `y`
  have hid := congrArg (aeval y) (oneBlock_identity (G := Γ.G) Γ.hreg Γ.hV f hrec)
  have hFG : aeval y (matchPoly Γ.G Finset.univ) = Γ.FG.eval y := by
    rw [Inst.FG, eval_map_algebraMap]
  have hFG' : aeval y (derivative (matchPoly Γ.G Finset.univ)) = (derivative Γ.FG).eval y := by
    rw [Inst.FG, derivative_map, eval_map_algebraMap]
  simp only [map_mul, map_sub, map_ofNat, map_natCast, map_sum, apply_ite (aeval y), map_zero,
    aeval_term, hFG, hFG', aeval_blockPoly, aeval_derivative_blockPoly] at hid
  -- the lower bound, matching by matching
  have hsum : (blockR Γ.d).eval y * y / (100 * (Γ.d : ℝ) ^ 3)
        * ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * Γ.W M
      ≤ 2 * ((Γ.r : ℝ) * (derivative (blockR Γ.d)).eval y * Γ.FG.eval y
          - (blockR Γ.d).eval y * (derivative Γ.FG).eval y) := by
    rw [hid, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    have hw := mul_le_mul_of_nonneg_left (W_le Γ hκ hz hM) (pow_nonneg hy.le M.card)
    rw [Finset.mul_sum] at hw
    simp only [Finset.mul_sum, mul_ite, mul_zero] at hw
    calc (blockR Γ.d).eval y * y / (100 * (Γ.d : ℝ) ^ 3) * (y ^ M.card * Γ.W M)
        = y ^ M.card * ((blockR Γ.d).eval y * y / (100 * (Γ.d : ℝ) ^ 3) * Γ.W M) := by ring
      _ ≤ _ := hw
  -- conclusion
  have hgap : Γ.meanGap y
      = (Γ.r : ℝ) * (y * (derivative (blockR Γ.d)).eval y / (blockR Γ.d).eval y)
        - y * (derivative Γ.FG).eval y / Γ.FG.eval y := by
    rw [Inst.meanGap, Inst.FH_eq_pow, pmean_pow _ _ hBpos.ne', pmean, pmean]
  rw [Inst.expect, ← Γ.FG_eval, hgap, div_le_iff₀ hZpos]
  have e1 : 200 * (Γ.d : ℝ) * ((Γ.d : ℝ) / y) ^ 2
        * ((Γ.r : ℝ) * (y * (derivative (blockR Γ.d)).eval y / (blockR Γ.d).eval y)
          - y * (derivative Γ.FG).eval y / Γ.FG.eval y) * Γ.FG.eval y
      = 100 * (Γ.d : ℝ) ^ 3 / ((blockR Γ.d).eval y * y)
        * (2 * ((Γ.r : ℝ) * (derivative (blockR Γ.d)).eval y * Γ.FG.eval y
          - (blockR Γ.d).eval y * (derivative Γ.FG).eval y)) := by
    field_simp
    ring
  have e2 : ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * Γ.W M
      = 100 * (Γ.d : ℝ) ^ 3 / ((blockR Γ.d).eval y * y)
        * ((blockR Γ.d).eval y * y / (100 * (Γ.d : ℝ) ^ 3)
          * ∑ M ∈ matchFam Γ.G Finset.univ, y ^ M.card * Γ.W M) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end UpperMatching
