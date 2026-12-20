import UpperMatching.Interior.BadEdges.Swap

/-!
# Lemma 4.7, step 3: the exchange inequality

The tuples `(u, v, w, z, s, t)` counted in the proof (`proof.md`, lines 442–446), the tuples
that can be recovered from the new matching, the injection, and the resulting inequality
`E #𝒯 ≤ 2 (L+2)² (L+3)² d² E[J₀ min(1, W/d)]`, which is the upper half of (C.11).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching.BadEdges

/-- The type of tuples `((u, v), w, z, s, t)`. -/
abbrev Tuple (Γ : Inst) : Type := (Γ.V × Γ.V) × Γ.V × Γ.V × Γ.V × Γ.V

/-- A property of six vertices as a property of a tuple. -/
def onT {Γ : Inst} (P : Γ.V → Γ.V → Γ.V → Γ.V → Γ.V → Γ.V → Prop) (τ : Tuple Γ) : Prop :=
  P τ.1.1 τ.1.2 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2

/-- The tuples counted for the matching `M` (`proof.md`, line 442): `(u, v)` is an oriented bad
edge, the configuration of step 1 holds, `uw, vz, st ∈ M`, the free degrees of `u, v, s, t` are
at most `L`, and `W_{st} = 0`. -/
structure Tup (Γ : Inst) (L : ℕ) (M : Finset (Sym2 Γ.V)) (u v w z s t : Γ.V) : Prop where
  bad : BadO Γ (u, v)
  geo : Geo Γ u v w z s t
  uw : s(u, w) ∈ M
  vz : s(v, z) ∈ M
  st : s(s, t) ∈ M
  cu : Γ.freeDeg M u ≤ L
  cv : Γ.freeDeg M v ≤ L
  cs : Γ.freeDeg M s ≤ L
  ct : Γ.freeDeg M t ≤ L
  wst : Γ.Wedge M s t = 0

/-- The tuples that can be read off from the new matching `M'` (`proof.md`, line 446): `uv` is a
matched oriented bad edge, `w, z` are free neighbours of `u, v`, whose free degrees are at most
`L + 2`, `s ~ w`, `st ∈ M'` and `W'_{st} ≥ 1/(L+3)²`. -/
structure Tup' (Γ : Inst) (L : ℕ) (M : Finset (Sym2 Γ.V)) (u v w z s t : Γ.V) : Prop where
  bad : BadO Γ (u, v)
  uv : s(u, v) ∈ M
  uw : Γ.G.Adj u w
  wfree : w ∉ cover M
  cu : Γ.freeDeg M u ≤ L + 2
  vz : Γ.G.Adj v z
  zfree : z ∉ cover M
  cv : Γ.freeDeg M v ≤ L + 2
  ws : Γ.G.Adj w s
  st : s(s, t) ∈ M
  wst : 1 / (1 + ((L + 2 : ℕ) : ℝ)) ^ 2 ≤ Γ.Wedge M s t

/-- `J₀(M)`: the number of matched oriented bad edges. -/
noncomputable def J0 (Γ : Inst) (M : Finset (Sym2 Γ.V)) : ℕ :=
  cnt (fun p : Γ.V × Γ.V => BadO Γ p ∧ s(p.1, p.2) ∈ M)

variable {Γ : Inst}

lemma Tup.swapOK {L : ℕ} {M : Finset (Sym2 Γ.V)} {u v w z s t : Γ.V}
    (hM : M ∈ matchFam Γ.G Finset.univ) (h : Tup Γ L M u v w z s t) : SwapOK Γ M u v w z :=
  ⟨hM, h.uw, h.vz, h.bad.1, h.geo.wv, h.geo.zu, h.geo.zw⟩

/-- Step 3: the swap sends a counted tuple of `M` to a recoverable tuple of the new matching. -/
lemma Tup.swap {L : ℕ} {M : Finset (Sym2 Γ.V)} {u v w z s t : Γ.V}
    (hM : M ∈ matchFam Γ.G Finset.univ) (h : Tup Γ L M u v w z s t) :
    Tup' Γ L (swap M u v w z) u v w z s t := by
  have hs := h.swapOK hM
  have hst1 : s(s, t) ≠ s(u, w) := by
    intro h'
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h.geo.su h1
    · exact h.geo.tu h1
  have hst2 : s(s, t) ≠ s(v, z) := by
    intro h'
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h.geo.sv h1
    · exact h.geo.sz h1
  exact
    { bad := h.bad
      uv := hs.uv_mem_swap
      uw := h.geo.uw
      wfree := hs.w_notMem_cover
      cu := (hs.freeDeg_swap_le_add_two u).trans (Nat.add_le_add_right h.cu 2)
      vz := h.geo.vz
      zfree := hs.z_notMem_cover
      cv := (hs.freeDeg_swap_le_add_two v).trans (Nat.add_le_add_right h.cv 2)
      ws := h.geo.ws
      st := hs.mem_swap.mpr (Or.inr ⟨h.st, hst1, hst2⟩)
      wst := hs.wedge_swap h.geo.ws.symm h.geo.ntz (Wedge_eq_zero Γ h.wst).1 h.cs }

lemma sum_mul_ite (F : Finset (Finset (Sym2 Γ.V))) (y : ℝ) (P : Finset (Sym2 Γ.V) → Prop) :
    ∑ M ∈ F, y ^ M.card * (if P M then (1 : ℝ) else 0) = ∑ M ∈ F.filter P, y ^ M.card := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun M _ => by split_ifs <;> simp

/-- The injection (`proof.md`, line 446): the weighted number of counted tuples is at most `y`
times the weighted number of recoverable tuples. -/
theorem exchange {y : ℝ} (hy : 0 ≤ y) (L : ℕ) :
    Γ.expect y (fun M => (cnt (onT (Tup Γ L M)) : ℝ))
      ≤ y * Γ.expect y (fun M => (cnt (onT (Tup' Γ L M)) : ℝ)) := by
  rw [expect_cnt, expect_cnt, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  obtain ⟨⟨u, v⟩, w, z, s, t⟩ := τ
  unfold Inst.expect
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Zpos Γ hy).le
  rw [sum_mul_ite, sum_mul_ite]
  set P : Finset (Sym2 Γ.V) → Prop := fun M => onT (Tup Γ L M) ((u, v), w, z, s, t) with hPdef
  set P' : Finset (Sym2 Γ.V) → Prop := fun M => onT (Tup' Γ L M) ((u, v), w, z, s, t)
    with hP'def
  have hP : ∀ M, P M → Tup Γ L M u v w z s t := fun M h => h
  have hP' : ∀ M, Tup' Γ L M u v w z s t → P' M := fun M h => h
  have hinj : Set.InjOn (fun M : Finset (Sym2 Γ.V) => swap M u v w z)
      ((matchFam Γ.G Finset.univ).filter P) := by
    intro M hM M' hM' heq
    rw [Finset.coe_filter] at hM hM'
    have h1 := ((hP M hM.2).swapOK hM.1).unswap_swap
    have h2 := ((hP M' hM'.2).swapOK hM'.1).unswap_swap
    simp only at heq
    rw [← h1, ← h2, heq]
  calc ∑ M ∈ (matchFam Γ.G Finset.univ).filter P, y ^ M.card
      = ∑ M ∈ (matchFam Γ.G Finset.univ).filter P, y * y ^ (swap M u v w z).card := by
        refine Finset.sum_congr rfl fun M hM => ?_
        rw [Finset.mem_filter] at hM
        rw [← pow_succ', ((hP M hM.2).swapOK hM.1).card_swap]
    _ = y * ∑ M' ∈ ((matchFam Γ.G Finset.univ).filter P).image (fun M => swap M u v w z),
          y ^ M'.card := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ y * ∑ M' ∈ (matchFam Γ.G Finset.univ).filter P', y ^ M'.card := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => pow_nonneg hy _) hy
        intro M' hM'
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hM'
        rw [Finset.mem_filter] at hM
        exact Finset.mem_filter.mpr ⟨((hP M hM.2).swapOK hM.1).swap_mem,
          hP' _ ((hP M hM.2).swap hM.1)⟩

/-- The inverse count (`proof.md`, line 446): at most `J₀ (L+2)² min(d, #{st : W_{st} ≥ θ})`
recoverable tuples. -/
lemma cnt_tup' {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ) (L : ℕ) :
    cnt (onT (Tup' Γ L M)) ≤ J0 Γ M * (L + 2) * (L + 2) *
      min Γ.d (cnt fun p : Γ.V × Γ.V =>
        s(p.1, p.2) ∈ M ∧ 1 / (1 + ((L + 2 : ℕ) : ℝ)) ^ 2 ≤ Γ.Wedge M p.1 p.2) := by
  refine cnt_quad_le' (onT (Tup' Γ L M))
    (fun p : Γ.V × Γ.V => BadO Γ p ∧ s(p.1, p.2) ∈ M)
    (fun p w => (Γ.G.Adj p.1 w ∧ w ∉ cover M) ∧ Γ.freeDeg M p.1 ≤ L + 2)
    (fun p _ z => (Γ.G.Adj p.2 z ∧ z ∉ cover M) ∧ Γ.freeDeg M p.2 ≤ L + 2)
    (fun _ w _ (q : Γ.V × Γ.V) => Γ.G.Adj w q.1 ∧ s(q.1, q.2) ∈ M ∧
      1 / (1 + ((L + 2 : ℕ) : ℝ)) ^ 2 ≤ Γ.Wedge M q.1 q.2)
    (fun p hp => ⟨⟨hp.bad, hp.uv⟩, ⟨⟨hp.uw, hp.wfree⟩, hp.cu⟩, ⟨⟨hp.vz, hp.zfree⟩, hp.cv⟩,
      hp.ws, hp.st, hp.wst⟩)
    le_rfl
    (fun p _ => cnt_and_le fun hQ => by rw [← freeDeg_eq_cnt]; exact hQ)
    (fun p _ _ _ => cnt_and_le fun hQ => by rw [← freeDeg_eq_cnt]; exact hQ)
    (fun p w _ _ _ _ => le_min ?_ (cnt_mono fun q hq => hq.2))
  refine (cnt_mono (q := fun q : Γ.V × Γ.V => Γ.G.Adj w q.1 ∧ s(q.1, q.2) ∈ M)
    fun q hq => ⟨hq.1, hq.2.1⟩).trans ?_
  have := cnt_pair_le (fun s : Γ.V => Γ.G.Adj w s) (fun s t : Γ.V => s(s, t) ∈ M)
    (A := Γ.d) (B := 1) (cnt_adj Γ w).le
    (fun s _ => cnt_le_one fun t t' ht ht' => partner_unique hM ht ht')
  simpa using this

/-- The inverse count in terms of `W`. -/
lemma cnt_tup'_le {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ) (L : ℕ) :
    (cnt (onT (Tup' Γ L M)) : ℝ) ≤ J0 Γ M * ((L : ℝ) + 2) ^ 2 *
      min (Γ.d : ℝ) (2 * ((L : ℝ) + 3) ^ 2 * Γ.W M) := by
  have h := cnt_tup' hM L
  have h' : (cnt (onT (Tup' Γ L M)) : ℝ) ≤ ((J0 Γ M * (L + 2) * (L + 2) *
      min Γ.d (cnt fun p : Γ.V × Γ.V =>
        s(p.1, p.2) ∈ M ∧ 1 / (1 + ((L + 2 : ℕ) : ℝ)) ^ 2 ≤ Γ.Wedge M p.1 p.2) : ℕ) : ℝ) := by
    exact_mod_cast h
  refine h'.trans ?_
  have hw := cnt_wedge_le Γ M (1 / (1 + ((L + 2 : ℕ) : ℝ)) ^ 2)
  set E : ℕ := cnt fun p : Γ.V × Γ.V =>
        s(p.1, p.2) ∈ M ∧ 1 / (1 + ((L + 2 : ℕ) : ℝ)) ^ 2 ≤ Γ.Wedge M p.1 p.2 with hE
  have hK : (1 + ((L + 2 : ℕ) : ℝ)) = (L : ℝ) + 3 := by push_cast; ring
  rw [hK] at hw
  have hKpos : (0 : ℝ) < ((L : ℝ) + 3) ^ 2 := by positivity
  have hE' : (E : ℝ) ≤ 2 * ((L : ℝ) + 3) ^ 2 * Γ.W M := by
    have : (E : ℝ) = ((L : ℝ) + 3) ^ 2 * (1 / ((L : ℝ) + 3) ^ 2 * E) := by
      field_simp
    rw [this]
    calc ((L : ℝ) + 3) ^ 2 * (1 / ((L : ℝ) + 3) ^ 2 * E) ≤ ((L : ℝ) + 3) ^ 2 * (2 * Γ.W M) :=
          mul_le_mul_of_nonneg_left hw hKpos.le
      _ = 2 * ((L : ℝ) + 3) ^ 2 * Γ.W M := by ring
  push_cast
  have hJ : (0 : ℝ) ≤ (J0 Γ M : ℝ) * ((L : ℝ) + 2) ^ 2 := by positivity
  calc (J0 Γ M : ℝ) * ((L : ℝ) + 2) * ((L : ℝ) + 2) * min (Γ.d : ℝ) (E : ℝ)
      = (J0 Γ M : ℝ) * ((L : ℝ) + 2) ^ 2 * min (Γ.d : ℝ) (E : ℝ) := by ring
    _ ≤ (J0 Γ M : ℝ) * ((L : ℝ) + 2) ^ 2 * min (Γ.d : ℝ) (2 * ((L : ℝ) + 3) ^ 2 * Γ.W M) :=
        mul_le_mul_of_nonneg_left (min_le_min le_rfl hE') hJ

/-- The upper half of (C.11) (`proof.md`, lines 446–449):
`E #𝒯 ≤ 2 (L+2)² (L+3)² d² E[J₀ min(1, W/d)]`. -/
theorem exchange_bound {y : ℝ} (hy : 0 < y) (hyd : y ≤ Γ.d) (L : ℕ) :
    Γ.expect y (fun M => (cnt (onT (Tup Γ L M)) : ℝ))
      ≤ 2 * ((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2 * (Γ.d : ℝ) ^ 2 *
        Γ.expect y (fun M => (J0 Γ M : ℝ) * min 1 (Γ.W M / Γ.d)) := by
  have hd : (0 : ℝ) < Γ.d := hy.trans_le hyd
  have h1 := exchange (Γ := Γ) hy.le L
  have h2 : Γ.expect y (fun M => (cnt (onT (Tup' Γ L M)) : ℝ))
      ≤ Γ.expect y (fun M => (2 * ((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2 * (Γ.d : ℝ)) *
          ((J0 Γ M : ℝ) * min 1 (Γ.W M / Γ.d))) := by
    refine expect_mono Γ hy.le fun M hM => (cnt_tup'_le hM L).trans ?_
    have hW := W_nonneg Γ M
    have hc : (1 : ℝ) ≤ 2 * ((L : ℝ) + 3) ^ 2 := by
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith
    have hmin : min (Γ.d : ℝ) (2 * ((L : ℝ) + 3) ^ 2 * Γ.W M)
        ≤ 2 * ((L : ℝ) + 3) ^ 2 * Γ.d * min 1 (Γ.W M / Γ.d) := by
      rcases le_total 1 (Γ.W M / Γ.d) with h | h
      · rw [min_eq_left h, mul_one]
        refine (min_le_left _ _).trans ?_
        nlinarith
      · rw [min_eq_right h]
        refine (min_le_right _ _).trans (le_of_eq ?_)
        field_simp
    have hJ : (0 : ℝ) ≤ (J0 Γ M : ℝ) * ((L : ℝ) + 2) ^ 2 := by positivity
    calc (J0 Γ M : ℝ) * ((L : ℝ) + 2) ^ 2 * min (Γ.d : ℝ) (2 * ((L : ℝ) + 3) ^ 2 * Γ.W M)
        ≤ (J0 Γ M : ℝ) * ((L : ℝ) + 2) ^ 2 *
            (2 * ((L : ℝ) + 3) ^ 2 * Γ.d * min 1 (Γ.W M / Γ.d)) :=
          mul_le_mul_of_nonneg_left hmin hJ
      _ = _ := by ring
  rw [expect_const_mul] at h2
  have h3 : 0 ≤ Γ.expect y (fun M => (J0 Γ M : ℝ) * min 1 (Γ.W M / Γ.d)) :=
    expect_nonneg Γ hy.le fun M _ =>
      mul_nonneg (Nat.cast_nonneg _) (le_min zero_le_one (div_nonneg (W_nonneg Γ M) hd.le))
  calc Γ.expect y (fun M => (cnt (onT (Tup Γ L M)) : ℝ))
      ≤ y * Γ.expect y (fun M => (cnt (onT (Tup' Γ L M)) : ℝ)) := h1
    _ ≤ y * (2 * ((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2 * (Γ.d : ℝ) *
          Γ.expect y (fun M => (J0 Γ M : ℝ) * min 1 (Γ.W M / Γ.d))) :=
        mul_le_mul_of_nonneg_left h2 hy.le
    _ ≤ (Γ.d : ℝ) * (2 * ((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2 * (Γ.d : ℝ) *
          Γ.expect y (fun M => (J0 Γ M : ℝ) * min 1 (Γ.W M / Γ.d))) :=
        mul_le_mul_of_nonneg_right hyd (by positivity)
    _ = _ := by ring

end UpperMatching.BadEdges
