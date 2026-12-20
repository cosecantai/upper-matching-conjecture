import UpperMatching.OneBlock

/-!
# Lemma 4.5 (quantitative mismatch): the exchange identity with all terms kept

`proof.md`, lines 373–386.  The dual sum of `OneBlock/Exchange.lean`,
`∑_{M, w free} x^{|M|} ((d - c) f c - x c (c - 1) f (c - 1))` with `c = fdeg G M w`,
is rewritten *exactly* (no term is dropped) as a sum over matchings `M` and ordered matched
edges `(u, v)` of `M`:
`x^{|M|} (t (f (b - 1) - f b) + a (f b - f a))`,
where `a`, `b` are the numbers of free neighbours of `u`, `v` and `t` is the number of their
common free neighbours, all with respect to `M` itself (`dual_sum_eq_matched`).  Together with
the recurrence of the dual polynomials this is the identity
`2 (r b' F - b F') = ∑ …` (`oneBlock_identity`).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace MismatchAux

open OneBlock

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The common neighbours of `u` and `v` not covered by `M`. -/
noncomputable def cfn (G : SimpleGraph V) (M : Finset (Sym2 V)) (u v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w ∧ w ∉ cover M

lemma mem_cfn {M : Finset (Sym2 V)} {u v w : V} :
    w ∈ cfn G M u v ↔ G.Adj u w ∧ G.Adj v w ∧ w ∉ cover M := by
  simp [cfn]

/-- A sum over matchings and ordered matched edges is a sum over triples (matching, free vertex
`u`, free neighbour `v` of `u`): add the edge `uv`. -/
theorem sum_matched_eq (Ψ : Finset (Sym2 V) → V → V → ℚ[X]) :
    ∑ M ∈ matchFam G Finset.univ, ∑ u : V, ∑ v : V, (if s(u, v) ∈ M then Ψ M u v else 0)
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          Ψ (insert s(u, v) M) u v := by
  calc ∑ M ∈ matchFam G Finset.univ, ∑ u : V, ∑ v : V, (if s(u, v) ∈ M then Ψ M u v else 0)
      = ∑ u : V, ∑ v : V, ∑ M ∈ matchFam G Finset.univ,
          (if s(u, v) ∈ M then Ψ M u v else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, ∑ M ∈ matchFam G Finset.univ,
          (if u ∉ cover M ∧ G.Adj u v ∧ v ∉ cover M then Ψ (insert s(u, v) M) u v
            else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        exact sum_insert_bij u v fun M => Ψ M u v
    _ = ∑ M ∈ matchFam G Finset.univ, ∑ u : V, ∑ v : V,
          (if u ∉ cover M ∧ G.Adj u v ∧ v ∉ cover M then Ψ (insert s(u, v) M) u v
            else 0) := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          Ψ (insert s(u, v) M) u v := by
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [freeSet, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∉ cover M
        · rw [ite_eq_left hu, fnb, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.Adj u v ∧ v ∉ cover M
          · rw [ite_eq_left h, ite_eq_left ⟨hu, h⟩]
          · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
        · rw [ite_eq_right hu]
          exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hu h.1

/-! ### Free neighbours after an edge is added -/

lemma fnb_insert (M : Finset (Sym2 V)) (u v w : V) :
    fnb G (insert s(u, v) M) w = ((fnb G M w).erase u).erase v := by
  ext x
  simp only [Finset.mem_erase, mem_fnb, cover_insert, Finset.mem_insert]
  tauto

lemma fdeg_insert_left {M : Finset (Sym2 V)} {u v : V} (hv : v ∈ fnb G M u) :
    fdeg G (insert s(u, v) M) u = fdeg G M u - 1 := by
  rw [fdeg, fnb_insert_self, Finset.card_erase_of_mem hv, fdeg]

lemma mem_fnb_symm {M : Finset (Sym2 V)} {u v : V} (hu : u ∉ cover M) (hv : v ∈ fnb G M u) :
    u ∈ fnb G M v :=
  mem_fnb.mpr ⟨(mem_fnb.mp hv).1.symm, hu⟩

lemma fdeg_insert_right {M : Finset (Sym2 V)} {u v : V} (hu : u ∉ cover M)
    (hv : v ∈ fnb G M u) : fdeg G (insert s(u, v) M) v = fdeg G M v - 1 := by
  rw [Sym2.eq_swap]
  exact fdeg_insert_left (mem_fnb_symm hu hv)

/-- Adding `uv` instead of `uw` lowers the free degree of `w` by one more exactly when `v` and
`w` are adjacent. -/
lemma fdeg_insert_other {M : Finset (Sym2 V)} {u v : V} (w : V) (hv : v ∈ fnb G M u) :
    fdeg G (insert s(u, v) M) w
      = fdeg G (insert s(u, w) M) w - (if G.Adj v w then 1 else 0) := by
  have h1 : fnb G (insert s(u, w) M) w = (fnb G M w).erase u := by
    rw [Sym2.eq_swap, fnb_insert_self]
  rw [fdeg, fdeg, fnb_insert, h1]
  by_cases hadj : G.Adj v w
  · rw [ite_eq_left hadj, Finset.card_erase_of_mem]
    rw [Finset.mem_erase, mem_fnb]
    exact ⟨(G.ne_of_adj (mem_fnb.mp hv).1).symm, hadj.symm, (mem_fnb.mp hv).2⟩
  · rw [ite_eq_right hadj, Finset.erase_eq_of_notMem, Nat.sub_zero]
    intro h
    exact hadj (mem_fnb.mp (Finset.mem_of_mem_erase h)).1.symm

/-- The free neighbours `v ≠ w` of `u` adjacent to `w` are the common free neighbours of `u`
and `w` once the edge `uw` is added. -/
lemma filter_adj_eq_cfn (M : Finset (Sym2 V)) (u w : V) :
    ((fnb G M u).erase w).filter (fun v => G.Adj v w) = cfn G (insert s(u, w) M) u w := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, mem_fnb, mem_cfn, cover_insert,
    Finset.mem_insert]
  constructor
  · rintro ⟨⟨hne, hux, hx⟩, hxw⟩
    refine ⟨hux, hxw.symm, ?_⟩
    rintro (h | h | h)
    · exact G.ne_of_adj hux h.symm
    · exact hne h
    · exact hx h
  · rintro ⟨hux, hwx, hx⟩
    exact ⟨⟨fun h => hx (Or.inr (Or.inl h)), hux, fun h => hx (Or.inr (Or.inr h))⟩, hwx.symm⟩

lemma sum_erase_swap (s : Finset V) (g : V → V → ℚ[X]) :
    ∑ v ∈ s, ∑ w ∈ s.erase v, g v w = ∑ w ∈ s, ∑ v ∈ s.erase w, g v w := by
  rw [Finset.sum_comm' (s' := fun w => s.erase w) (t' := s)]
  intro v w
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hv, hne, hw⟩
    exact ⟨⟨hne.symm, hv⟩, hw⟩
  · rintro ⟨⟨hne, hv⟩, hw⟩
    exact ⟨hv, hne.symm, hw⟩

/-! ### The exact exchange identity -/

/-- The summand of the exact identity for the matching `M` and the ordered matched edge
`(u, v)`: `x^{|M|} (t (f (b - 1) - f b) + a (f b - f a))`. -/
noncomputable def term (G : SimpleGraph V) (f : ℕ → ℚ[X]) (M : Finset (Sym2 V)) (u v : V) :
    ℚ[X] :=
  X ^ M.card * (((cfn G M u v).card : ℚ[X]) * (f (fdeg G M v - 1) - f (fdeg G M v))
    + (fdeg G M u : ℚ[X]) * (f (fdeg G M v) - f (fdeg G M u)))

section Exchange

variable {d : ℕ} (hdeg : ∀ u, (nb G u).card = d)

include hdeg

/-- The dual sum, split as in `OneBlock.exchange_nn` (nothing is dropped). -/
lemma dual_sum_split (f : ℕ → ℚ[X]) :
    ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
      X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w)
        - X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1) * f (fdeg G M w - 1))
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          ∑ w ∈ (fnb G M u).erase v,
            X ^ (M.card + 1) * (f (fdeg G (insert s(u, v) M) w) - f (fdeg G M w - 1))
        + ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ w ∈ fnb G M u,
            ((fdeg G M u : ℚ[X]) - 1)
              * (X ^ (M.card + 1) * (f (fdeg G M w - 1) - f (fdeg G M u - 1))) := by
  have h0 : ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
      X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w)
        - X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1) * f (fdeg G M w - 1))
      = ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
          X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w))
        - ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
          X ^ M.card * (X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1)
            * f (fdeg G M w - 1)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h3 : ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ w ∈ fnb G M u,
        ((fdeg G M u : ℚ[X]) - 1)
          * (X ^ (M.card + 1) * (f (fdeg G M w - 1) - f (fdeg G M u - 1)))
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          ∑ w ∈ (fnb G M u).erase v,
            X ^ (M.card + 1) * (f (fdeg G M w - 1) - f (fdeg G M u - 1)) := by
    refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u _ => ?_
    exact (sum_erase_comm (fnb G M u)
      fun w => X ^ (M.card + 1) * (f (fdeg G M w - 1) - f (fdeg G M u - 1))).symm
  rw [h0, sum_first hdeg, sum_second, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **The exact exchange identity** (`proof.md`, lines 379–386): the dual sum is a sum over
matchings and ordered matched edges. -/
theorem dual_sum_eq_matched (f : ℕ → ℚ[X]) :
    ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
      X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w)
        - X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1) * f (fdeg G M w - 1))
      = ∑ M ∈ matchFam G Finset.univ, ∑ u : V, ∑ v : V,
          (if s(u, v) ∈ M then term G f M u v else 0) := by
  rw [dual_sum_split hdeg, sum_matched_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ∉ cover M := mem_freeSet.mp hu
  rw [sum_erase_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hcard : (insert s(u, w) M).card = M.card + 1 :=
    Finset.card_insert_of_notMem (notMem_of_notMem_cover hu')
  have hb : fdeg G (insert s(u, w) M) w = fdeg G M w - 1 := fdeg_insert_right hu' hw
  have ha : fdeg G (insert s(u, w) M) u = fdeg G M u - 1 := fdeg_insert_left hw
  have hapos : 0 < fdeg G M u := fdeg_pos hw
  have hacast : ((fdeg G M u - 1 : ℕ) : ℚ[X]) = (fdeg G M u : ℚ[X]) - 1 := by
    rw [Nat.cast_sub hapos, Nat.cast_one]
  have hfirst : ∑ v ∈ (fnb G M u).erase w,
        X ^ (M.card + 1) * (f (fdeg G (insert s(u, v) M) w) - f (fdeg G M w - 1))
      = X ^ (M.card + 1) * (((cfn G (insert s(u, w) M) u w).card : ℚ[X])
          * (f (fdeg G M w - 1 - 1) - f (fdeg G M w - 1))) := by
    have e : ∀ v ∈ (fnb G M u).erase w,
        X ^ (M.card + 1) * (f (fdeg G (insert s(u, v) M) w) - f (fdeg G M w - 1))
          = if G.Adj v w then X ^ (M.card + 1) * (f (fdeg G M w - 1 - 1) - f (fdeg G M w - 1))
            else 0 := by
      intro v hv
      rw [fdeg_insert_other w (Finset.mem_of_mem_erase hv), hb]
      by_cases hadj : G.Adj v w
      · rw [ite_eq_left hadj, ite_eq_left hadj]
      · rw [ite_eq_right hadj, ite_eq_right hadj, Nat.sub_zero, sub_self, mul_zero]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter, filter_adj_eq_cfn, Finset.sum_const,
      nsmul_eq_mul]
    ring
  rw [hfirst, term, hcard, ha, hb, hacast]
  ring

end Exchange

/-! ### The one-block identity -/

/-- `2 (r b' F - b F')` as the dual sum, for any family `f` solving the recurrence of
Lemma 3.4 (compare `oneBlock_coeff_nonneg`). -/
theorem oneBlock_identity [DecidableRel G.Adj] {d r : ℕ} (hreg : G.IsRegularOfDegree d)
    (hV : Fintype.card V = 2 * d * r) (f : ℕ → ℚ[X])
    (hrec : ∀ i, i ≤ d →
      ((d - i : ℕ) : ℚ[X]) * f i - X * (i : ℚ[X]) * ((i : ℚ[X]) - 1) * f (i - 1)
        = pPoly d - (i : ℚ[X]) * cPoly d) :
    2 * ((r : ℚ[X]) * derivative (blockPoly d) * matchPoly G Finset.univ
        - blockPoly d * derivative (matchPoly G Finset.univ))
      = ∑ M ∈ matchFam G Finset.univ, ∑ u : V, ∑ v : V,
          (if s(u, v) ∈ M then term G f M u v else 0) := by
  have hdeg := card_nb_of_regular G hreg
  rw [← dual_sum_eq_matched hdeg f]
  symm
  calc ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
      X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w)
        - X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1) * f (fdeg G M w - 1))
      = ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
          X ^ M.card * (pPoly d - (fdeg G M w : ℚ[X]) * cPoly d) := by
        refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun w _ => ?_
        rw [hrec _ (fdeg_le hdeg M w)]
    _ = pPoly d * ∑ M ∈ matchFam G Finset.univ, ∑ _w ∈ freeSet M, (X : ℚ[X]) ^ M.card
        - cPoly d * ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
            (fdeg G M w : ℚ[X]) * X ^ M.card := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = 2 * ((r : ℚ[X]) * derivative (blockPoly d) * matchPoly G Finset.univ
        - blockPoly d * derivative (matchPoly G Finset.univ)) := by
        rw [sum_free, sum_fdeg, hV, ← natCast_mul_pPoly, ← X_mul_pPoly_add_cPoly]
        push_cast
        ring

end MismatchAux

end UpperMatching
