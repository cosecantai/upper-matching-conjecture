import UpperMatching.Interior.BadEdges.Expect

/-!
# Lemma 4.7, step 3: replacing `uw, vz` by `uv`

For a matching `M` containing `uw` and `vz`, with `u ~ v` and `u, v, w, z` distinct,
`swap M u v w z` is the matching obtained by replacing `uw, vz` by `uv`
(`proof.md`, lines 444–446).  The free set gains exactly `w` and `z`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching.BadEdges

variable {Γ : Inst}

/-- Replace the edges `uw, vz` by `uv`. -/
noncomputable def swap (M : Finset (Sym2 Γ.V)) (u v w z : Γ.V) : Finset (Sym2 Γ.V) :=
  insert s(u, v) ((M.erase s(u, w)).erase s(v, z))

/-- The inverse operation: replace `uv` by `uw, vz`. -/
noncomputable def unswap (M : Finset (Sym2 Γ.V)) (u v w z : Γ.V) : Finset (Sym2 Γ.V) :=
  insert s(u, w) (insert s(v, z) (M.erase s(u, v)))

/-- The hypotheses under which `swap` is used. -/
structure SwapOK (Γ : Inst) (M : Finset (Sym2 Γ.V)) (u v w z : Γ.V) : Prop where
  hM : M ∈ matchFam Γ.G Finset.univ
  uw : s(u, w) ∈ M
  vz : s(v, z) ∈ M
  uv : Γ.G.Adj u v
  wv : w ≠ v
  zu : z ≠ u
  zw : z ≠ w

namespace SwapOK

variable {M : Finset (Sym2 Γ.V)} {u v w z : Γ.V} (h : SwapOK Γ M u v w z)

include h

lemma ne_uw : u ≠ w := (adj_of_mem h.hM h.uw).ne

lemma ne_vz : v ≠ z := (adj_of_mem h.hM h.vz).ne

lemma ne_uv : u ≠ v := h.uv.ne

lemma uw_ne_vz : s(u, w) ≠ s(v, z) := by
  intro h'
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h.ne_uv h1
  · exact h.zu h1.symm

lemma uv_notMem : s(u, v) ∉ M := fun h' => h.wv (partner_unique h.hM h.uw h')

lemma uv_ne_uw : s(u, v) ≠ s(u, w) := fun h' => h.uv_notMem (h' ▸ h.uw)

lemma uv_ne_vz : s(u, v) ≠ s(v, z) := fun h' => h.uv_notMem (h' ▸ h.vz)

lemma mem_swap {e : Sym2 Γ.V} :
    e ∈ swap M u v w z ↔ e = s(u, v) ∨ (e ∈ M ∧ e ≠ s(u, w) ∧ e ≠ s(v, z)) := by
  simp only [swap, Finset.mem_insert, Finset.mem_erase]
  tauto

/-- An edge of `M` other than `uw, vz` avoids `u, v, w, z`. -/
lemma avoid {e : Sym2 Γ.V} (he : e ∈ M) (h1 : e ≠ s(u, w)) (h2 : e ≠ s(v, z)) :
    u ∉ e ∧ v ∉ e ∧ w ∉ e ∧ z ∉ e :=
  ⟨fun hx => h1 (eq_of_shared h.hM he h.uw hx (Sym2.mem_mk_left u w)),
    fun hx => h2 (eq_of_shared h.hM he h.vz hx (Sym2.mem_mk_left v z)),
    fun hx => h1 (eq_of_shared h.hM he h.uw hx (Sym2.mem_mk_right u w)),
    fun hx => h2 (eq_of_shared h.hM he h.vz hx (Sym2.mem_mk_right v z))⟩

lemma swap_mem : swap M u v w z ∈ matchFam Γ.G Finset.univ := by
  have hM := mem_matchFam.mp h.hM
  rw [mem_matchFam]
  refine ⟨fun e he => ?_, fun e he f hf hne x hxe hxf => ?_⟩
  · rcases h.mem_swap.mp he with rfl | ⟨he, -, -⟩
    · exact ⟨(SimpleGraph.mem_edgeSet _).mpr h.uv, fun _ _ => Finset.mem_univ _⟩
    · exact hM.1 e he
  · rcases h.mem_swap.mp he with rfl | ⟨he, he1, he2⟩
    · rcases h.mem_swap.mp hf with rfl | ⟨hf, hf1, hf2⟩
      · exact hne rfl
      · have hav := h.avoid hf hf1 hf2
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hav.1 hxf
        · exact hav.2.1 hxf
    · rcases h.mem_swap.mp hf with rfl | ⟨hf, hf1, hf2⟩
      · have hav := h.avoid he he1 he2
        rcases Sym2.mem_iff.mp hxf with rfl | rfl
        · exact hav.1 hxe
        · exact hav.2.1 hxe
      · exact hM.2 e he f hf hne x hxe hxf

/-- The free set gains exactly `w` and `z`. -/
lemma mem_cover_swap {x : Γ.V} :
    x ∈ cover (swap M u v w z) ↔ x ∈ cover M ∧ x ≠ w ∧ x ≠ z := by
  rw [mem_cover, mem_cover]
  constructor
  · rintro ⟨e, he, hxe⟩
    rcases h.mem_swap.mp he with rfl | ⟨he, he1, he2⟩
    · rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact ⟨⟨_, h.uw, Sym2.mem_mk_left _ _⟩, h.ne_uw, h.zu.symm⟩
      · exact ⟨⟨_, h.vz, Sym2.mem_mk_left _ _⟩, h.wv.symm, h.ne_vz⟩
    · have hav := h.avoid he he1 he2
      refine ⟨⟨e, he, hxe⟩, ?_, ?_⟩
      · rintro rfl
        exact hav.2.2.1 hxe
      · rintro rfl
        exact hav.2.2.2 hxe
  · rintro ⟨⟨e, he, hxe⟩, hxw, hxz⟩
    by_cases h1 : e = s(u, w)
    · subst h1
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact ⟨s(x, v), h.mem_swap.mpr (Or.inl rfl), Sym2.mem_mk_left _ _⟩
      · exact absurd rfl hxw
    by_cases h2 : e = s(v, z)
    · subst h2
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact ⟨s(u, x), h.mem_swap.mpr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
      · exact absurd rfl hxz
    exact ⟨e, h.mem_swap.mpr (Or.inr ⟨he, h1, h2⟩), hxe⟩

lemma w_notMem_cover : w ∉ cover (swap M u v w z) := fun hx => (h.mem_cover_swap.mp hx).2.1 rfl

lemma z_notMem_cover : z ∉ cover (swap M u v w z) := fun hx => (h.mem_cover_swap.mp hx).2.2 rfl

lemma uv_mem_swap : s(u, v) ∈ swap M u v w z := h.mem_swap.mpr (Or.inl rfl)

lemma card_swap : (swap M u v w z).card + 1 = M.card := by
  have h1 : s(u, v) ∉ (M.erase s(u, w)).erase s(v, z) := fun h' =>
    h.uv_notMem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
  have h2 : s(v, z) ∈ M.erase s(u, w) := Finset.mem_erase.mpr ⟨h.uw_ne_vz.symm, h.vz⟩
  have h3 := Finset.card_erase_add_one h2
  have h4 := Finset.card_erase_add_one h.uw
  rw [swap, Finset.card_insert_of_notMem h1]
  omega

lemma unswap_swap : unswap (swap M u v w z) u v w z = M := by
  have h1 : s(u, v) ∉ (M.erase s(u, w)).erase s(v, z) := fun h' =>
    h.uv_notMem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
  have h2 : s(v, z) ∈ M.erase s(u, w) := Finset.mem_erase.mpr ⟨h.uw_ne_vz.symm, h.vz⟩
  rw [unswap, swap, Finset.erase_insert h1, Finset.insert_erase h2, Finset.insert_erase h.uw]

/-! ### Free degrees after the swap -/

lemma freeDeg_le (x : Γ.V) : Γ.freeDeg M x ≤ Γ.freeDeg (swap M u v w z) x := by
  rw [freeDeg_eq_cnt, freeDeg_eq_cnt]
  exact cnt_mono fun a ha => ⟨ha.1, fun hc => ha.2 (h.mem_cover_swap.mp hc).1⟩

lemma freeDeg_swap_le_add_two (x : Γ.V) :
    Γ.freeDeg (swap M u v w z) x ≤ Γ.freeDeg M x + 2 := by
  rw [freeDeg_eq_cnt, freeDeg_eq_cnt]
  refine (cnt_mono (q := fun a => (Γ.G.Adj x a ∧ a ∉ cover M) ∨
    (Γ.G.Adj x a ∧ (a = w ∨ a = z))) fun a ha => ?_).trans
    ((cnt_or_le _ _).trans (Nat.add_le_add_left (cnt_eq_or_le₂ _ _ _) _))
  by_cases hc : a ∈ cover M
  · have := ha.2
    rw [h.mem_cover_swap] at this
    exact Or.inr ⟨ha.1, by tauto⟩
  · exact Or.inl ⟨ha.1, hc⟩

lemma freeDeg_swap_le_add_one {x : Γ.V} (hxz : ¬ Γ.G.Adj x z) :
    Γ.freeDeg (swap M u v w z) x ≤ Γ.freeDeg M x + 1 := by
  rw [freeDeg_eq_cnt, freeDeg_eq_cnt]
  refine (cnt_mono (q := fun a => (Γ.G.Adj x a ∧ a ∉ cover M) ∨
    (Γ.G.Adj x a ∧ a = w)) fun a ha => ?_).trans
    ((cnt_or_le _ _).trans (Nat.add_le_add_left (cnt_eq_le₁ _ _) _))
  by_cases hc : a ∈ cover M
  · have := ha.2
    rw [h.mem_cover_swap] at this
    refine Or.inr ⟨ha.1, ?_⟩
    by_contra haw
    have haz : a = z := by tauto
    exact hxz (haz ▸ ha.1)
  · exact Or.inl ⟨ha.1, hc⟩

lemma freeDeg_swap_le {x : Γ.V} (hxw : ¬ Γ.G.Adj x w) (hxz : ¬ Γ.G.Adj x z) :
    Γ.freeDeg (swap M u v w z) x ≤ Γ.freeDeg M x := by
  rw [freeDeg_eq_cnt, freeDeg_eq_cnt]
  refine cnt_mono fun a ha => ⟨ha.1, fun hc => ?_⟩
  have := ha.2
  rw [h.mem_cover_swap] at this
  have haw : a ≠ w := fun e => hxw (e ▸ ha.1)
  have haz : a ≠ z := fun e => hxz (e ▸ ha.1)
  exact this ⟨hc, haw, haz⟩

lemma freeDeg_add_one_le {x : Γ.V} (hxw : Γ.G.Adj x w) :
    Γ.freeDeg M x + 1 ≤ Γ.freeDeg (swap M u v w z) x := by
  rw [freeDeg_eq_cnt, freeDeg_eq_cnt]
  exact cnt_succ_le w (fun hw => hw.2 (mem_cover_right h.uw)) ⟨hxw, h.w_notMem_cover⟩
    fun a ha => ⟨ha.1, fun hc => ha.2 (h.mem_cover_swap.mp hc).1⟩

lemma one_le_commonFree {x x' : Γ.V} (hxw : Γ.G.Adj x w) (hxw' : Γ.G.Adj x' w) :
    1 ≤ Γ.commonFree (swap M u v w z) x x' := by
  rw [commonFree_eq_cnt]
  have := cnt_succ_le (p := fun _ : Γ.V => False)
    (q := fun a => Γ.G.Adj x a ∧ Γ.G.Adj x' a ∧ a ∉ cover (swap M u v w z)) w (fun hw => hw)
    ⟨hxw, hxw', h.w_notMem_cover⟩ (fun _ hf => hf.elim)
  omega

/-- The key estimate of step 3 (`proof.md`, line 444): if `s ~ w`, `t ≁ z`, the free degrees of
`s` and `t` agree in `M` and are at most `L`, then in the new matching `W'_{st}` is at least
`1 / (L + 3)²`. -/
lemma wedge_swap {s t : Γ.V} {L : ℕ} (hsw : Γ.G.Adj s w) (htz : ¬ Γ.G.Adj t z)
    (heq : Γ.freeDeg M s = Γ.freeDeg M t) (hs : Γ.freeDeg M s ≤ L) :
    1 / (1 + ((L + 2 : ℕ) : ℝ)) ^ 2 ≤ Γ.Wedge (swap M u v w z) s t := by
  have hs1 := h.freeDeg_add_one_le hsw
  have hs2 := h.freeDeg_swap_le_add_two s
  have ht1 := h.freeDeg_swap_le_add_one htz
  have ht0 := h.freeDeg_le t
  unfold Inst.Wedge
  refine wedge_lower (by omega) (by omega) ?_
  by_cases htw : Γ.G.Adj t w
  · have hc := h.one_le_commonFree hsw htw
    have hc' : (1 : ℝ) ≤ Γ.commonFree (swap M u v w z) s t := by exact_mod_cast hc
    nlinarith [sq_nonneg ((Γ.freeDeg (swap M u v w z) s : ℝ) - Γ.freeDeg (swap M u v w z) t)]
  · have ht2 := h.freeDeg_swap_le htw htz
    have hd : (Γ.freeDeg (swap M u v w z) t : ℝ) + 1 ≤ Γ.freeDeg (swap M u v w z) s := by
      exact_mod_cast (by omega : Γ.freeDeg (swap M u v w z) t + 1 ≤ Γ.freeDeg (swap M u v w z) s)
    have hc' : (0 : ℝ) ≤ Γ.commonFree (swap M u v w z) s t := Nat.cast_nonneg _
    nlinarith

end SwapOK

end UpperMatching.BadEdges
