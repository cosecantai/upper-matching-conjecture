import UpperMatching.OneBlock.Dual

/-!
# The one-block inequality: the graph side (Lemma 3.3)

`G` is a graph on a finite vertex set in which every vertex has `d` neighbours.  For a matching
`M`, a vertex is *free* if no edge of `M` covers it, and `fdeg G M u` is the number of free
neighbours of `u`.

* `sum_cover_eq`: a sum over pairs (matching, covered vertex) is a sum over triples
  (matching, free vertex `u`, free neighbour `v` of `u`), by adding or deleting the edge `uv`.
* `exchange_nn`: for a family `f 0, f 1, …` of polynomials that decreases coefficientwise along
  `0, …, d - 1`, the polynomial
  `∑_{M, w free} x^{|M|} ((d - c) f c - x c (c - 1) f (c - 1))`, `c = fdeg G M w`,
  has nonnegative coefficients.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace OneBlock

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-! ### Adding and deleting an edge of a matching -/

lemma matchFam_subset {S : Finset V} {M M' : Finset (Sym2 V)} (hM : M ∈ matchFam G S)
    (h : M' ⊆ M) : M' ∈ matchFam G S := by
  rw [mem_matchFam] at hM ⊢
  exact ⟨fun e he => hM.1 e (h he), fun e he f hf => hM.2 e (h he) f (h hf)⟩

lemma adj_of_mem_matchFam {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S)
    {u v : V} (h : s(u, v) ∈ M) : G.Adj u v :=
  (SimpleGraph.mem_edgeSet G).mp ((mem_matchFam.mp hM).1 _ h).1

lemma notMem_of_notMem_cover {M : Finset (Sym2 V)} {u v : V} (hu : u ∉ cover M) :
    s(u, v) ∉ M :=
  fun h => hu (mem_cover.mpr ⟨_, h, Sym2.mem_mk_left u v⟩)

lemma insert_mem_matchFam {M : Finset (Sym2 V)} (hM : M ∈ matchFam G Finset.univ) {u v : V}
    (hadj : G.Adj u v) (hu : u ∉ cover M) (hv : v ∉ cover M) :
    insert s(u, v) M ∈ matchFam G Finset.univ := by
  rw [mem_matchFam] at hM ⊢
  refine ⟨?_, ?_⟩
  · intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨(SimpleGraph.mem_edgeSet G).mpr hadj, fun _ _ => Finset.mem_univ _⟩
    · exact hM.1 e he
  · intro e he f hf hef x hxe hxf
    rw [Finset.mem_insert] at he hf
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · exact hef rfl
    · rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hu (mem_cover.mpr ⟨f, hf, hxf⟩)
      · exact hv (mem_cover.mpr ⟨f, hf, hxf⟩)
    · rw [Sym2.mem_iff] at hxf
      rcases hxf with rfl | rfl
      · exact hu (mem_cover.mpr ⟨e, he, hxe⟩)
      · exact hv (mem_cover.mpr ⟨e, he, hxe⟩)
    · exact hM.2 e he f hf hef x hxe hxf

lemma notMem_cover_erase_left {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S)
    {u v : V} (h : s(u, v) ∈ M) : u ∉ cover (M.erase s(u, v)) := by
  intro hc
  obtain ⟨e, he, hue⟩ := mem_cover.mp hc
  rw [Finset.mem_erase] at he
  exact (mem_matchFam.mp hM).2 e he.2 s(u, v) h he.1 u hue (Sym2.mem_mk_left u v)

lemma notMem_cover_erase_right {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S)
    {u v : V} (h : s(u, v) ∈ M) : v ∉ cover (M.erase s(u, v)) := by
  intro hc
  obtain ⟨e, he, hue⟩ := mem_cover.mp hc
  rw [Finset.mem_erase] at he
  exact (mem_matchFam.mp hM).2 e he.2 s(u, v) h he.1 v hue (Sym2.mem_mk_right u v)

/-- A vertex is covered by at most one edge of a matching. -/
lemma partner_unique {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S)
    {u v v' : V} (h : s(u, v) ∈ M) (h' : s(u, v') ∈ M) : v = v' := by
  by_contra hne
  have hne' : s(u, v) ≠ s(u, v') := fun h => hne (Sym2.congr_right.mp h)
  exact (mem_matchFam.mp hM).2 _ h _ h' hne' u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

lemma cover_insert (M : Finset (Sym2 V)) (u v : V) :
    cover (insert s(u, v) M) = insert u (insert v (cover M)) := by
  ext x
  simp only [mem_cover, Finset.mem_insert, exists_eq_or_imp, Sym2.mem_iff]
  tauto

lemma sum_partner {S : Finset V} {M : Finset (Sym2 V)} (hM : M ∈ matchFam G S) (u : V)
    (y : ℚ[X]) :
    ∑ v : V, (if s(u, v) ∈ M then y else 0) = if u ∈ cover M then y else 0 := by
  by_cases hu : u ∈ cover M
  · rw [ite_eq_left hu]
    obtain ⟨e, he, hue⟩ := mem_cover.mp hu
    obtain ⟨v0, rfl⟩ := Sym2.mem_iff_exists.mp hue
    rw [Finset.sum_eq_single v0]
    · rw [ite_eq_left he]
    · intro v _ hv
      rw [ite_eq_right]
      intro h
      exact hv (partner_unique hM h he)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ite_eq_right]
    exact notMem_of_notMem_cover hu

/-- Deleting the edge `uv` is a bijection from the matchings containing it to the matchings
that leave `u` and `v` free, when `u` and `v` are adjacent. -/
lemma sum_insert_bij (u v : V) (Φ : Finset (Sym2 V) → ℚ[X]) :
    ∑ M ∈ matchFam G Finset.univ, (if s(u, v) ∈ M then Φ M else 0)
      = ∑ M ∈ matchFam G Finset.univ,
          (if u ∉ cover M ∧ G.Adj u v ∧ v ∉ cover M then Φ (insert s(u, v) M) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun M => M.erase s(u, v)) (fun M => insert s(u, v) M) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_filter] at hM ⊢
    exact ⟨matchFam_subset hM.1 (Finset.erase_subset _ _), notMem_cover_erase_left hM.1 hM.2,
      adj_of_mem_matchFam hM.1 hM.2, notMem_cover_erase_right hM.1 hM.2⟩
  · intro M hM
    rw [Finset.mem_filter] at hM ⊢
    exact ⟨insert_mem_matchFam hM.1 hM.2.2.1 hM.2.1 hM.2.2.2, Finset.mem_insert_self _ _⟩
  · intro M hM
    rw [Finset.mem_filter] at hM
    exact Finset.insert_erase hM.2
  · intro M hM
    rw [Finset.mem_filter] at hM
    exact Finset.erase_insert (notMem_of_notMem_cover hM.2.1)
  · intro M hM
    rw [Finset.mem_filter] at hM
    rw [Finset.insert_erase hM.2]

/-! ### Free vertices and free neighbours -/

/-- The vertices not covered by `M`. -/
noncomputable def freeSet (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => v ∉ cover M

/-- The neighbours of `u`. -/
noncomputable def nb (G : SimpleGraph V) (u : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj u w

/-- The neighbours of `u` not covered by `M`. -/
noncomputable def fnb (G : SimpleGraph V) (M : Finset (Sym2 V)) (u : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj u w ∧ w ∉ cover M

/-- The neighbours of `u` covered by `M`. -/
noncomputable def cnb (G : SimpleGraph V) (M : Finset (Sym2 V)) (u : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj u w ∧ w ∈ cover M

/-- The number of free neighbours. -/
noncomputable def fdeg (G : SimpleGraph V) (M : Finset (Sym2 V)) (u : V) : ℕ := (fnb G M u).card

lemma mem_freeSet {M : Finset (Sym2 V)} {v : V} : v ∈ freeSet M ↔ v ∉ cover M := by
  simp [freeSet]

lemma mem_nb {u w : V} : w ∈ nb G u ↔ G.Adj u w := by
  simp [nb]

lemma mem_fnb {M : Finset (Sym2 V)} {u w : V} :
    w ∈ fnb G M u ↔ G.Adj u w ∧ w ∉ cover M := by
  simp [fnb]

lemma mem_cnb {M : Finset (Sym2 V)} {u w : V} :
    w ∈ cnb G M u ↔ G.Adj u w ∧ w ∈ cover M := by
  simp [cnb]

lemma card_nb_of_regular (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (u : V) : (nb G u).card = d := by
  rw [← hreg.degree_eq u, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_nb, SimpleGraph.mem_neighborFinset]

lemma card_freeSet {M : Finset (Sym2 V)} (hM : M ∈ matchFam G Finset.univ) :
    (freeSet M).card + 2 * M.card = Fintype.card V := by
  have h : freeSet M = (cover M)ᶜ := by
    ext v
    rw [mem_freeSet, Finset.mem_compl]
  rw [h, Finset.card_compl, card_cover hM]
  have := two_mul_card_le hM
  rw [Finset.card_univ] at this
  omega

lemma fdeg_add_card_cnb (M : Finset (Sym2 V)) (u : V) :
    fdeg G M u + (cnb G M u).card = (nb G u).card := by
  rw [fdeg, ← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    rw [Finset.mem_union, mem_fnb, mem_cnb, mem_nb]
    tauto
  · rw [Finset.disjoint_left]
    intro w hw hw'
    exact (mem_fnb.mp hw).2 (mem_cnb.mp hw').2

lemma fdeg_pos {M : Finset (Sym2 V)} {u w : V} (h : w ∈ fnb G M u) : 0 < fdeg G M u :=
  Finset.card_pos.mpr ⟨w, h⟩

lemma fnb_insert_self (M : Finset (Sym2 V)) (u v : V) :
    fnb G (insert s(u, v) M) u = (fnb G M u).erase v := by
  ext w
  rw [Finset.mem_erase, mem_fnb, mem_fnb, cover_insert, Finset.mem_insert, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h2 (Or.inr (Or.inl h)), h1, fun h => h2 (Or.inr (Or.inr h))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, ?_⟩
    rintro (h | h | h)
    · exact G.ne_of_adj h2 h.symm
    · exact h1 h
    · exact h3 h

/-- After the edge `uv` is added, a free neighbour `w` of `u` has lost the free neighbour `u`. -/
lemma fdeg_insert_lt {M : Finset (Sym2 V)} {u v w : V} (hu : u ∉ cover M)
    (hw : w ∈ fnb G M u) : fdeg G (insert s(u, v) M) w < fdeg G M w := by
  have hmem : u ∈ fnb G M w := mem_fnb.mpr ⟨(mem_fnb.mp hw).1.symm, hu⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨u, hmem, ?_⟩)
  · intro x hx
    rw [mem_fnb, cover_insert] at hx
    exact mem_fnb.mpr
      ⟨hx.1, fun h => hx.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
  · intro hx
    rw [mem_fnb, cover_insert] at hx
    exact hx.2 (Finset.mem_insert_self _ _)

/-! ### The edge-adding identity -/

/-- A sum over pairs (matching, covered vertex) is a sum over triples (matching, free vertex
`u`, free neighbour `v` of `u`): add the edge `uv`. -/
theorem sum_cover_eq (Φ : Finset (Sym2 V) → V → ℚ[X]) :
    ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ cover M, Φ M u
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          Φ (insert s(u, v) M) u := by
  calc ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ cover M, Φ M u
      = ∑ M ∈ matchFam G Finset.univ, ∑ u : V, ∑ v : V,
          (if s(u, v) ∈ M then Φ M u else 0) := by
        refine Finset.sum_congr rfl fun M hM => ?_
        rw [Finset.sum_congr rfl fun u _ => sum_partner hM u (Φ M u), Finset.sum_ite_mem,
          Finset.univ_inter]
    _ = ∑ u : V, ∑ v : V, ∑ M ∈ matchFam G Finset.univ,
          (if s(u, v) ∈ M then Φ M u else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, ∑ M ∈ matchFam G Finset.univ,
          (if u ∉ cover M ∧ G.Adj u v ∧ v ∉ cover M then Φ (insert s(u, v) M) u
            else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        exact sum_insert_bij u v fun M => Φ M u
    _ = ∑ M ∈ matchFam G Finset.univ, ∑ u : V, ∑ v : V,
          (if u ∉ cover M ∧ G.Adj u v ∧ v ∉ cover M then Φ (insert s(u, v) M) u
            else 0) := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          Φ (insert s(u, v) M) u := by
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

/-! ### Sums over ordered pairs -/

lemma sum_erase_const (s : Finset V) (y : ℚ[X]) :
    ∑ v ∈ s, ∑ _w ∈ s.erase v, y = (s.card : ℚ[X]) * ((s.card : ℚ[X]) - 1) * y := by
  rw [Finset.sum_congr rfl fun v hv => by
    rw [Finset.sum_const, Finset.card_erase_of_mem hv]]
  rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [h]
    simp
  · rw [Nat.cast_sub h]
    push_cast
    ring

lemma sum_erase_comm (s : Finset V) (g : V → ℚ[X]) :
    ∑ v ∈ s, ∑ w ∈ s.erase v, g w = ∑ w ∈ s, ((s.card : ℚ[X]) - 1) * g w := by
  rw [Finset.sum_comm' (s' := fun w => s.erase w) (t' := s)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hw, nsmul_eq_mul,
      Nat.cast_sub (Finset.card_pos.mpr ⟨w, hw⟩)]
    simp
  · intro v w
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hv, hne, hw⟩
      exact ⟨⟨hne.symm, hv⟩, hw⟩
    · rintro ⟨⟨hne, hv⟩, hw⟩
      exact ⟨hv, hne.symm, hw⟩

/-- The ordered pairs (free vertex, free neighbour) form a symmetric relation. -/
lemma sum_free_pairs_swap (M : Finset (Sym2 V)) (T : V → V → ℚ[X]) :
    ∑ u ∈ freeSet M, ∑ w ∈ fnb G M u, T u w
      = ∑ u ∈ freeSet M, ∑ w ∈ fnb G M u, T w u := by
  rw [Finset.sum_comm' (s' := fun w => fnb G M w) (t' := freeSet M)]
  intro u w
  rw [mem_freeSet, mem_freeSet, mem_fnb, mem_fnb]
  constructor
  · rintro ⟨hu, hadj, hw⟩
    exact ⟨⟨hadj.symm, hu⟩, hw⟩
  · rintro ⟨⟨hadj, hu⟩, hw⟩
    exact ⟨hu, hadj.symm, hw⟩

lemma nn_of_add_self {p : ℚ[X]} (h : Nn (p + p)) : Nn p := fun k => by
  have := h k
  rw [coeff_add] at this
  linarith

lemma nn_sum_free_pairs (M : Finset (Sym2 V)) (T : V → V → ℚ[X])
    (h : ∀ u ∈ freeSet M, ∀ w ∈ fnb G M u, Nn (T u w + T w u)) :
    Nn (∑ u ∈ freeSet M, ∑ w ∈ fnb G M u, T u w) := by
  apply nn_of_add_self
  have e : ∑ u ∈ freeSet M, ∑ w ∈ fnb G M u, T u w
        + ∑ u ∈ freeSet M, ∑ w ∈ fnb G M u, T u w
      = ∑ u ∈ freeSet M, ∑ w ∈ fnb G M u, (T u w + T w u) := by
    simp only [Finset.sum_add_distrib]
    rw [add_right_inj]
    exact sum_free_pairs_swap M T
  rw [e]
  exact Nn.sum fun u hu => Nn.sum fun w hw => h u hu w hw

/-- The pointwise inequality `(a - b) (f (b-1) - f (a-1)) ≽ 0` for a decreasing family. -/
lemma nn_sub_mul_sub {f : ℕ → ℚ[X]} {d : ℕ}
    (hf : ∀ i j, i ≤ j → j + 1 ≤ d → Nn (f i - f j))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (had : a ≤ d) (hbd : b ≤ d) :
    Nn (((a : ℚ[X]) - (b : ℚ[X])) * (f (b - 1) - f (a - 1))) := by
  rcases le_total b a with h | h
  · rw [← Nat.cast_sub h]
    exact (nn_natCast _).mul (hf _ _ (by omega) (by omega))
  · have e : ((a : ℚ[X]) - (b : ℚ[X])) * (f (b - 1) - f (a - 1))
        = ((b - a : ℕ) : ℚ[X]) * (f (a - 1) - f (b - 1)) := by
      rw [Nat.cast_sub h]
      ring
    rw [e]
    exact (nn_natCast _).mul (hf _ _ (by omega) (by omega))

/-! ### The exchange inequality -/

section Exchange

variable {d : ℕ} (hdeg : ∀ u, (nb G u).card = d)

include hdeg

lemma fdeg_le (M : Finset (Sym2 V)) (u : V) : fdeg G M u ≤ d := by
  have := fdeg_add_card_cnb (G := G) M u
  rw [hdeg u] at this
  omega

lemma card_cnb (M : Finset (Sym2 V)) (u : V) : (cnb G M u).card = d - fdeg G M u := by
  have := fdeg_add_card_cnb (G := G) M u
  rw [hdeg u] at this
  omega

/-- The first half of the dual sum: pairs (free `w`, covered neighbour `u`), after deleting the
matching edge `uv` at `u`. -/
lemma sum_first (f : ℕ → ℚ[X]) :
    ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
        X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w))
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          ∑ w ∈ (fnb G M u).erase v,
            X ^ (M.card + 1) * f (fdeg G (insert s(u, v) M) w) := by
  calc ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
        X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w))
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ cover M,
          X ^ M.card * ∑ w ∈ fnb G M u, f (fdeg G M w) := by
        refine Finset.sum_congr rfl fun M _ => ?_
        have e : ∀ w ∈ freeSet M,
            X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w))
              = ∑ _u ∈ cnb G M w, X ^ M.card * f (fdeg G M w) := by
          intro w _
          rw [Finset.sum_const, card_cnb hdeg, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl e,
          Finset.sum_comm' (s' := fun u => fnb G M u) (t' := cover M)]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
        · intro w u
          rw [mem_freeSet, mem_cnb, mem_fnb]
          constructor
          · rintro ⟨hw, hadj, hu⟩
            exact ⟨⟨hadj.symm, hw⟩, hu⟩
          · rintro ⟨⟨hadj, hw⟩, hu⟩
            exact ⟨hw, hadj.symm, hu⟩
    _ = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          X ^ (insert s(u, v) M).card
            * ∑ w ∈ fnb G (insert s(u, v) M) u, f (fdeg G (insert s(u, v) M) w) :=
        sum_cover_eq fun M u => X ^ M.card * ∑ w ∈ fnb G M u, f (fdeg G M w)
    _ = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          ∑ w ∈ (fnb G M u).erase v,
            X ^ (M.card + 1) * f (fdeg G (insert s(u, v) M) w) := by
        refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u hu =>
          Finset.sum_congr rfl fun v _ => ?_
        rw [fnb_insert_self,
          Finset.card_insert_of_notMem (notMem_of_notMem_cover (mem_freeSet.mp hu)),
          Finset.mul_sum]

omit hdeg in
/-- The second half of the dual sum: a free vertex `u` and an ordered pair of distinct free
neighbours of `u`. -/
lemma sum_second (f : ℕ → ℚ[X]) :
    ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
        X ^ M.card * (X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1)
          * f (fdeg G M w - 1))
      = ∑ M ∈ matchFam G Finset.univ, ∑ u ∈ freeSet M, ∑ v ∈ fnb G M u,
          ∑ _w ∈ (fnb G M u).erase v, X ^ (M.card + 1) * f (fdeg G M u - 1) := by
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u _ => ?_
  rw [sum_erase_const, fdeg]
  ring

/-- **Lemma 3.3 in dual form.**  For a family `f` that decreases coefficientwise along
`0, …, d - 1`, the dual sum has nonnegative coefficients. -/
theorem exchange_nn (f : ℕ → ℚ[X])
    (hf : ∀ i j, i ≤ j → j + 1 ≤ d → Nn (f i - f j)) :
    Nn (∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
      X ^ M.card * (((d - fdeg G M w : ℕ) : ℚ[X]) * f (fdeg G M w)
        - X * (fdeg G M w : ℚ[X]) * ((fdeg G M w : ℚ[X]) - 1) * f (fdeg G M w - 1))) := by
  have key : ∑ M ∈ matchFam G Finset.univ, ∑ w ∈ freeSet M,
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
  rw [key]
  refine Nn.add ?_ ?_
  · -- adding the edge `uv` lowers the free degree of `w` by at least one
    refine Nn.sum fun M _ => Nn.sum fun u hu => Nn.sum fun v _ => Nn.sum fun w hw => ?_
    have hw' : w ∈ fnb G M u := Finset.mem_of_mem_erase hw
    have hlt : fdeg G (insert s(u, v) M) w < fdeg G M w :=
      fdeg_insert_lt (mem_freeSet.mp hu) hw'
    have hle := fdeg_le hdeg M w
    exact ((nn_X.pow _)).mul (hf _ _ (by omega) (by omega))
  · -- symmetrize over the ordered pair `(u, w)`
    refine Nn.sum fun M _ => nn_sum_free_pairs M _ fun u hu w hw => ?_
    have hu' : u ∈ fnb G M w := mem_fnb.mpr ⟨(mem_fnb.mp hw).1.symm, mem_freeSet.mp hu⟩
    have e : ((fdeg G M u : ℚ[X]) - 1)
          * (X ^ (M.card + 1) * (f (fdeg G M w - 1) - f (fdeg G M u - 1)))
        + ((fdeg G M w : ℚ[X]) - 1)
          * (X ^ (M.card + 1) * (f (fdeg G M u - 1) - f (fdeg G M w - 1)))
        = X ^ (M.card + 1) * (((fdeg G M u : ℚ[X]) - (fdeg G M w : ℚ[X]))
          * (f (fdeg G M w - 1) - f (fdeg G M u - 1))) := by
      ring
    rw [e]
    exact (nn_X.pow _).mul (nn_sub_mul_sub hf (fdeg_pos hw) (fdeg_pos hu')
      (fdeg_le hdeg M u) (fdeg_le hdeg M w))

end Exchange

end OneBlock

end UpperMatching
