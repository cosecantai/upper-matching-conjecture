import UpperMatching.Interior.BadEdges.Exchange

/-!
# Lemma 4.7, step 2: the lower bound for the expected number of tuples

`Lemma46 Γ y P` records the conclusions of Lemma 4.6 for one instance.  From it:
for each configuration of step 1 the three edges `uw, vz, st` are in the random matching with
probability at least `1/(P d³)`, and conditionally the four free degrees are at most `L` with
probability at least one half when `L ≥ 8 P` (Markov).  The tuples with `W_{st} ≠ 0` are
discarded at a cost `2 N (1+L)² E W` (`proof.md`, line 442).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching.BadEdges

/-- The conclusions of Lemma 4.6 (`BoundedDeletionEdges` with at most three edges) for one
instance. -/
structure Lemma46 (Γ : Inst) (y P : ℝ) : Prop where
  ypos : 0 < y
  yle : y ≤ Γ.d
  one_le : 1 ≤ P
  bd : ∀ L ∈ matchFam Γ.G Finset.univ, L.card ≤ 3 →
    1 / (P * (Γ.d : ℝ) ^ L.card) ≤ Γ.expect y (fun M => if L ⊆ M then 1 else 0) ∧
    Γ.expect y (fun M => if L ⊆ M then 1 else 0) ≤ P / (Γ.d : ℝ) ^ L.card ∧
    ∀ v : Γ.V, Γ.expect y (fun M => if L ⊆ M then (Γ.freeDeg M v : ℝ) else 0)
      ≤ P * Γ.expect y (fun M => if L ⊆ M then 1 else 0)

/-- The tuples before discarding: as `Tup` without the condition `W_{st} = 0`. -/
structure Pre (Γ : Inst) (L : ℕ) (M : Finset (Sym2 Γ.V)) (u v w z s t : Γ.V) : Prop where
  bad : BadO Γ (u, v)
  geo : Geo Γ u v w z s t
  uw : s(u, w) ∈ M
  vz : s(v, z) ∈ M
  st : s(s, t) ∈ M
  cu : Γ.freeDeg M u ≤ L
  cv : Γ.freeDeg M v ≤ L
  cs : Γ.freeDeg M s ≤ L
  ct : Γ.freeDeg M t ≤ L

/-- The discarded tuples: `uw, vz, st ∈ M`, free degrees of `s, t` at most `L`, `W_{st} ≠ 0`. -/
structure Disc (Γ : Inst) (L : ℕ) (M : Finset (Sym2 Γ.V)) (u v w z s t : Γ.V) : Prop where
  bad : BadO Γ (u, v)
  uw : s(u, w) ∈ M
  vz : s(v, z) ∈ M
  st : s(s, t) ∈ M
  cs : Γ.freeDeg M s ≤ L
  ct : Γ.freeDeg M t ≤ L
  wst : Γ.Wedge M s t ≠ 0

variable {Γ : Inst}

lemma mem_cover_insert {M : Finset (Sym2 Γ.V)} {a b x : Γ.V} :
    x ∈ cover (insert s(a, b) M) ↔ x = a ∨ x = b ∨ x ∈ cover M := by
  simp only [mem_cover, Finset.mem_insert, exists_eq_or_imp, Sym2.mem_iff, or_assoc]

lemma insert_mem_matchFam {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ)
    {a b : Γ.V} (hab : Γ.G.Adj a b) (ha : a ∉ cover M) (hb : b ∉ cover M) :
    insert s(a, b) M ∈ matchFam Γ.G Finset.univ := by
  have hM' := mem_matchFam.mp hM
  rw [mem_matchFam]
  have key : ∀ f ∈ M, ∀ x : Γ.V, x ∈ s(a, b) → x ∉ f := by
    intro f hf x hx hxf
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ha (mem_cover.mpr ⟨f, hf, hxf⟩)
    · exact hb (mem_cover.mpr ⟨f, hf, hxf⟩)
  refine ⟨fun e he => ?_, fun e he f hf hne x hxe hxf => ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨(SimpleGraph.mem_edgeSet _).mpr hab, fun _ _ => Finset.mem_univ _⟩
    · exact hM'.1 e he
  · rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hne rfl
      · exact key f hf x hxe hxf
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact key e he x hxf hxe
      · exact hM'.2 e he f hf hne x hxe hxf

/-- The three edges of a configuration form a matching. -/
lemma three_edges {u v w z s t : Γ.V} (huv : Γ.G.Adj u v) (g : Geo Γ u v w z s t) :
    ({s(u, w), s(v, z), s(s, t)} : Finset (Sym2 Γ.V)) ∈ matchFam Γ.G Finset.univ := by
  have h1 : insert s(s, t) (∅ : Finset (Sym2 Γ.V)) ∈ matchFam Γ.G Finset.univ :=
    insert_mem_matchFam (empty_mem_matchFam _) g.st (by simp [mem_cover]) (by simp [mem_cover])
  have h2 : insert s(v, z) (insert s(s, t) (∅ : Finset (Sym2 Γ.V))) ∈ matchFam Γ.G Finset.univ := by
    refine insert_mem_matchFam h1 g.vz ?_ ?_
    · rw [mem_cover_insert]
      simp [mem_cover, g.sv.symm, g.tv.symm]
    · rw [mem_cover_insert]
      simp [mem_cover, g.sz.symm, g.tz.symm]
  have h3 : insert s(u, w) (insert s(v, z) (insert s(s, t) (∅ : Finset (Sym2 Γ.V))))
      ∈ matchFam Γ.G Finset.univ := by
    refine insert_mem_matchFam h2 g.uw ?_ ?_
    · rw [mem_cover_insert, mem_cover_insert]
      simp [mem_cover, huv.ne, g.zu.symm, g.su.symm, g.tu.symm]
    · rw [mem_cover_insert, mem_cover_insert]
      simp [mem_cover, g.wv, g.zw.symm, g.ws.ne, g.tw.symm]
  exact h3

/-- Step 2, the probability of one configuration (`proof.md`, line 442; Lemma 4.6 and Markov). -/
lemma expect_pre_ge {y P : ℝ} (h46 : Lemma46 Γ y P) {L : ℕ} (hL : 8 * P ≤ L)
    {u v w z s t : Γ.V} (hbad : BadO Γ (u, v)) (g : Geo Γ u v w z s t) :
    1 / (2 * P * (Γ.d : ℝ) ^ 3)
      ≤ Γ.expect y (fun M => if Pre Γ L M u v w z s t then 1 else 0) := by
  have hP := h46.one_le
  have hd : (1 : ℝ) ≤ Γ.d := by
    have h0 : (0 : ℝ) < Γ.d := h46.ypos.trans_le h46.yle
    have : 0 < Γ.d := by exact_mod_cast h0
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith
  set Ls : Finset (Sym2 Γ.V) := {s(u, w), s(v, z), s(s, t)} with hLs
  have hmem : Ls ∈ matchFam Γ.G Finset.univ := three_edges hbad.1 g
  have hcard : Ls.card ≤ 3 := Finset.card_le_three
  obtain ⟨hlow, -, hfree⟩ := h46.bd Ls hmem hcard
  set p := Γ.expect y (fun M => if Ls ⊆ M then 1 else 0) with hp
  have hp3 : 1 / (P * (Γ.d : ℝ) ^ 3) ≤ p := by
    refine le_trans ?_ hlow
    have h1 : (Γ.d : ℝ) ^ Ls.card ≤ (Γ.d : ℝ) ^ 3 := pow_le_pow_right₀ hd hcard
    have h2 : (0 : ℝ) < (Γ.d : ℝ) ^ Ls.card := by positivity
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hsub : ∀ M : Finset (Sym2 Γ.V), Ls ⊆ M ↔ s(u, w) ∈ M ∧ s(v, z) ∈ M ∧ s(s, t) ∈ M := by
    intro M
    simp only [hLs, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  -- the pointwise Markov inequality
  have hpt : ∀ M ∈ matchFam Γ.G Finset.univ,
      (if Ls ⊆ M then (1 : ℝ) else 0) - 1 / (L : ℝ) *
        ((if Ls ⊆ M then (Γ.freeDeg M u : ℝ) else 0) + ((if Ls ⊆ M then (Γ.freeDeg M v : ℝ) else 0)
          + ((if Ls ⊆ M then (Γ.freeDeg M s : ℝ) else 0)
            + (if Ls ⊆ M then (Γ.freeDeg M t : ℝ) else 0))))
        ≤ if Pre Γ L M u v w z s t then 1 else 0 := by
    intro M _
    by_cases hs : Ls ⊆ M
    · have hs' := (hsub M).mp hs
      simp only [hs, ↓reduceIte]
      by_cases hall : Γ.freeDeg M u ≤ L ∧ Γ.freeDeg M v ≤ L ∧ Γ.freeDeg M s ≤ L ∧
          Γ.freeDeg M t ≤ L
      · have hpre : Pre Γ L M u v w z s t :=
          ⟨hbad, g, hs'.1, hs'.2.1, hs'.2.2, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
        simp only [hpre, ↓reduceIte]
        have : (0 : ℝ) ≤ 1 / (L : ℝ) * ((Γ.freeDeg M u : ℝ) + ((Γ.freeDeg M v : ℝ)
            + ((Γ.freeDeg M s : ℝ) + (Γ.freeDeg M t : ℝ)))) := by positivity
        linarith
      · have hpre : ¬ Pre Γ L M u v w z s t := fun h => hall ⟨h.cu, h.cv, h.cs, h.ct⟩
        simp only [hpre, ↓reduceIte]
        have hnat : L ≤ Γ.freeDeg M u + (Γ.freeDeg M v + (Γ.freeDeg M s + Γ.freeDeg M t)) := by
          omega
        have hreal : (L : ℝ) ≤ (Γ.freeDeg M u : ℝ) + ((Γ.freeDeg M v : ℝ)
            + ((Γ.freeDeg M s : ℝ) + (Γ.freeDeg M t : ℝ))) := by exact_mod_cast hnat
        have : (1 : ℝ) ≤ 1 / (L : ℝ) * ((Γ.freeDeg M u : ℝ) + ((Γ.freeDeg M v : ℝ)
            + ((Γ.freeDeg M s : ℝ) + (Γ.freeDeg M t : ℝ)))) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hLpos]
          linarith
        linarith
    · have hpre : ¬ Pre Γ L M u v w z s t := fun h => hs ((hsub M).mpr ⟨h.uw, h.vz, h.st⟩)
      simp only [hs, hpre, ↓reduceIte]
      norm_num
  have hE := expect_mono Γ h46.ypos.le hpt
  rw [expect_sub, expect_const_mul, expect_add, expect_add, expect_add] at hE
  have hu := hfree u
  have hv := hfree v
  have hs := hfree s
  have ht := hfree t
  have hp0 : 0 ≤ p := le_trans (by positivity) hp3
  have hinv : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  have hsum : 1 / (L : ℝ) *
      (Γ.expect y (fun M => if Ls ⊆ M then (Γ.freeDeg M u : ℝ) else 0)
        + (Γ.expect y (fun M => if Ls ⊆ M then (Γ.freeDeg M v : ℝ) else 0)
          + (Γ.expect y (fun M => if Ls ⊆ M then (Γ.freeDeg M s : ℝ) else 0)
            + Γ.expect y (fun M => if Ls ⊆ M then (Γ.freeDeg M t : ℝ) else 0))))
      ≤ p / 2 := by
    calc _ ≤ 1 / (L : ℝ) * (4 * (P * p)) := mul_le_mul_of_nonneg_left (by linarith) hinv
      _ = (4 * P / L) * p := by ring
      _ ≤ (1 / 2) * p := by
          refine mul_le_mul_of_nonneg_right ?_ hp0
          rw [div_le_iff₀ hLpos]
          linarith
      _ = p / 2 := by ring
  have hfin : p / 2 ≤ Γ.expect y (fun M => if Pre Γ L M u v w z s t then 1 else 0) := by
    linarith
  refine le_trans ?_ hfin
  have : 1 / (2 * P * (Γ.d : ℝ) ^ 3) = 1 / (P * (Γ.d : ℝ) ^ 3) / 2 := by
    field_simp
  rw [this]
  linarith

lemma cnt_pair_ge_mul {α β : Type*} [Fintype α] [Fintype β] (a : α → Prop) (b : α → β → Prop)
    {B k : ℕ} (hB : ∀ x, a x → B ≤ k * cnt (b x)) :
    cnt a * B ≤ k * cnt (fun p : α × β => a p.1 ∧ b p.1 p.2) := by
  rw [cnt_pair, cnt_eq_sum a, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : a x
  · simpa [hx] using hB x hx
  · simp [hx]

/-- Step 1 summed over the oriented bad edges: at least `N d⁴ / 80` pairs of an oriented bad
edge and a configuration. -/
lemma cnt_good (hd : 800 ≤ Γ.d) :
    NO Γ * Γ.d ^ 4 ≤ 80 * cnt (onT (Γ := Γ) fun u v w z s t => BadO Γ (u, v) ∧ Geo Γ u v w z s t) :=
  cnt_pair_ge_mul (BadO Γ) (fun p (q : Γ.V × Γ.V × Γ.V × Γ.V) =>
    Geo Γ p.1 p.2 q.1 q.2.1 q.2.2.1 q.2.2.2) fun _ hp => geo_count Γ hp hd

/-- Step 2: the expected number of tuples before discarding is at least `N d / (160 P)`. -/
lemma expect_cnt_pre_ge {y P : ℝ} (h46 : Lemma46 Γ y P) (hd : 800 ≤ Γ.d) {L : ℕ}
    (hL : 8 * P ≤ L) :
    (NO Γ : ℝ) * Γ.d / (160 * P) ≤ Γ.expect y (fun M => (cnt (onT (Pre Γ L M)) : ℝ)) := by
  have hP := h46.one_le
  have hd0 : (0 : ℝ) < Γ.d := h46.ypos.trans_le h46.yle
  rw [expect_cnt]
  have hc := cnt_good (Γ := Γ) hd
  have hc' : (NO Γ : ℝ) * (Γ.d : ℝ) ^ 4
      ≤ 80 * (cnt (onT (Γ := Γ) fun u v w z s t => BadO Γ (u, v) ∧ Geo Γ u v w z s t) : ℝ) := by
    exact_mod_cast hc
  rw [cnt_cast] at hc'
  have hterm : ∀ τ : Tuple Γ,
      (if onT (Γ := Γ) (fun u v w z s t => BadO Γ (u, v) ∧ Geo Γ u v w z s t) τ then (1 : ℝ) else 0)
        * (1 / (2 * P * (Γ.d : ℝ) ^ 3))
      ≤ Γ.expect y (fun M => if onT (Pre Γ L M) τ then 1 else 0) := by
    intro τ
    by_cases hτ : onT (Γ := Γ) (fun u v w z s t => BadO Γ (u, v) ∧ Geo Γ u v w z s t) τ
    · simp only [hτ, ↓reduceIte, one_mul]
      exact expect_pre_ge h46 hL hτ.1 hτ.2
    · simp only [hτ, ↓reduceIte, zero_mul]
      exact expect_nonneg Γ h46.ypos.le fun M _ => by split_ifs <;> norm_num
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (Tuple Γ))) => hterm τ
  rw [← Finset.sum_mul] at hsum
  refine le_trans ?_ hsum
  have hpos : (0 : ℝ) < 1 / (2 * P * (Γ.d : ℝ) ^ 3) := by positivity
  have h1 : (NO Γ : ℝ) * (Γ.d : ℝ) ^ 4 * (1 / (2 * P * (Γ.d : ℝ) ^ 3))
      ≤ 80 * (∑ τ : Tuple Γ,
        if onT (Γ := Γ) (fun u v w z s t => BadO Γ (u, v) ∧ Geo Γ u v w z s t) τ then (1 : ℝ)
          else 0) * (1 / (2 * P * (Γ.d : ℝ) ^ 3)) :=
    mul_le_mul_of_nonneg_right hc' hpos.le
  have h2 : (NO Γ : ℝ) * Γ.d / (160 * P)
      = (NO Γ : ℝ) * (Γ.d : ℝ) ^ 4 * (1 / (2 * P * (Γ.d : ℝ) ^ 3)) / 80 := by
    field_simp
    ring
  rw [h2]
  linarith

/-- The discarded tuples (`proof.md`, line 442): for a fixed matching and oriented bad edge,
`w, z` are determined and there are at most `2 (1+L)² W` choices of `(s, t)`. -/
lemma cnt_disc_le {M : Finset (Sym2 Γ.V)} (hM : M ∈ matchFam Γ.G Finset.univ) (L : ℕ) :
    (cnt (onT (Disc Γ L M)) : ℝ) ≤ 2 * (NO Γ : ℝ) * (1 + (L : ℝ)) ^ 2 * Γ.W M := by
  have h := cnt_quad_le' (onT (Disc Γ L M))
    (fun p : Γ.V × Γ.V => BadO Γ p)
    (fun p w => s(p.1, w) ∈ M)
    (fun p _ z => s(p.2, z) ∈ M)
    (fun _ _ _ (q : Γ.V × Γ.V) => s(q.1, q.2) ∈ M ∧
      1 / (1 + (L : ℝ)) ^ 2 ≤ Γ.Wedge M q.1 q.2)
    (A := NO Γ) (B := 1) (C := 1)
    (fun p hp => ⟨hp.bad, hp.uw, hp.vz, hp.st, Wedge_ge_of_ne_zero Γ hp.cs hp.ct hp.wst⟩)
    le_rfl
    (fun p _ => cnt_le_one fun a b ha hb => partner_unique hM ha hb)
    (fun p _ _ _ => cnt_le_one fun a b ha hb => partner_unique hM ha hb)
    (fun p w _ _ _ _ => le_rfl)
  have hw := cnt_wedge_le Γ M (1 / (1 + (L : ℝ)) ^ 2)
  set E : ℕ := cnt fun q : Γ.V × Γ.V =>
    s(q.1, q.2) ∈ M ∧ 1 / (1 + (L : ℝ)) ^ 2 ≤ Γ.Wedge M q.1 q.2 with hE
  have hKpos : (0 : ℝ) < (1 + (L : ℝ)) ^ 2 := by positivity
  have hE' : (E : ℝ) ≤ 2 * (1 + (L : ℝ)) ^ 2 * Γ.W M := by
    have : (E : ℝ) = (1 + (L : ℝ)) ^ 2 * (1 / (1 + (L : ℝ)) ^ 2 * E) := by
      field_simp
    rw [this]
    calc (1 + (L : ℝ)) ^ 2 * (1 / (1 + (L : ℝ)) ^ 2 * E) ≤ (1 + (L : ℝ)) ^ 2 * (2 * Γ.W M) :=
          mul_le_mul_of_nonneg_left hw hKpos.le
      _ = 2 * (1 + (L : ℝ)) ^ 2 * Γ.W M := by ring
  have h' : (cnt (onT (Disc Γ L M)) : ℝ) ≤ ((NO Γ * 1 * 1 * E : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hN : (0 : ℝ) ≤ NO Γ := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hE' hN]

/-- Step 2 (`proof.md`, line 442): the lower half of (C.11),
`E #𝒯 ≥ N d / (160 P) - 2 N (1+L)² E W`. -/
theorem lower_bound {y P : ℝ} (h46 : Lemma46 Γ y P) (hd : 800 ≤ Γ.d) {L : ℕ}
    (hL : 8 * P ≤ L) :
    (NO Γ : ℝ) * Γ.d / (160 * P) - 2 * (NO Γ : ℝ) * (1 + (L : ℝ)) ^ 2 * Γ.expect y Γ.W
      ≤ Γ.expect y (fun M => (cnt (onT (Tup Γ L M)) : ℝ)) := by
  have h1 := expect_cnt_pre_ge h46 hd hL
  have h2 : Γ.expect y (fun M => (cnt (onT (Pre Γ L M)) : ℝ))
      ≤ Γ.expect y (fun M => (cnt (onT (Tup Γ L M)) : ℝ)
          + 2 * (NO Γ : ℝ) * (1 + (L : ℝ)) ^ 2 * Γ.W M) := by
    refine expect_mono Γ h46.ypos.le fun M hM => ?_
    have hsplit : cnt (onT (Pre Γ L M)) ≤ cnt (onT (Tup Γ L M)) + cnt (onT (Disc Γ L M)) := by
      refine (cnt_mono fun τ hτ => ?_).trans (cnt_or_le _ _)
      have hτ' : Pre Γ L M τ.1.1 τ.1.2 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2 := hτ
      by_cases hw : Γ.Wedge M τ.2.2.2.1 τ.2.2.2.2 = 0
      · exact Or.inl (show Tup Γ L M τ.1.1 τ.1.2 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2 from
          ⟨hτ'.bad, hτ'.geo, hτ'.uw, hτ'.vz, hτ'.st, hτ'.cu, hτ'.cv, hτ'.cs, hτ'.ct, hw⟩)
      · exact Or.inr (show Disc Γ L M τ.1.1 τ.1.2 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2 from
          ⟨hτ'.bad, hτ'.uw, hτ'.vz, hτ'.st, hτ'.cs, hτ'.ct, hw⟩)
    have hsplit' : (cnt (onT (Pre Γ L M)) : ℝ)
        ≤ (cnt (onT (Tup Γ L M)) : ℝ) + (cnt (onT (Disc Γ L M)) : ℝ) := by
      exact_mod_cast hsplit
    linarith [cnt_disc_le hM L]
  rw [expect_add, expect_const_mul] at h2
  linarith

end UpperMatching.BadEdges
