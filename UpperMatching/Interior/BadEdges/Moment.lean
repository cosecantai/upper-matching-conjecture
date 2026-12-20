import UpperMatching.Interior.BadEdges.Lower

/-!
# Lemma 4.7, step 4: the second moment and the inequality for one instance

`E J₀² ≤ 2 N P / d + N² P / d²` (one- and two-edge bounds of Lemma 4.6; two different edges
with a common end are not both in a matching), and then, by (C.11) and the inequality
`J m ≤ J²/(2μ) + μ m²/2` (in place of Cauchy–Schwarz),
`β ≤ 2 K² P (1 + β) · E W / d` with `β = N / d` and `K = 640 P (L+2)² (L+3)²`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching.BadEdges

variable {Γ : Inst}

lemma cnt_prod {α β : Type*} [Fintype α] [Fintype β] (a : α → Prop) (b : β → Prop) :
    cnt (fun q : α × β => a q.1 ∧ b q.2) = cnt a * cnt b :=
  le_antisymm (cnt_pair_le a (fun _ => b) le_rfl fun _ _ => le_rfl)
    (cnt_pair_ge a (fun _ => b) le_rfl fun _ _ => le_rfl)

lemma ite_le_ite {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

lemma singleton_mem_matchFam {a b : Γ.V} (hab : Γ.G.Adj a b) :
    ({s(a, b)} : Finset (Sym2 Γ.V)) ∈ matchFam Γ.G Finset.univ := by
  have h : insert s(a, b) (∅ : Finset (Sym2 Γ.V)) ∈ matchFam Γ.G Finset.univ :=
    insert_mem_matchFam (empty_mem_matchFam _) hab (by simp [mem_cover]) (by simp [mem_cover])
  exact h

/-- Both oriented bad edges of the pair `q` are matched. -/
def Both (Γ : Inst) (M : Finset (Sym2 Γ.V)) (q : (Γ.V × Γ.V) × (Γ.V × Γ.V)) : Prop :=
  (BadO Γ q.1 ∧ s(q.1.1, q.1.2) ∈ M) ∧ (BadO Γ q.2 ∧ s(q.2.1, q.2.2) ∈ M)

/-- The two oriented bad edges of the pair `q` are the same edge. -/
def Same (Γ : Inst) (q : (Γ.V × Γ.V) × (Γ.V × Γ.V)) : Prop :=
  BadO Γ q.1 ∧ (q.2 = q.1 ∨ q.2 = q.1.swap)

/-- A pair of oriented bad edges. -/
def TwoBad (Γ : Inst) (q : (Γ.V × Γ.V) × (Γ.V × Γ.V)) : Prop :=
  BadO Γ q.1 ∧ BadO Γ q.2

/-- The probability that two given oriented bad edges are both matched. -/
lemma expect_two_le {y P : ℝ} (h46 : Lemma46 Γ y P) (q : (Γ.V × Γ.V) × (Γ.V × Γ.V)) :
    Γ.expect y (fun M => if Both Γ M q then 1 else 0)
      ≤ (if Same Γ q then (1 : ℝ) else 0) * (P / Γ.d)
        + (if TwoBad Γ q then (1 : ℝ) else 0) * (P / (Γ.d : ℝ) ^ 2) := by
  have hP := h46.one_le
  have hy := h46.ypos.le
  have hd0 : (0 : ℝ) < Γ.d := h46.ypos.trans_le h46.yle
  have hnn1 : (0 : ℝ) ≤ (if Same Γ q then (1 : ℝ) else 0)
      * (P / Γ.d) := by
    split_ifs
    · positivity
    · simp
  have hnn2 : (0 : ℝ) ≤ (if TwoBad Γ q then (1 : ℝ) else 0)
      * (P / (Γ.d : ℝ) ^ 2) := by
    split_ifs
    · positivity
    · simp
  by_cases hb : TwoBad Γ q
  swap
  · -- the event is empty
    have h0 : Γ.expect y (fun M => if Both Γ M q then 1 else 0) = Γ.expect y (fun _ => 0) :=
      expect_congr Γ fun M _ => by
        have : ¬ Both Γ M q :=
          fun h => hb ⟨h.1.1, h.2.1⟩
        rw [ite_eq_right this]
    rw [h0, expect_const Γ hy]
    linarith
  by_cases he : s(q.1.1, q.1.2) = s(q.2.1, q.2.2)
  · -- the same edge
    have hB1 : Same Γ q := by
      refine ⟨hb.1, ?_⟩
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1.symm h2.symm)
      · exact Or.inr (Prod.ext h2.symm h1.symm)
    have hL := singleton_mem_matchFam hb.1.1
    obtain ⟨-, hup, -⟩ := h46.bd _ hL (by simp)
    rw [Finset.card_singleton, pow_one] at hup
    have hle : Γ.expect y (fun M => if Both Γ M q then 1 else 0)
        ≤ Γ.expect y (fun M => if ({s(q.1.1, q.1.2)} : Finset (Sym2 Γ.V)) ⊆ M then 1 else 0) := by
      exact expect_mono Γ hy fun M _ => ite_le_ite fun h =>
        Finset.singleton_subset_iff.mpr h.1.2
    rw [ite_eq_left hB1, ite_eq_left hb, one_mul, one_mul]
    have : (0 : ℝ) ≤ P / (Γ.d : ℝ) ^ 2 := by positivity
    linarith
  · -- two different edges
    rw [ite_eq_left hb, one_mul]
    by_cases hL : ({s(q.1.1, q.1.2), s(q.2.1, q.2.2)} : Finset (Sym2 Γ.V))
        ∈ matchFam Γ.G Finset.univ
    · have hcard : ({s(q.1.1, q.1.2), s(q.2.1, q.2.2)} : Finset (Sym2 Γ.V)).card = 2 :=
        Finset.card_pair he
      obtain ⟨-, hup, -⟩ := h46.bd _ hL (hcard.le.trans (by norm_num))
      rw [hcard] at hup
      have hle : Γ.expect y (fun M => if Both Γ M q then 1 else 0)
          ≤ Γ.expect y (fun M =>
            if ({s(q.1.1, q.1.2), s(q.2.1, q.2.2)} : Finset (Sym2 Γ.V)) ⊆ M then 1 else 0) := by
        refine expect_mono Γ hy fun M _ => ite_le_ite fun h => ?_
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h.1.2, h.2.2⟩
      linarith
    · have h0 : Γ.expect y (fun M => if Both Γ M q then 1 else 0) = Γ.expect y (fun _ => 0) :=
        expect_congr Γ fun M hM => by
          have : ¬ Both Γ M q := by
            intro h
            refine hL (subset_mem_matchFam hM ?_)
            rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h.1.2, h.2.2⟩
          rw [ite_eq_right this]
      rw [h0, expect_const Γ hy]
      have : (0 : ℝ) ≤ P / (Γ.d : ℝ) ^ 2 := by positivity
      linarith

/-- Step 4 (`proof.md`, line 450): `E J₀² ≤ 2 N P / d + N² P / d²`. -/
theorem second_moment {y P : ℝ} (h46 : Lemma46 Γ y P) :
    Γ.expect y (fun M => (J0 Γ M : ℝ) ^ 2)
      ≤ 2 * (NO Γ : ℝ) * (P / Γ.d) + (NO Γ : ℝ) ^ 2 * (P / (Γ.d : ℝ) ^ 2) := by
  have hP := h46.one_le
  have hd0 : (0 : ℝ) < Γ.d := h46.ypos.trans_le h46.yle
  have hsq : ∀ M : Finset (Sym2 Γ.V), (J0 Γ M : ℝ) ^ 2
      = (cnt (Both Γ M) : ℝ) := by
    intro M
    have hc : cnt (Both Γ M) = J0 Γ M * J0 Γ M :=
      cnt_prod (fun p : Γ.V × Γ.V => BadO Γ p ∧ s(p.1, p.2) ∈ M)
        (fun p : Γ.V × Γ.V => BadO Γ p ∧ s(p.1, p.2) ∈ M)
    rw [hc]
    push_cast
    ring
  have hE : Γ.expect y (fun M => (J0 Γ M : ℝ) ^ 2)
      = Γ.expect y (fun M => (cnt (Both Γ M) : ℝ)) :=
    expect_congr Γ fun M _ => hsq M
  rw [hE, expect_cnt]
  refine (Finset.sum_le_sum fun q _ => expect_two_le h46 q).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← cnt_cast, ← cnt_cast]
  have h1 : cnt (Same Γ) ≤ NO Γ * 2 :=
    cnt_pair_le (BadO Γ) (fun p p' => p' = p ∨ p' = p.swap) le_rfl fun p _ =>
      (cnt_le_of_subset {p, p.swap} fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact ha).trans Finset.card_le_two
  have h2 : cnt (TwoBad Γ) = NO Γ * NO Γ := cnt_prod (BadO Γ) (BadO Γ)
  have h1' : (cnt (Same Γ) : ℝ) ≤ 2 * (NO Γ : ℝ) := by
    have : (cnt (Same Γ) : ℝ) ≤ ((NO Γ * 2 : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at this
    linarith
  rw [h2]
  have hpd : (0 : ℝ) ≤ P / Γ.d := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1' hpd
  have h4 : (((NO Γ * NO Γ : ℕ)) : ℝ) * (P / (Γ.d : ℝ) ^ 2)
      = (NO Γ : ℝ) ^ 2 * (P / (Γ.d : ℝ) ^ 2) := by
    push_cast
    ring
  rw [h4]
  linarith

/-- The inequality for one instance: with `β = N/d`, `K = 640 P (L+2)² (L+3)²` and
`ε = E W / d`, if `d ≥ 800`, `L ≥ 8 P` and `640 P (1+L)² ε ≤ 1`, then
`β ≤ 2 K² P (1 + β) ε`. -/
theorem instance_bound {y P : ℝ} (h46 : Lemma46 Γ y P) (hd : 800 ≤ Γ.d) {L : ℕ}
    (hL : 8 * P ≤ L)
    (hsmall : 640 * P * (1 + (L : ℝ)) ^ 2 * (Γ.expect y Γ.W / Γ.d) ≤ 1) :
    (NO Γ : ℝ) / Γ.d ≤ 2 * (640 * P * (((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2)) ^ 2 * P *
      (1 + (NO Γ : ℝ) / Γ.d) * (Γ.expect y Γ.W / Γ.d) := by
  have hP := h46.one_le
  have hy := h46.ypos
  have hd0 : (0 : ℝ) < Γ.d := h46.ypos.trans_le h46.yle
  have hN : (0 : ℝ) ≤ NO Γ := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hEW : 0 ≤ Γ.expect y Γ.W := expect_nonneg Γ hy.le fun M _ => W_nonneg Γ M
  set ε := Γ.expect y Γ.W / Γ.d with hε
  have hε0 : 0 ≤ ε := div_nonneg hEW hd0.le
  set β := (NO Γ : ℝ) / Γ.d with hβ
  have hβ0 : 0 ≤ β := div_nonneg hN hd0.le
  set A := ((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2 with hA
  have hA1 : 1 ≤ A := by
    have h2 : (1 : ℝ) ≤ ((L : ℝ) + 2) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ ((L : ℝ) + 3) ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ A := mul_le_mul h2 h3 zero_le_one (by positivity)
  set K := 640 * P * A with hK
  have hKpos : 0 < K := by positivity
  set X := Γ.expect y (fun M => (J0 Γ M : ℝ) * min 1 (Γ.W M / Γ.d)) with hX
  set S := Γ.expect y (fun M => (J0 Γ M : ℝ) ^ 2) with hS
  have hEWeq : Γ.expect y Γ.W = ε * Γ.d := by rw [hε]; field_simp
  have hNeq : (NO Γ : ℝ) = β * Γ.d := by rw [hβ]; field_simp
  -- (i) β ≤ K X
  have h_i : β ≤ K * X := by
    have hlow := lower_bound h46 hd hL
    have hup := exchange_bound (Γ := Γ) hy h46.yle L
    rw [← hX] at hup
    rw [hEWeq, hNeq] at hlow
    have hsm : 2 * (1 + (L : ℝ)) ^ 2 * ε ≤ 1 / (320 * P) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hchain : β * (Γ.d : ℝ) ^ 2 / (320 * P) ≤ 2 * A * (Γ.d : ℝ) ^ 2 * X := by
      have h1 : β * Γ.d * Γ.d / (160 * P) - 2 * (β * Γ.d) * (1 + (L : ℝ)) ^ 2 * (ε * Γ.d)
          ≤ 2 * ((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2 * (Γ.d : ℝ) ^ 2 * X := hlow.trans hup
      have h2 : 2 * (β * Γ.d) * (1 + (L : ℝ)) ^ 2 * (ε * Γ.d)
          ≤ β * (Γ.d : ℝ) ^ 2 / (320 * P) := by
        calc 2 * (β * Γ.d) * (1 + (L : ℝ)) ^ 2 * (ε * Γ.d)
            = β * (Γ.d : ℝ) ^ 2 * (2 * (1 + (L : ℝ)) ^ 2 * ε) := by ring
          _ ≤ β * (Γ.d : ℝ) ^ 2 * (1 / (320 * P)) :=
              mul_le_mul_of_nonneg_left hsm (by positivity)
          _ = β * (Γ.d : ℝ) ^ 2 / (320 * P) := by ring
      have h3 : β * Γ.d * Γ.d / (160 * P)
          = β * (Γ.d : ℝ) ^ 2 / (320 * P) + β * (Γ.d : ℝ) ^ 2 / (320 * P) := by
        field_simp
        ring
      have h4 : 2 * ((L : ℝ) + 2) ^ 2 * ((L : ℝ) + 3) ^ 2 * (Γ.d : ℝ) ^ 2 * X
          = 2 * A * (Γ.d : ℝ) ^ 2 * X := by rw [hA]; ring
      linarith
    have hd2 : (0 : ℝ) < (Γ.d : ℝ) ^ 2 := by positivity
    have h5 : β * (Γ.d : ℝ) ^ 2 ≤ (K * X) * (Γ.d : ℝ) ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 320 * P)).mp hchain
      rw [hK]
      linarith
    exact le_of_mul_le_mul_right h5 hd2
  -- (ii) X ≤ S / (2 μ) + μ ε / 2
  have h_ii : ∀ μ : ℝ, 0 < μ → X ≤ S / (2 * μ) + μ * ε / 2 := by
    intro μ hμ
    have hpt : ∀ M ∈ matchFam Γ.G Finset.univ, (J0 Γ M : ℝ) * min 1 (Γ.W M / Γ.d)
        ≤ 1 / (2 * μ) * (J0 Γ M : ℝ) ^ 2 + μ / 2 / Γ.d * Γ.W M := by
      intro M _
      have hW := W_nonneg Γ M
      set J := (J0 Γ M : ℝ)
      set m := min 1 (Γ.W M / Γ.d) with hm
      have hm0 : 0 ≤ m := le_min zero_le_one (div_nonneg hW hd0.le)
      have hm1 : m ≤ 1 := min_le_left _ _
      have hmW : m ≤ Γ.W M / Γ.d := min_le_right _ _
      have hmm : m ^ 2 ≤ Γ.W M / Γ.d := by nlinarith
      have hkey : J * m ≤ 1 / (2 * μ) * J ^ 2 + μ / 2 * m ^ 2 := by
        have h0 : 0 ≤ (J - μ * m) ^ 2 := sq_nonneg _
        have : 1 / (2 * μ) * J ^ 2 + μ / 2 * m ^ 2 - J * m = (J - μ * m) ^ 2 / (2 * μ) := by
          field_simp
          ring
        have h1 : 0 ≤ (J - μ * m) ^ 2 / (2 * μ) := by positivity
        linarith
      calc J * m ≤ 1 / (2 * μ) * J ^ 2 + μ / 2 * m ^ 2 := hkey
        _ ≤ 1 / (2 * μ) * J ^ 2 + μ / 2 * (Γ.W M / Γ.d) := by
            have := mul_le_mul_of_nonneg_left hmm (by positivity : (0 : ℝ) ≤ μ / 2)
            linarith
        _ = 1 / (2 * μ) * J ^ 2 + μ / 2 / Γ.d * Γ.W M := by ring
    have hE := expect_mono Γ hy.le hpt
    rw [expect_add, expect_const_mul, expect_const_mul, ← hS, ← hX, hEWeq] at hE
    have : 1 / (2 * μ) * S + μ / 2 / Γ.d * (ε * Γ.d) = S / (2 * μ) + μ * ε / 2 := by
      field_simp
    linarith
  -- (iii) S ≤ 2 P β (1 + β)
  have h_iii : S ≤ 2 * P * β * (1 + β) := by
    have h := second_moment h46
    rw [← hS, hNeq] at h
    have : 2 * (β * Γ.d) * (P / Γ.d) + (β * Γ.d) ^ 2 * (P / (Γ.d : ℝ) ^ 2)
        = 2 * P * β + P * β ^ 2 := by
      field_simp
    rw [this] at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ P) hβ0]
  -- conclusion
  set μ := 2 * K * P * (1 + β) with hμ
  have hμpos : 0 < μ := by positivity
  have h1 := h_ii μ hμpos
  have h2 : K * (S / (2 * μ)) ≤ β / 2 := by
    have : K * (2 * P * β * (1 + β) / (2 * μ)) = β / 2 := by
      rw [hμ]
      field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h_iii (by positivity)) hKpos.le
  have h3 : K * X ≤ K * (S / (2 * μ)) + K * (μ * ε / 2) := by
    have := mul_le_mul_of_nonneg_left h1 hKpos.le
    linarith
  have h4 : K * (μ * ε / 2) = K ^ 2 * P * (1 + β) * ε := by rw [hμ]; ring
  have h5 : β ≤ β / 2 + K ^ 2 * P * (1 + β) * ε := by linarith
  linarith

end UpperMatching.BadEdges
