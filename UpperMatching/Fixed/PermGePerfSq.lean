import UpperMatching.Fixed.Statements

/-!
# Proposition 2.2, first inequality of (2.1): supported permutations versus pairs of perfect matchings

`permGePerfSq : PermGePerfSq`: for a finite graph `H`, the square of the number of perfect
matchings is at most the number of permutations `σ` of the vertex set with `v ∼ σ v` for all `v`
(the first inequality of (2.1)).

Route.  A perfect matching `M` is recorded by the fixed-point-free involution `mate M`
("partner in `M`").  Given two such involutions `μ₁`, `μ₂` put `τ = μ₂ μ₁` and, for a linear order
on the vertices, let `g v` be the least vertex of the `τ`-orbit of `v` (`orbMin`).  The orbits of
`v` and of `μ₁ v` are different, so `side v : g v < g (μ₁ v)` selects exactly one of the two
`τ`-orbits of every component of `M₁ ∪ M₂`, and

`σ v = μ₁ v` if `side v`, `σ v = μ₂ v` otherwise

is a permutation (`enc`) that moves every vertex along an edge of `M₁` or `M₂`.  The pair
`(μ₁, μ₂)` is recovered from `σ`: the orbits of `σ²` are those of `τ`, so `side` is determined by
`σ`, and `μ₁ v`, `μ₂ v` are `σ v`, `σ⁻¹ v` in the order given by `side v`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace PermSq

open Equiv

/-! ### The least element of an orbit -/

section Orbit

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- The least element of the orbit of `v` under the permutation `f`. -/
noncomputable def orbMin (f : Perm W) (v : W) : W :=
  (Finset.univ.filter fun w => f.SameCycle v w).min'
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Perm.SameCycle.refl f v⟩⟩

lemma sameCycle_orbMin (f : Perm W) (v : W) : f.SameCycle v (orbMin f v) := by
  have h := Finset.min'_mem (Finset.univ.filter fun w => f.SameCycle v w)
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Perm.SameCycle.refl f v⟩⟩
  exact (Finset.mem_filter.mp h).2

lemma orbMin_congr {f h : Perm W} {v v' : W}
    (H : ∀ w, f.SameCycle v w ↔ h.SameCycle v' w) : orbMin f v = orbMin h v' := by
  apply le_antisymm
  · exact Finset.min'_le _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H _).mpr (sameCycle_orbMin h v')⟩)
  · exact Finset.min'_le _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H _).mp (sameCycle_orbMin f v)⟩)

lemma orbMin_eq_of_sameCycle {f : Perm W} {v w : W} (h : f.SameCycle v w) :
    orbMin f v = orbMin f w :=
  orbMin_congr fun _ => ⟨fun hu => h.symm.trans hu, fun hu => h.trans hu⟩

lemma sameCycle_of_orbMin_eq {f : Perm W} {v w : W} (h : orbMin f v = orbMin f w) :
    f.SameCycle v w := by
  have h1 := sameCycle_orbMin f v
  rw [h] at h1
  exact h1.trans (sameCycle_orbMin f w).symm

/-- If `h` moves every point inside its `f`-orbit, the `h`-orbits lie inside `f`-orbits. -/
lemma sameCycle_of_step {f h : Perm W} (H : ∀ v, f.SameCycle v (h v)) {v w : W}
    (hvw : h.SameCycle v w) : f.SameCycle v w := by
  have key : ∀ n : ℕ, f.SameCycle v ((h ^ n) v) := by
    intro n
    induction n with
    | zero => exact Perm.SameCycle.refl f v
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (H _)
  obtain ⟨n, rfl⟩ := hvw.exists_nat_pow_eq
  exact key n

end Orbit

/-! ### The encoding of a pair of fixed-point-free involutions -/

section Core

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- A fixed-point-free involution. -/
def IsFPFInv (μ : Perm W) : Prop := (∀ v, μ (μ v) = v) ∧ ∀ v, μ v ≠ v

/-- The chosen half of the vertices: the `μ₂ μ₁`-orbit of `v` has a smaller least element than
the orbit of `μ₁ v`. -/
def side (μ₁ μ₂ : Perm W) (v : W) : Prop :=
  orbMin (μ₂ * μ₁) v < orbMin (μ₂ * μ₁) (μ₁ v)

/-- The encoding, as a function. -/
noncomputable def encFun (μ₁ μ₂ : Perm W) (v : W) : W :=
  if side μ₁ μ₂ v then μ₁ v else μ₂ v

/-- The inverse of the encoding, as a function. -/
noncomputable def encInv (μ₁ μ₂ : Perm W) (v : W) : W :=
  if side μ₁ μ₂ v then μ₂ v else μ₁ v

variable {μ₁ μ₂ : Perm W}

/-- No power of `μ₂ μ₁` agrees with `μ₁` at a point (parity of the alternating cycle). -/
lemma pow_apply_ne (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) :
    ∀ (n : ℕ) (v : W), ((μ₂ * μ₁) ^ n) v ≠ μ₁ v := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro v h
    exact h₁.2 v (by simpa using h.symm)
  | one =>
    intro v h
    rw [pow_one, Perm.mul_apply] at h
    exact h₂.2 _ h
  | more n ih _ =>
    intro v h
    apply ih ((μ₂ * μ₁) v)
    have e1 : ((μ₂ * μ₁) ^ (n + 2)) v = (μ₂ * μ₁) (((μ₂ * μ₁) ^ n) ((μ₂ * μ₁) v)) := by
      rw [pow_succ', pow_succ]
      rfl
    have e2 : μ₁ v = (μ₂ * μ₁) (μ₁ ((μ₂ * μ₁) v)) := by
      simp only [Perm.mul_apply, h₁.1, h₂.1]
    rw [e1, e2] at h
    exact (μ₂ * μ₁).injective h

lemma sameCycle_mate₁_mate₂ (h₁ : IsFPFInv μ₁) (v : W) :
    (μ₂ * μ₁).SameCycle (μ₁ v) (μ₂ v) := by
  have e : (μ₂ * μ₁) (μ₁ v) = μ₂ v := by simp only [Perm.mul_apply, h₁.1]
  rw [← e]
  exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)

lemma sameCycle_mate₁₂ (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    (μ₂ * μ₁).SameCycle (μ₁ (μ₂ v)) v := by
  have e : (μ₂ * μ₁) (μ₁ (μ₂ v)) = v := by simp only [Perm.mul_apply, h₁.1, h₂.1]
  have h := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl (μ₂ * μ₁) (μ₁ (μ₂ v)))
  rwa [e] at h

lemma orbMin_ne (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    orbMin (μ₂ * μ₁) v ≠ orbMin (μ₂ * μ₁) (μ₁ v) := by
  intro h
  obtain ⟨n, hn⟩ := (sameCycle_of_orbMin_eq h).exists_nat_pow_eq
  exact pow_apply_ne h₁ h₂ n v hn

lemma side_mate₁ (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    side μ₁ μ₂ (μ₁ v) ↔ ¬ side μ₁ μ₂ v := by
  unfold side
  rw [h₁.1, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (orbMin_ne h₁ h₂ v).symm⟩

lemma side_mate₂ (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    side μ₁ μ₂ (μ₂ v) ↔ ¬ side μ₁ μ₂ v := by
  unfold side
  rw [orbMin_eq_of_sameCycle (sameCycle_mate₁₂ h₁ h₂ v),
    ← orbMin_eq_of_sameCycle (sameCycle_mate₁_mate₂ (μ₂ := μ₂) h₁ v), not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (orbMin_ne h₁ h₂ v).symm⟩

lemma encInv_encFun (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    encInv μ₁ μ₂ (encFun μ₁ μ₂ v) = v := by
  by_cases hs : side μ₁ μ₂ v
  · have hs' : ¬ side μ₁ μ₂ (μ₁ v) := fun h => (side_mate₁ h₁ h₂ v).mp h hs
    rw [encFun, ite_eq_left hs, encInv, ite_eq_right hs', h₁.1]
  · have hs' : side μ₁ μ₂ (μ₂ v) := (side_mate₂ h₁ h₂ v).mpr hs
    rw [encFun, ite_eq_right hs, encInv, ite_eq_left hs', h₂.1]

lemma encFun_encInv (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    encFun μ₁ μ₂ (encInv μ₁ μ₂ v) = v := by
  by_cases hs : side μ₁ μ₂ v
  · have hs' : ¬ side μ₁ μ₂ (μ₂ v) := fun h => (side_mate₂ h₁ h₂ v).mp h hs
    rw [encInv, ite_eq_left hs, encFun, ite_eq_right hs', h₂.1]
  · have hs' : side μ₁ μ₂ (μ₁ v) := (side_mate₁ h₁ h₂ v).mpr hs
    rw [encInv, ite_eq_right hs, encFun, ite_eq_left hs', h₁.1]

/-- The encoding of a pair of fixed-point-free involutions as a permutation
(the identity on other pairs). -/
noncomputable def enc (μ₁ μ₂ : Perm W) : Perm W :=
  if h : IsFPFInv μ₁ ∧ IsFPFInv μ₂ then
    ⟨encFun μ₁ μ₂, encInv μ₁ μ₂, encInv_encFun h.1 h.2, encFun_encInv h.1 h.2⟩
  else 1

lemma enc_apply (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    enc μ₁ μ₂ v = encFun μ₁ μ₂ v := by
  rw [enc, dite_eq_left ⟨h₁, h₂⟩]
  rfl

lemma enc_of_side (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) {v : W} (hs : side μ₁ μ₂ v) :
    enc μ₁ μ₂ v = μ₁ v := by
  rw [enc_apply h₁ h₂, encFun, ite_eq_left hs]

lemma enc_of_not_side (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) {v : W} (hs : ¬ side μ₁ μ₂ v) :
    enc μ₁ μ₂ v = μ₂ v := by
  rw [enc_apply h₁ h₂, encFun, ite_eq_right hs]

/-- The encoding moves every point as `μ₁` or as `μ₂`. -/
lemma enc_apply_or (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    enc μ₁ μ₂ v = μ₁ v ∨ enc μ₁ μ₂ v = μ₂ v := by
  by_cases hs : side μ₁ μ₂ v
  · exact Or.inl (enc_of_side h₁ h₂ hs)
  · exact Or.inr (enc_of_not_side h₁ h₂ hs)

lemma enc_sq_of_side (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) {v : W} (hs : side μ₁ μ₂ v) :
    (enc μ₁ μ₂ * enc μ₁ μ₂) v = (μ₂ * μ₁) v := by
  have hs' : ¬ side μ₁ μ₂ (μ₁ v) := fun h => (side_mate₁ h₁ h₂ v).mp h hs
  rw [Perm.mul_apply, enc_of_side h₁ h₂ hs, enc_of_not_side h₁ h₂ hs', Perm.mul_apply]

lemma enc_sq_of_not_side (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) {v : W}
    (hs : ¬ side μ₁ μ₂ v) : (enc μ₁ μ₂ * enc μ₁ μ₂) v = μ₁ (μ₂ v) := by
  have hs' : side μ₁ μ₂ (μ₂ v) := (side_mate₂ h₁ h₂ v).mpr hs
  rw [Perm.mul_apply, enc_of_not_side h₁ h₂ hs, enc_of_side h₁ h₂ hs']

/-- The orbits of the square of the encoding are the orbits of `μ₂ μ₁`. -/
lemma sameCycle_enc_sq_iff (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v w : W) :
    (μ₂ * μ₁).SameCycle v w ↔ (enc μ₁ μ₂ * enc μ₁ μ₂).SameCycle v w := by
  constructor
  · refine sameCycle_of_step fun u => ?_
    by_cases hs : side μ₁ μ₂ u
    · rw [← enc_sq_of_side h₁ h₂ hs]
      exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    · -- `μ₂ μ₁ u` is not on the chosen side, and the square brings it back to `u`
      have hs1 : side μ₁ μ₂ (μ₁ u) := (side_mate₁ h₁ h₂ u).mpr hs
      have hs2 : ¬ side μ₁ μ₂ (μ₂ (μ₁ u)) := fun h => (side_mate₂ h₁ h₂ (μ₁ u)).mp h hs1
      have e : (enc μ₁ μ₂ * enc μ₁ μ₂) ((μ₂ * μ₁) u) = u := by
        rw [Perm.mul_apply μ₂ μ₁, enc_sq_of_not_side h₁ h₂ hs2, h₂.1, h₁.1]
      have h := Perm.sameCycle_apply_right.mpr
        (Perm.SameCycle.refl (enc μ₁ μ₂ * enc μ₁ μ₂) ((μ₂ * μ₁) u))
      rw [e] at h
      exact h.symm
  · refine sameCycle_of_step fun u => ?_
    by_cases hs : side μ₁ μ₂ u
    · rw [enc_sq_of_side h₁ h₂ hs]
      exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    · rw [enc_sq_of_not_side h₁ h₂ hs]
      exact (sameCycle_mate₁₂ h₁ h₂ u).symm

lemma orbMin_enc_sq (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    orbMin (μ₂ * μ₁) v = orbMin (enc μ₁ μ₂ * enc μ₁ μ₂) v :=
  orbMin_congr fun w => sameCycle_enc_sq_iff h₁ h₂ v w

/-- The chosen side is determined by the encoding. -/
lemma side_iff_enc (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    side μ₁ μ₂ v ↔
      orbMin (enc μ₁ μ₂ * enc μ₁ μ₂) v < orbMin (enc μ₁ μ₂ * enc μ₁ μ₂) (enc μ₁ μ₂ v) := by
  rw [← orbMin_enc_sq h₁ h₂, ← orbMin_enc_sq h₁ h₂]
  by_cases hs : side μ₁ μ₂ v
  · rw [enc_of_side h₁ h₂ hs]
    rfl
  · rw [enc_of_not_side h₁ h₂ hs,
      ← orbMin_eq_of_sameCycle (sameCycle_mate₁_mate₂ (μ₂ := μ₂) h₁ v)]
    rfl

/-- The inverse of the encoding. -/
lemma enc_symm_apply (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    (enc μ₁ μ₂)⁻¹ v = if side μ₁ μ₂ v then μ₂ v else μ₁ v := by
  rw [Perm.inv_eq_iff_eq, enc_apply h₁ h₂]
  exact (encFun_encInv h₁ h₂ v).symm

lemma mate₁_eq (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    μ₁ v = if side μ₁ μ₂ v then enc μ₁ μ₂ v else (enc μ₁ μ₂)⁻¹ v := by
  by_cases hs : side μ₁ μ₂ v
  · rw [ite_eq_left hs, enc_of_side h₁ h₂ hs]
  · rw [ite_eq_right hs, enc_symm_apply h₁ h₂, ite_eq_right hs]

lemma mate₂_eq (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂) (v : W) :
    μ₂ v = if side μ₁ μ₂ v then (enc μ₁ μ₂)⁻¹ v else enc μ₁ μ₂ v := by
  by_cases hs : side μ₁ μ₂ v
  · rw [ite_eq_left hs, enc_symm_apply h₁ h₂, ite_eq_left hs]
  · rw [ite_eq_right hs, enc_of_not_side h₁ h₂ hs]

/-- The encoding is injective on pairs of fixed-point-free involutions. -/
lemma enc_injective {μ₁ μ₂ ν₁ ν₂ : Perm W} (h₁ : IsFPFInv μ₁) (h₂ : IsFPFInv μ₂)
    (k₁ : IsFPFInv ν₁) (k₂ : IsFPFInv ν₂) (h : enc μ₁ μ₂ = enc ν₁ ν₂) :
    μ₁ = ν₁ ∧ μ₂ = ν₂ := by
  have hside : ∀ v, side μ₁ μ₂ v ↔ side ν₁ ν₂ v := by
    intro v
    rw [side_iff_enc h₁ h₂, side_iff_enc k₁ k₂, h]
  constructor
  · ext v
    rw [mate₁_eq h₁ h₂, mate₁_eq k₁ k₂, h]
    simp only [hside]
  · ext v
    rw [mate₂_eq h₁ h₂, mate₂_eq k₁ k₂, h]
    simp only [hside]

end Core

/-- On a finite type there is an injective encoding of pairs of fixed-point-free involutions by
permutations moving every point as one of the two involutions.  (No order is mentioned: a linear
order on the type is chosen inside the proof.) -/
theorem exists_encoding (W : Type*) [Fintype W] :
    ∃ e : Perm W → Perm W → Perm W,
      (∀ μ₁ μ₂ : Perm W, (∀ v, μ₁ (μ₁ v) = v) → (∀ v, μ₁ v ≠ v) → (∀ v, μ₂ (μ₂ v) = v) →
        (∀ v, μ₂ v ≠ v) → ∀ v, e μ₁ μ₂ v = μ₁ v ∨ e μ₁ μ₂ v = μ₂ v) ∧
      (∀ μ₁ μ₂ ν₁ ν₂ : Perm W, (∀ v, μ₁ (μ₁ v) = v) → (∀ v, μ₁ v ≠ v) → (∀ v, μ₂ (μ₂ v) = v) →
        (∀ v, μ₂ v ≠ v) → (∀ v, ν₁ (ν₁ v) = v) → (∀ v, ν₁ v ≠ v) → (∀ v, ν₂ (ν₂ v) = v) →
        (∀ v, ν₂ v ≠ v) → e μ₁ μ₂ = e ν₁ ν₂ → μ₁ = ν₁ ∧ μ₂ = ν₂) := by
  let _ : LinearOrder W :=
    LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  refine ⟨enc, ?_, ?_⟩
  · intro μ₁ μ₂ a1 a2 b1 b2 v
    exact enc_apply_or ⟨a1, a2⟩ ⟨b1, b2⟩ v
  · intro μ₁ μ₂ ν₁ ν₂ a1 a2 b1 b2 c1 c2 d1 d2 h
    exact enc_injective ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ h

/-! ### The involution of a perfect matching -/

section Mate

variable {W : Type*} [Fintype W] {H : SimpleGraph W}

/-- The partner of `v` in the edge set `M` (`v` itself if no edge of `M` contains `v`). -/
noncomputable def mate (M : Finset (Sym2 W)) (v : W) : W :=
  if h : ∃ w, s(v, w) ∈ M then h.choose else v

variable {M : Finset (Sym2 W)}

lemma exists_mate (hM : M ∈ perfFam H Finset.univ) (v : W) : ∃ w, s(v, w) ∈ M := by
  have hv : v ∈ cover M := by
    rw [(mem_perfFam.mp hM).2]
    exact Finset.mem_univ v
  obtain ⟨e, he, hve⟩ := mem_cover.mp hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact ⟨w, he⟩

lemma mate_mem (hM : M ∈ perfFam H Finset.univ) (v : W) : s(v, mate M v) ∈ M := by
  have h := exists_mate hM v
  rw [mate, dite_eq_left h]
  exact h.choose_spec

lemma eq_mate (hM : M ∈ perfFam H Finset.univ) {v w : W} (h : s(v, w) ∈ M) :
    w = mate M v := by
  have hd := (mem_matchFam.mp (mem_perfFam.mp hM).1).2
  by_contra hne
  have hne' : s(v, w) ≠ s(v, mate M v) := fun h' => hne (Sym2.congr_right.mp h')
  exact hd _ h _ (mate_mem hM v) hne' v (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v _)

lemma mate_mate (hM : M ∈ perfFam H Finset.univ) (v : W) : mate M (mate M v) = v := by
  have h : s(mate M v, v) ∈ M := by
    rw [Sym2.eq_swap]
    exact mate_mem hM v
  exact (eq_mate hM h).symm

lemma adj_mate (hM : M ∈ perfFam H Finset.univ) (v : W) : H.Adj v (mate M v) := by
  have h := ((mem_matchFam.mp (mem_perfFam.mp hM).1).1 _ (mate_mem hM v)).1
  exact (SimpleGraph.mem_edgeSet H).mp h

lemma mate_ne (hM : M ∈ perfFam H Finset.univ) (v : W) : mate M v ≠ v :=
  (adj_mate hM v).ne'

/-- A perfect matching is determined by its partner map. -/
lemma eq_of_mate_eq {M' : Finset (Sym2 W)} (hM : M ∈ perfFam H Finset.univ)
    (hM' : M' ∈ perfFam H Finset.univ) (h : mate M = mate M') : M = M' := by
  have key : ∀ {N N' : Finset (Sym2 W)}, N ∈ perfFam H Finset.univ →
      N' ∈ perfFam H Finset.univ → mate N = mate N' → N ⊆ N' := by
    intro N N' hN hN' hNN' e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [eq_mate hN he, hNN']
      exact mate_mem hN' a
  exact Finset.Subset.antisymm (key hM hM' h) (key hM' hM h.symm)

/-- The partner map of a perfect matching as a permutation (the identity for other edge sets). -/
noncomputable def matePerm (M : Finset (Sym2 W)) : Perm W :=
  if h : Function.Involutive (mate M) then h.toPerm (mate M) else 1

lemma matePerm_apply (hM : M ∈ perfFam H Finset.univ) (v : W) : matePerm M v = mate M v := by
  have h : Function.Involutive (mate M) := mate_mate hM
  rw [matePerm, dite_eq_left h]
  rfl

end Mate

end PermSq

open PermSq in
/-- **Proposition 2.2, first inequality of (2.1)**: the supported permutations are at least as
many as the ordered pairs of perfect matchings. -/
theorem permGePerfSq : PermGePerfSq := by
  intro W _ _ H _
  obtain ⟨e, he1, he2⟩ := exists_encoding W
  have inv : ∀ M ∈ perfFam H Finset.univ, ∀ v, matePerm M (matePerm M v) = v := by
    intro M hM v
    rw [matePerm_apply hM, matePerm_apply hM, mate_mate hM]
  have fpf : ∀ M ∈ perfFam H Finset.univ, ∀ v, matePerm M v ≠ v := by
    intro M hM v
    rw [matePerm_apply hM]
    exact mate_ne hM v
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => e (matePerm p.1) (matePerm p.2)) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_coe, mem_suppPerms]
    intro v
    rcases he1 _ _ (inv _ hp'.1) (fpf _ hp'.1) (inv _ hp'.2) (fpf _ hp'.2) v with h | h
    · rw [h, matePerm_apply hp'.1]
      exact adj_mate hp'.1 v
    · rw [h, matePerm_apply hp'.2]
      exact adj_mate hp'.2 v
  · intro p hp q hq hpq
    have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have hq' := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    obtain ⟨h1, h2⟩ := he2 _ _ _ _ (inv _ hp'.1) (fpf _ hp'.1) (inv _ hp'.2) (fpf _ hp'.2)
      (inv _ hq'.1) (fpf _ hq'.1) (inv _ hq'.2) (fpf _ hq'.2) hpq
    have m1 : mate p.1 = mate q.1 := by
      funext v
      rw [← matePerm_apply hp'.1, ← matePerm_apply hq'.1, h1]
    have m2 : mate p.2 = mate q.2 := by
      funext v
      rw [← matePerm_apply hp'.2, ← matePerm_apply hq'.2, h2]
    exact Prod.ext (eq_of_mate_eq hp'.1 hq'.1 m1) (eq_of_mate_eq hp'.2 hq'.2 m2)

end Fixed

end UpperMatching
