import UpperMatching.Interior.Defs

/-!
# Rounding the good edges: completing paired classes to a labelled benchmark

`proof.md`, line 471 ("Complete these pairs to obtain a labeled `H`").  Given a colouring
`c : V → Q` of the vertices with all colour classes of size `d`, and a fixed-point-free involution
`σ` of the colours, there is a labelled copy of `blockGraph d r` on `V` in which `u` and `v` are
adjacent whenever `σ (c u) = c v`.
-/

open Finset

open scoped Classical

namespace UpperMatching.Round

/-- From a partition of the vertices into classes of size `d` paired by a fixed-point-free
involution, a labelled copy of the benchmark `r · K_{d,d}` containing all pairs between paired
classes. -/
theorem exists_block_iso {V Q : Type} [Fintype V] [Fintype Q] (d r : ℕ) (hd : 0 < d)
    (hV : Fintype.card V = 2 * d * r) (c : V → Q) (σ : Q → Q) (hσ : ∀ q, σ (σ q) = q)
    (hfix : ∀ q, σ q ≠ q) (hcard : ∀ q, (univ.filter fun v => c v = q).card = d) :
    ∃ H' : SimpleGraph V, Nonempty (H' ≃g blockGraph d r) ∧
      ∀ u v, σ (c u) = c v → H'.Adj u v := by
  -- the number of classes
  have hQ : Fintype.card Q = 2 * r := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
      (fun v _ => mem_univ _)
    simp only [hcard, sum_const, card_univ, smul_eq_mul] at h
    rw [hV] at h
    have h' : d * (2 * r) = d * Fintype.card Q := by linarith
    exact (Nat.eq_of_mul_eq_mul_left hd h').symm
  -- one class of each pair
  let t : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let S : Finset Q := univ.filter fun q => t q < t (σ q)
  have hS : ∀ q, q ∈ S ↔ σ q ∉ S := by
    intro q
    simp only [S, mem_filter, mem_univ, true_and, hσ, not_lt]
    have hne : t q ≠ t (σ q) := fun h => hfix q (t.injective h).symm
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hne⟩
  have hrep : ∀ q, q ∉ S → σ q ∈ S := fun q hq => by rw [hS, hσ]; exact hq
  have hScard : S.card = r := by
    have h1 : S.card = Sᶜ.card := by
      apply Finset.card_bij' (fun q _ => σ q) (fun q _ => σ q)
      · intro q hq; rw [mem_compl]; exact (hS q).mp hq
      · intro q hq; rw [mem_compl] at hq; exact hrep q hq
      · intro q hq; exact hσ q
      · intro q hq; exact hσ q
    have h2 := Finset.card_add_card_compl S
    rw [← h1, hQ] at h2
    omega
  let eS : {q // q ∈ S} ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
  let rep : Q → {q // q ∈ S} := fun q => if h : q ∈ S then ⟨q, h⟩ else ⟨σ q, hrep q h⟩
  -- an index inside each class
  have hcard' : ∀ q, Fintype.card {v // c v = q} = d := by
    intro q
    rw [Fintype.card_subtype]
    convert hcard q
  let eq : ∀ q, {v // c v = q} ≃ Fin d := fun q => Fintype.equivFinOfCardEq (hcard' q)
  let idx : V → Fin d := fun v => eq (c v) ⟨v, rfl⟩
  have hidx : ∀ u v, c u = c v → idx u = idx v → u = v := by
    intro u v h hi
    have key : ∀ q (hq : c v = q), idx v = eq q ⟨v, hq⟩ := by
      intro q hq; subst hq; rfl
    rw [key (c u) h.symm] at hi
    exact congrArg Subtype.val ((eq (c u)).injective hi)
  -- the labelling
  let φ : V → Fin r × (Fin d ⊕ Fin d) := fun v =>
    (eS (rep (c v)), if c v ∈ S then Sum.inl (idx v) else Sum.inr (idx v))
  have hφinj : Function.Injective φ := by
    intro u v h
    have h1 : rep (c u) = rep (c v) := eS.injective (congrArg Prod.fst h)
    have h2 : (if c u ∈ S then (Sum.inl (idx u) : Fin d ⊕ Fin d) else Sum.inr (idx u))
        = if c v ∈ S then Sum.inl (idx v) else Sum.inr (idx v) := congrArg Prod.snd h
    by_cases hu : c u ∈ S <;> by_cases hv : c v ∈ S
    · rw [ite_eq_left hu, ite_eq_left hv] at h2
      simp only [rep, dite_eq_left hu, dite_eq_left hv, Subtype.mk.injEq] at h1
      exact hidx u v h1 (Sum.inl.inj h2)
    · rw [ite_eq_left hu, ite_eq_right hv] at h2
      exact absurd h2 (by simp)
    · rw [ite_eq_right hu, ite_eq_left hv] at h2
      exact absurd h2 (by simp)
    · rw [ite_eq_right hu, ite_eq_right hv] at h2
      simp only [rep, dite_eq_right hu, dite_eq_right hv, Subtype.mk.injEq] at h1
      have h3 : c u = c v := by rw [← hσ (c u), h1, hσ]
      exact hidx u v h3 (Sum.inr.inj h2)
  have hφbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hφinj, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hV]
    ring
  let e : V ≃ Fin r × (Fin d ⊕ Fin d) := Equiv.ofBijective φ hφbij
  refine ⟨(blockGraph d r).comap e, ⟨SimpleGraph.Iso.comap e _⟩, ?_⟩
  intro u v huv
  show (blockGraph d r).Adj (φ u) (φ v)
  by_cases hu : c u ∈ S
  · have hv : c v ∉ S := by rw [← huv]; exact (hS _).mp hu
    refine ⟨?_, ?_⟩
    · show eS (rep (c u)) = eS (rep (c v))
      congr 1
      simp only [rep, dite_eq_left hu, dite_eq_right hv, Subtype.mk.injEq]
      rw [← huv, hσ]
    · show (completeBipartiteGraph (Fin d) (Fin d)).Adj
        (if c u ∈ S then Sum.inl (idx u) else Sum.inr (idx u))
        (if c v ∈ S then Sum.inl (idx v) else Sum.inr (idx v))
      rw [ite_eq_left hu, ite_eq_right hv]
      simp
  · have hv : c v ∈ S := by rw [← huv]; exact hrep _ hu
    refine ⟨?_, ?_⟩
    · show eS (rep (c u)) = eS (rep (c v))
      congr 1
      simp only [rep, dite_eq_right hu, dite_eq_left hv, Subtype.mk.injEq]
      exact huv
    · show (completeBipartiteGraph (Fin d) (Fin d)).Adj
        (if c u ∈ S then Sum.inl (idx u) else Sum.inr (idx u))
        (if c v ∈ S then Sum.inl (idx v) else Sum.inr (idx v))
      rw [ite_eq_right hu, ite_eq_left hv]
      simp

end UpperMatching.Round
