import Mathlib

/-!
# The upper matching conjecture for all but finitely many regular graphs: statements

The definitions used in the main theorem and the statements of the four named results, as
propositions.  The proofs are in the other files of the development.
-/

namespace UpperMatching

variable {V : Type*}

/-- `M` is a set of `k` edges of `G`, no two of which share a vertex. -/
def IsMatchingOfSize (G : SimpleGraph V) (k : ℕ) (M : Finset (Sym2 V)) : Prop :=
  M.card = k ∧ (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f

/-- `m_k(G)`: the number of matchings of `G` with exactly `k` edges. -/
noncomputable def matchCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Set.ncard {M : Finset (Sym2 V) | IsMatchingOfSize G k M}

/-- The disjoint union of `r` copies of the complete bipartite graph `K_{d,d}`.  This is the
definition `Kahn.blockGraph` of the repository `cosecantai/kahns-conjecture`
(`Kahn/Block.lean`). -/
def blockGraph (d r : ℕ) : SimpleGraph (Fin r × (Fin d ⊕ Fin d)) where
  Adj p q := p.1 = q.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- **Theorem 1.1.**  One threshold for all degrees and all matching sizes. -/
def UpperMatchingOfLargeOrder : Prop :=
  ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
    G.IsRegularOfDegree d → Fintype.card V = 2 * d * r → n₀ ≤ Fintype.card V →
      matchCount G k ≤ matchCount (blockGraph d r) k

/-- Proposition 2.2: perfect matchings. -/
def MatchCountPerfectLe : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r : ℕ),
    G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
      matchCount G (d * r) ≤ d.factorial ^ r

/-- Corollary 4.4: a violation has boundedly many blocks and boundedly many vacancies. -/
def Localization : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d r k : ℕ),
    G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
    matchCount (blockGraph d r) k < matchCount G k →
      1 ≤ r ∧ r ≤ C ∧ k < d * r ∧ d * r - k ≤ C

/-- Theorem 5.1: fixed block count and vacancy count, large degree. -/
def FixedParameters : Prop :=
  ∀ r L : ℕ, 0 < r → 0 < L →
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → G.IsRegularOfDegree d → Fintype.card V = 2 * d * r →
        matchCount G (d * r - L) ≤ matchCount (blockGraph d r) (d * r - L)

/-- Section 6: Theorem 1.1 is the combination of Corollary 4.4 and Theorem 5.1. -/
theorem upperMatchingOfLargeOrder_of (hloc : Localization) (hfix : FixedParameters) :
    UpperMatchingOfLargeOrder := by
  obtain ⟨C, hC⟩ := hloc
  -- for each pair `(r, L)` with `1 ≤ r, L ≤ C` a degree threshold
  choose d₀ hd₀ using fun r L : ℕ => fun (h : 0 < r ∧ 0 < L) => hfix r L h.1 h.2
  classical
  let D : ℕ := ∑ r ∈ Finset.range (C + 1), ∑ L ∈ Finset.range (C + 1),
    if h : 0 < r ∧ 0 < L then d₀ r L h else 0
  refine ⟨2 * D * C + 1, ?_⟩
  intro V _ G _ d r k hreg hV hn
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hr1, hrC, hk, hLC⟩ := hC V G d r k hreg hV hlt
  have hL : 0 < d * r - k := Nat.sub_pos_of_lt hk
  have hrL : 0 < r ∧ 0 < d * r - k := ⟨hr1, hL⟩
  have hle : d₀ r (d * r - k) hrL ≤ D := by
    have h1 : (if h : 0 < r ∧ 0 < d * r - k then d₀ r (d * r - k) h else 0)
        ≤ ∑ L ∈ Finset.range (C + 1), if h : 0 < r ∧ 0 < L then d₀ r L h else 0 :=
      Finset.single_le_sum (f := fun L => if h : 0 < r ∧ 0 < L then d₀ r L h else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have h2 : (∑ L ∈ Finset.range (C + 1), if h : 0 < r ∧ 0 < L then d₀ r L h else 0) ≤ D :=
      Finset.single_le_sum
        (f := fun r => ∑ L ∈ Finset.range (C + 1), if h : 0 < r ∧ 0 < L then d₀ r L h else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [dite_eq_left_of_eq_true (eq_true hrL)] at h1
    exact h1.trans h2
  -- the degree is above the threshold
  have hd : D < d := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 2 * d * r ≤ 2 * D * C := by
      calc 2 * d * r ≤ 2 * D * r := by gcongr
        _ ≤ 2 * D * C := by gcongr
    omega
  have hfin := hd₀ r (d * r - k) hrL V G d (hle.trans hd.le) hreg hV
  have hkk : d * r - (d * r - k) = k := by omega
  rw [hkk] at hfin
  exact absurd hfin (not_le.mpr hlt)

end UpperMatching
