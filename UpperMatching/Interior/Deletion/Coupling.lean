import UpperMatching.Interior.Deletion.Basic

/-!
# Lemma 4.6: deleting a vertex changes an expected free count by at most one

The coupling step of `proof.md`, C.5 (line 417), in a form that needs no explicit coupling: for
a vertex `v ∉ S` and a set `X` of vertices other than `v`,

`|∑_{x ∈ X} p_S(x) - ∑_{x ∈ X} p_{S+v}(x)| ≤ 1 - p_S(v)`

(`sum_freeProb_insert`).  The bound `1 - p_S(v)` instead of `1` is what makes the induction on
the number of vertices close: it records that the coupling of the source is the identity when
`v` is free.  Consequently after deleting a set `A` the expected number of free vertices in any
set disjoint from `A` changes by at most `|A|` (`sum_freeProb_deleted`).
-/

set_option linter.unusedSectionVars false

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching.Deletion

variable {Γ : Inst} (y : ℝ)

/-- The law on `G - S` as a mixture: `v` is free, or matched to a neighbour `w`.  For `x ≠ v`,
`p_S(x) = p_S(v) p_{S+v}(x) + ∑_{w ∼ v} q_w [w ≠ x] p_{S+v+w}(x)` with
`q_w = y Z(S+v+w) / Z(S)`. -/
lemma freeProb_mix (hy : 0 ≤ y) {S : Finset Γ.V} {v x : Γ.V} (hv : v ∉ S) (hx : x ≠ v) :
    Γ.freeProb y S x = Γ.freeProb y S v * Γ.freeProb y (insert v S) x
      + ∑ w ∈ nbr Γ S v, (y * Γ.Z y (insert w (insert v S)) / Γ.Z y S) *
          (if w = x then 0 else Γ.freeProb y (insert w (insert v S)) x) := by
  have hvx : v ∉ insert x S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hx, hv⟩
  have h := Z_rec y hvx
  have hn : nbr Γ (insert x S) v = (nbr Γ S v).filter (fun w => ¬ w = x) := by
    ext w
    simp only [mem_nbr, Finset.mem_insert, Finset.mem_filter, not_or]
    tauto
  rw [hn, Finset.sum_filter] at h
  have hZS := Γ.Z_pos hy S
  have hZv := Γ.Z_pos hy (insert v S)
  have key : ∀ w ∈ nbr Γ S v, (y * Γ.Z y (insert w (insert v S)) / Γ.Z y S) *
      (if w = x then 0 else Γ.freeProb y (insert w (insert v S)) x)
      = y * (if ¬ w = x then Γ.Z y (insert w (insert v (insert x S))) else 0) / Γ.Z y S := by
    intro w _
    by_cases hwx : w = x
    · simp [hwx]
    · have hZw := Γ.Z_pos hy (insert w (insert v S))
      have hc : insert x (insert w (insert v S)) = insert w (insert v (insert x S)) := by
        ext z
        simp only [Finset.mem_insert]
        tauto
      simp only [hwx, ↓reduceIte, not_false_eq_true, Inst.freeProb, hc]
      field_simp
  rw [Finset.sum_congr rfl key, ← Finset.sum_div, ← Finset.mul_sum]
  unfold Inst.freeProb
  rw [h, Finset.insert_comm v x S]
  field_simp

/-- **Coupling bound** (`proof.md`, line 417).  Deleting `v` changes the expected number of free
vertices in a set `X ∌ v` by at most `1 - p_S(v)`. -/
theorem sum_freeProb_insert (hy : 0 ≤ y) (S : Finset Γ.V) (v : Γ.V) (hv : v ∉ S)
    (X : Finset Γ.V) (hX : v ∉ X) :
    |∑ x ∈ X, Γ.freeProb y S x - ∑ x ∈ X, Γ.freeProb y (insert v S) x|
      ≤ 1 - Γ.freeProb y S v := by
  suffices H : ∀ n : ℕ, ∀ S : Finset Γ.V, Sᶜ.card = n → ∀ v, v ∉ S → ∀ X : Finset Γ.V, v ∉ X →
      |∑ x ∈ X, Γ.freeProb y S x - ∑ x ∈ X, Γ.freeProb y (insert v S) x|
        ≤ 1 - Γ.freeProb y S v from H _ S rfl v hv X hX
  clear hv hX X v S
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS v hv X hX
  set q : Γ.V → ℝ := fun w => y * Γ.Z y (insert w (insert v S)) / Γ.Z y S with hq
  have hq0 : ∀ w, 0 ≤ q w := fun w =>
    div_nonneg (mul_nonneg hy (Γ.Z_pos hy _).le) (Γ.Z_pos hy _).le
  have hsum : ∑ w ∈ nbr Γ S v, q w = 1 - Γ.freeProb y S v := by
    have h := Z_rec y hv
    have hZS := Γ.Z_pos hy S
    simp only [hq]
    rw [← Finset.sum_div, ← Finset.mul_sum, Inst.freeProb, eq_sub_iff_add_eq, ← add_div,
      add_comm, ← h, div_self hZS.ne']
  set B : Γ.V → ℝ := fun w =>
    ∑ x ∈ X, (if w = x then 0 else Γ.freeProb y (insert w (insert v S)) x)
      - ∑ x ∈ X, Γ.freeProb y (insert v S) x with hB
  have hdiff : ∑ x ∈ X, Γ.freeProb y S x - ∑ x ∈ X, Γ.freeProb y (insert v S) x
      = ∑ w ∈ nbr Γ S v, q w * B w := by
    have h1 : ∑ x ∈ X, Γ.freeProb y S x
        = Γ.freeProb y S v * ∑ x ∈ X, Γ.freeProb y (insert v S) x
          + ∑ w ∈ nbr Γ S v, q w *
              ∑ x ∈ X, (if w = x then 0 else Γ.freeProb y (insert w (insert v S)) x) := by
      rw [Finset.mul_sum,
        Finset.sum_congr rfl fun x hx => freeProb_mix y hy hv (fun h => hX (h ▸ hx)),
        Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
    simp only [hB, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, hsum]
    ring
  have hBabs : ∀ w ∈ nbr Γ S v, |B w| ≤ 1 := by
    intro w hw
    have hw' := mem_nbr.mp hw
    have hwS : w ∉ insert v S := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hw'.1.ne', hw'.2⟩
    have hcard : (insert v S)ᶜ.card < n := by
      rw [← hS, Finset.compl_insert]
      exact Finset.card_erase_lt_of_mem (Finset.mem_compl.mpr hv)
    have hi := ih _ hcard (insert v S) rfl w hwS (X.erase w) (Finset.notMem_erase w X)
    have hp0 := (freeProb_pos y hy (insert v S) w).le
    have hp1 := freeProb_le_one y hy (insert v S) w
    have e1 : ∑ x ∈ X, (if w = x then 0 else Γ.freeProb y (insert w (insert v S)) x)
        = ∑ x ∈ X.erase w, Γ.freeProb y (insert w (insert v S)) x := by
      rw [← Finset.filter_ne, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : w = x <;> simp [h]
    have e2 : ∃ c : ℝ, 0 ≤ c ∧ c ≤ Γ.freeProb y (insert v S) w ∧
        ∑ x ∈ X, Γ.freeProb y (insert v S) x
          = ∑ x ∈ X.erase w, Γ.freeProb y (insert v S) x + c := by
      by_cases hwX : w ∈ X
      · exact ⟨_, hp0, le_rfl, (Finset.sum_erase_add _ _ hwX).symm⟩
      · refine ⟨0, le_rfl, hp0, ?_⟩
        rw [Finset.erase_eq_of_notMem hwX, add_zero]
    obtain ⟨c, hc0, hc1, hc⟩ := e2
    have hi' := abs_le.mp hi
    simp only [hB]
    rw [e1, hc, abs_le]
    constructor <;> linarith [hi'.1, hi'.2]
  rw [hdiff, ← hsum]
  calc |∑ w ∈ nbr Γ S v, q w * B w| ≤ ∑ w ∈ nbr Γ S v, |q w * B w| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ nbr Γ S v, q w := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [abs_mul, abs_of_nonneg (hq0 w)]
        exact mul_le_of_le_one_right (hq0 w) (hBabs w hw)

/-- After deleting a set `A`, the expected number of free vertices in a set `X` disjoint from
`A` changes by at most `|A|` (`proof.md`, line 417, last sentence). -/
theorem sum_freeProb_deleted (hy : 0 ≤ y) (A X : Finset Γ.V) (hAX : Disjoint X A) :
    |∑ x ∈ X, Γ.freeProb y ∅ x - ∑ x ∈ X, Γ.freeProb y A x| ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.disjoint_insert_right] at hAX
    have h1 := ih hAX.2
    have h2 := sum_freeProb_insert y hy A a ha X hAX.1
    have h3 := freeProb_pos y hy A a
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    have h4 := abs_sub_le (∑ x ∈ X, Γ.freeProb y ∅ x) (∑ x ∈ X, Γ.freeProb y A x)
      (∑ x ∈ X, Γ.freeProb y (insert a A) x)
    linarith

end UpperMatching.Deletion
