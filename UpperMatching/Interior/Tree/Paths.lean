import UpperMatching.Interior.Tree.Compare

/-!
# Lemma 4.4, step 3: counting the discrepancies along paths

`extSum G k F v e base` is the sum of `F` over the paths with `k` edges that extend the state
`(v, e ++ base)`; the function `F` is evaluated at the last vertex of the path and at the part
of its ancestor list above `base`.

The discrepancy `dl` at a state `(v, anc)` with distinct ancestors is at most the number `Xc 1`
of ancestors whose adjacency to `v` disagrees with the parity of their distance (`dl_le_Xc`).
A disagreement with an ancestor `a` gives, on the path from `a` to `v`, either a triangle
through `a` and the last edge (`triE`) or, at some earlier vertex of the path, a three-edge path
from `a` with nonadjacent ends (`uE`, summed along the path in `cumU`): `disP_le`.  Counting
paths gives the bounds for `XT k = ∑_v extSum k (Xc 1) v [] []` (`XT_le`) and for the total
potential `∑_v psi n v []` (`PT_le`) in terms of the numbers `Tri` of ordered triangles and
`Ups` of ordered three-edge paths with nonadjacent ends (`proof.md`, line 345).
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Tree

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The sum of `F` over the paths with `k` edges extending the state `(v, e ++ base)`. -/
noncomputable def extSum : ℕ → (V → List V → ℕ) → V → List V → List V → ℕ
  | 0, F, v, e, _ => F v e
  | k + 1, F, v, e, base => ∑ w ∈ av G v (e ++ base), extSum k F w (v :: e) base

/-- `F` at the parent state. -/
def tailSt (F : V → List V → ℕ) : V → List V → ℕ
  | _, [] => 0
  | _, y :: l => F y l

variable {G}

lemma extSum_succ (k : ℕ) (F : V → List V → ℕ) (v : V) (e base : List V) :
    extSum G (k + 1) F v e base = ∑ w ∈ av G v (e ++ base), extSum G k F w (v :: e) base := rfl

lemma extSum_add (k : ℕ) (F F' : V → List V → ℕ) : ∀ (v : V) (e base : List V),
    extSum G k (fun x l => F x l + F' x l) v e base
      = extSum G k F v e base + extSum G k F' v e base := by
  induction k with
  | zero => intro v e base; rfl
  | succ k ih => intro v e base; simp only [extSum_succ, ih, Finset.sum_add_distrib]

lemma extSum_le_of_inv (Inv : V → List V → Prop) (base : List V)
    (hstep : ∀ v e w, Inv v e → w ∈ av G v (e ++ base) → Inv w (v :: e))
    {F F' : V → List V → ℕ} (hF : ∀ y l, Inv y l → F y l ≤ F' y l) (k : ℕ) :
    ∀ (v : V) (e : List V), Inv v e → extSum G k F v e base ≤ extSum G k F' v e base := by
  induction k with
  | zero => intro v e h; exact hF v e h
  | succ k ih =>
    intro v e h
    rw [extSum_succ, extSum_succ]
    exact Finset.sum_le_sum fun w hw => ih w (v :: e) (hstep v e w h hw)

lemma av_append_subset (v : V) (e base : List V) : av G v (e ++ base) ⊆ av G v (e ++ []) := by
  intro w hw
  rw [mem_av] at hw ⊢
  refine ⟨hw.1, fun h => hw.2 ?_⟩
  rw [List.append_nil] at h
  exact List.mem_append_left _ h

lemma extSum_base_le (k : ℕ) (F : V → List V → ℕ) : ∀ (v : V) (e base : List V),
    extSum G k F v e base ≤ extSum G k F v e [] := by
  induction k with
  | zero => intro v e base; exact le_rfl
  | succ k ih =>
    intro v e base
    rw [extSum_succ, extSum_succ]
    exact (Finset.sum_le_sum fun w _ => ih w (v :: e) base).trans
      (Finset.sum_le_sum_of_subset (av_append_subset v e base))

lemma extSum_rebase (k : ℕ) (F : V → List V → ℕ) (b base : List V) : ∀ (v : V) (e : List V),
    extSum G k F v (e ++ b) base = extSum G k (fun x l => F x (l ++ b)) v e (b ++ base) := by
  induction k with
  | zero => intro v e; rfl
  | succ k ih =>
    intro v e
    rw [extSum_succ, extSum_succ, List.append_assoc]
    exact Finset.sum_congr rfl fun w _ => ih w (v :: e)

lemma extSum_le_mul {d : ℕ} (hd : ∀ v, (nbr G v).card ≤ d) (k : ℕ) (F : V → List V → ℕ)
    (base : List V) (B : ℕ) (h : ∀ (w : V) (e : List V), extSum G k F w e base ≤ B)
    (v : V) (e : List V) : extSum G (k + 1) F v e base ≤ d * B := by
  rw [extSum_succ]
  calc ∑ w ∈ av G v (e ++ base), extSum G k F w (v :: e) base
      ≤ ∑ _w ∈ av G v (e ++ base), B := Finset.sum_le_sum fun w _ => h w (v :: e)
    _ = (av G v (e ++ base)).card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ d * B := Nat.mul_le_mul_right _ (card_av_le hd v _)

lemma extSum_tailSt_le {d : ℕ} (hd : ∀ v, (nbr G v).card ≤ d) (k : ℕ) (F : V → List V → ℕ) :
    ∀ (v : V) (e base : List V),
      extSum G (k + 1) (tailSt F) v e base ≤ d * extSum G k F v e base := by
  induction k with
  | zero =>
    intro v e base
    rw [extSum_succ]
    simp only [extSum, tailSt, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_av_le hd v _)
  | succ k ih =>
    intro v e base
    rw [extSum_succ, extSum_succ k, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => ih w (v :: e) base

/-- `psi` through path sums. -/
lemma psi_succ_eq (d n : ℕ) : ∀ (v : V) (anc : List V),
    psi G d (n + 1) v anc = d * psi G d n v anc + extSum G n (dl G d) v anc [] := by
  induction n with
  | zero => intro v anc; simp [psi, extSum]
  | succ n ih =>
    intro v anc
    rw [psi_succ (n + 1), extSum_succ, List.append_nil, psi_succ n,
      Finset.sum_congr rfl fun w _ => ih w (v :: anc), Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-! ### The discrepancy and the disagreeing ancestors -/

variable (G)

/-- The number of members of the list whose adjacency to `v` disagrees with the parity of their
distance from `v`; the head of the list is at distance `n`. -/
noncomputable def Xc : ℕ → V → List V → ℕ
  | _, _, [] => 0
  | n, v, u :: L => (if (G.Adj v u ↔ Odd n) then 0 else 1) + Xc (n + 1) v L

/-- The number of members of the list adjacent to `v`. -/
noncomputable def Ac (v : V) : List V → ℕ
  | [] => 0
  | u :: L => (if G.Adj v u then 1 else 0) + Ac v L

/-- The number of positions at odd distance; the head of the list is at distance `n`. -/
noncomputable def Ec : ℕ → List V → ℕ
  | _, [] => 0
  | n, _ :: L => (if Odd n then 1 else 0) + Ec (n + 1) L

/-- The ancestor `a`, at distance `|L|`, disagrees with `v`. -/
noncomputable def disP (a v : V) (L : List V) : ℕ :=
  if (G.Adj v a ↔ Odd L.length) then 0 else 1

variable {G}

lemma Xc_append (v u : V) : ∀ (l : List V) (n : ℕ),
    Xc G n v (l ++ [u]) = Xc G n v l + (if (G.Adj v u ↔ Odd (n + l.length)) then 0 else 1) := by
  intro l
  induction l with
  | nil => intro n; simp [Xc]
  | cons x l ih =>
    intro n
    have e : n + 1 + l.length = n + (l.length + 1) := by omega
    simp only [List.cons_append, Xc, ih, List.length_cons, e]
    ring

lemma Xc_one_append (v a : V) (l : List V) :
    Xc G 1 v (l ++ [a]) = Xc G 1 v l + disP G a v (l ++ [a]) := by
  rw [Xc_append, disP, List.length_append, List.length_singleton, add_comm 1]

lemma card_av_cons {v u : V} {anc : List V} (hu : u ∉ anc) :
    (av G v (u :: anc)).card + (if G.Adj v u then 1 else 0) = (av G v anc).card := by
  by_cases h : G.Adj v u
  · have e : av G v anc = insert u (av G v (u :: anc)) := by
      ext w
      simp only [mem_av, Finset.mem_insert, List.mem_cons, not_or]
      constructor
      · intro hw
        by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr ⟨hw.1, hwu, hw.2⟩
      · rintro (rfl | hw)
        · exact ⟨h, hu⟩
        · exact ⟨hw.1, hw.2.2⟩
    have hn : u ∉ av G v (u :: anc) := by simp [mem_av]
    rw [e, Finset.card_insert_of_notMem hn]
    simp [h]
  · have e : av G v (u :: anc) = av G v anc := by
      ext w
      simp only [mem_av, List.mem_cons, not_or]
      exact ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, fun hwu => h (hwu ▸ hw.1), hw.2⟩⟩
    rw [e]
    simp [h]

lemma card_av_add_Ac (v : V) : ∀ anc : List V, anc.Nodup →
    (av G v anc).card + Ac G v anc = (nbr G v).card := by
  intro anc
  induction anc with
  | nil => intro _; simp [av_nil, Ac]
  | cons u L ih =>
    intro h
    rw [List.nodup_cons] at h
    have h1 := card_av_cons (G := G) (v := v) h.1
    have h2 := ih h.2
    simp only [Ac]
    omega

lemma Ec_eq : ∀ (L : List V) (n : ℕ),
    Ec n L = if Odd n then (L.length + 1) / 2 else L.length / 2 := by
  intro L
  induction L with
  | nil => intro n; simp [Ec]
  | cons u L ih =>
    intro n
    simp only [Ec, ih, List.length_cons, Nat.odd_add_one]
    by_cases h : Odd n
    · simp [h]; omega
    · simp [h]

lemma Ac_Ec_Xc (v : V) : ∀ (L : List V) (n : ℕ),
    Ac G v L ≤ Ec n L + Xc G n v L ∧ Ec n L ≤ Ac G v L + Xc G n v L := by
  intro L
  induction L with
  | nil => intro n; simp [Ac, Ec, Xc]
  | cons u L ih =>
    intro n
    obtain ⟨h1, h2⟩ := ih (n + 1)
    simp only [Ac, Ec, Xc]
    by_cases ha : G.Adj v u <;> by_cases ho : Odd n <;> simp [ha, ho] <;> omega

/-- The discrepancy of the number of available children is at most the number of ancestors
whose adjacency disagrees with odd distance (`proof.md`, line 345). -/
lemma dl_le_Xc {d : ℕ} (hreg : ∀ v, (nbr G v).card = d) (v : V) (anc : List V)
    (hn : anc.Nodup) : dl G d v anc ≤ Xc G 1 v anc := by
  have h1 := card_av_add_Ac (G := G) v anc hn
  rw [hreg] at h1
  have h2 := Ac_Ec_Xc (G := G) v anc 1
  have h3 := Ec_eq anc 1
  simp only [odd_one, ite_true] at h3
  unfold dl sd alpha
  omega

/-! ### Triangles and three-edge paths on the path from an ancestor -/

variable (G)

/-- A triangle through the ancestor `a` and the last edge of the path. -/
noncomputable def triE (a : V) : V → List V → ℕ
  | _, [] => 0
  | v, x :: _ => if G.Adj a v ∧ G.Adj a x then 1 else 0

/-- The last three edges of the path, preceded by `a`, form a three-edge path from `a` with
nonadjacent distinct ends. -/
noncomputable def uE (a : V) : V → List V → ℕ
  | v, _ :: x :: _ => if G.Adj a x ∧ ¬ G.Adj a v ∧ a ≠ v then 1 else 0
  | _, _ => 0

/-- The number of vertices of the path at which `uE` holds. -/
noncomputable def cumU (a : V) : V → List V → ℕ
  | _, [] => 0
  | v, x :: L => uE G a v (x :: L) + cumU a x L

/-- `(v, L)` is a state on a walk from `a` that does not return to `a`: `L` ends with `a`. -/
def Wk (a : V) : V → List V → Prop
  | v, [] => v = a
  | v, x :: L => G.Adj x v ∧ v ≠ a ∧ Wk a x L

variable {G}

lemma Wk_mem {a : V} : ∀ (L : List V) (v : V), Wk G a v L → a ∈ v :: L := by
  intro L
  induction L with
  | nil => intro v h; simp only [Wk] at h; simp [h]
  | cons x L ih => intro v h; exact List.mem_cons_of_mem _ (ih x h.2.2)

lemma Wk_step {a : V} (base : List V) (v : V) (e : List V) (w : V) (h : Wk G a v e)
    (hw : w ∈ av G v (e ++ base)) : Wk G a w (v :: e) := by
  rw [mem_av] at hw
  refine ⟨hw.1, ?_, h⟩
  rintro rfl
  rcases List.mem_cons.mp (Wk_mem e v h) with h1 | h1
  · exact G.ne_of_adj hw.1 h1.symm
  · exact hw.2 (List.mem_append_left _ h1)

/-- A missing odd chord from `a` gives a three-edge path from `a` with nonadjacent ends: take
the first missing one (`proof.md`, line 345). -/
theorem cumU_pos (a : V) : ∀ (L : List V) (v : V), Wk G a v L → Odd L.length → ¬ G.Adj a v →
    1 ≤ cumU G a v L
  | [], _, _, h, _ => by simp at h
  | [x], v, hW, _, hadj => by
      simp only [Wk] at hW
      exact absurd (hW.2.2 ▸ hW.1) hadj
  | x1 :: x2 :: L, v, hW, hodd, hadj => by
      simp only [Wk] at hW
      by_cases h : G.Adj a x2
      · have : uE G a v (x1 :: x2 :: L) = 1 := by simp [uE, h, hadj, Ne.symm hW.2.1]
        simp only [cumU]
        omega
      · have hodd' : Odd L.length := by
          simp only [List.length_cons] at hodd
          rcases hodd with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        have := cumU_pos a L x2 hW.2.2.2.2 hodd' h
        simp only [cumU]
        omega

/-- A disagreement with the ancestor `a` gives a triangle or a three-edge path. -/
lemma disP_le (a v : V) (L : List V) (hW : Wk G a v L) :
    disP G a v L ≤ triE G a v L + cumU G a v L := by
  unfold disP
  split_ifs with h
  · exact Nat.zero_le _
  by_cases ho : Odd L.length
  · have hna : ¬ G.Adj a v := fun hav => h ⟨fun _ => ho, fun _ => hav.symm⟩
    have := cumU_pos a L v hW ho hna
    omega
  · have hav : G.Adj v a := by
      by_contra hc
      exact h ⟨fun h' => absurd h' hc, fun h' => absurd h' ho⟩
    cases L with
    | nil =>
      simp only [Wk] at hW
      exact absurd hW (G.ne_of_adj hav)
    | cons x1 L1 =>
      simp only [Wk] at hW
      have ho1 : Odd L1.length := by
        simp only [List.length_cons] at ho
        by_contra hc
        exact ho (Nat.odd_add_one.mpr hc)
      by_cases h1 : G.Adj a x1
      · have : triE G a v (x1 :: L1) = 1 := by simp [triE, hav.symm, h1]
        omega
      · have := cumU_pos a L1 x1 hW.2.2 ho1 h1
        simp only [cumU]
        omega

/-! ### Counting paths through a triangle or a three-edge path -/

variable (G)

/-- The number of ordered triangles `(a, b, c)` at `a`. -/
noncomputable def tau (a : V) : ℕ :=
  ∑ b ∈ nbr G a, ∑ c ∈ nbr G b, if G.Adj a c then 1 else 0

/-- The number of walks `(a, b, c, e)` with `a ≠ e` and `a`, `e` nonadjacent. -/
noncomputable def ups (a : V) : ℕ :=
  ∑ b ∈ nbr G a, ∑ c ∈ nbr G b, ∑ e ∈ nbr G c, if ¬ G.Adj a e ∧ a ≠ e then 1 else 0

/-- The number of ordered triangles. -/
noncomputable def Tri : ℕ := ∑ a, tau G a

/-- The number of ordered three-edge paths with nonadjacent distinct ends. -/
noncomputable def Ups : ℕ := ∑ a, ups G a

/-- The total number of disagreeing ancestors over the paths with `k` edges. -/
noncomputable def XT (k : ℕ) : ℕ := ∑ v, extSum G k (Xc G 1) v [] []

/-- The total discrepancy over the paths with `k` edges. -/
noncomputable def Tot (d k : ℕ) : ℕ := ∑ v, extSum G k (dl G d) v [] []

/-- The total potential. -/
noncomputable def PT (d n : ℕ) : ℕ := ∑ v, psi G d n v []

variable {G}

lemma extSum_triE_two (a x : V) (e base : List V) :
    extSum G 2 (triE G a) x e base ≤ tau G a := by
  simp only [extSum, triE]
  calc ∑ w1 ∈ av G x (e ++ base), ∑ w2 ∈ av G w1 (x :: e ++ base),
          (if G.Adj a w2 ∧ G.Adj a w1 then 1 else 0)
      ≤ ∑ w1 ∈ av G x (e ++ base),
          (if G.Adj a w1 then ∑ c ∈ nbr G w1, (if G.Adj a c then 1 else 0) else 0) := by
        refine Finset.sum_le_sum fun w1 _ => ?_
        by_cases h : G.Adj a w1
        · simp only [h, and_true, ite_true]
          exact Finset.sum_le_sum_of_subset (av_subset_nbr _ _)
        · simp [h]
    _ ≤ ∑ w1 ∈ (Finset.univ : Finset V),
          (if G.Adj a w1 then ∑ c ∈ nbr G w1, (if G.Adj a c then 1 else 0) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = tau G a := by rw [tau, nbr, Finset.sum_filter]

lemma extSum_uE_three (a x : V) (e base : List V) :
    extSum G 3 (uE G a) x e base ≤ ups G a := by
  simp only [extSum, uE]
  calc ∑ w1 ∈ av G x (e ++ base), ∑ w2 ∈ av G w1 (x :: e ++ base),
          ∑ w3 ∈ av G w2 (w1 :: x :: e ++ base),
            (if G.Adj a w1 ∧ ¬ G.Adj a w3 ∧ a ≠ w3 then 1 else 0)
      ≤ ∑ w1 ∈ av G x (e ++ base),
          (if G.Adj a w1 then ∑ c ∈ nbr G w1, ∑ e' ∈ nbr G c,
            (if ¬ G.Adj a e' ∧ a ≠ e' then 1 else 0) else 0) := by
        refine Finset.sum_le_sum fun w1 _ => ?_
        by_cases h : G.Adj a w1
        · simp only [h, true_and, ite_true]
          exact (Finset.sum_le_sum fun w2 _ =>
            Finset.sum_le_sum_of_subset (av_subset_nbr _ _)).trans
            (Finset.sum_le_sum_of_subset (av_subset_nbr _ _))
        · simp [h]
    _ ≤ ∑ w1 ∈ (Finset.univ : Finset V),
          (if G.Adj a w1 then ∑ c ∈ nbr G w1, ∑ e' ∈ nbr G c,
            (if ¬ G.Adj a e' ∧ a ≠ e' then 1 else 0) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ups G a := by rw [ups, nbr, Finset.sum_filter]

section Regular

variable {d : ℕ} (hd : ∀ v, (nbr G v).card ≤ d)
include hd

lemma extSum_triE_le (a : V) (base : List V) (m : ℕ) : ∀ (x : V) (e : List V),
    extSum G (m + 2) (triE G a) x e base ≤ d ^ m * tau G a := by
  induction m with
  | zero => intro x e; simpa using extSum_triE_two a x e base
  | succ m ih =>
    intro x e
    calc extSum G (m + 2 + 1) (triE G a) x e base ≤ d * (d ^ m * tau G a) :=
          extSum_le_mul hd (m + 2) _ base _ ih x e
      _ = d ^ (m + 1) * tau G a := by ring

lemma extSum_uE_le (a : V) (base : List V) (m : ℕ) : ∀ (x : V) (e : List V),
    extSum G (m + 3) (uE G a) x e base ≤ d ^ m * ups G a := by
  induction m with
  | zero => intro x e; simpa using extSum_uE_three a x e base
  | succ m ih =>
    intro x e
    calc extSum G (m + 3 + 1) (uE G a) x e base ≤ d * (d ^ m * ups G a) :=
          extSum_le_mul hd (m + 3) _ base _ ih x e
      _ = d ^ (m + 1) * ups G a := by ring

omit hd in
lemma extSum_uE_small (a : V) (base : List V) (k : ℕ) (hk : k ≤ 2) :
    extSum G k (uE G a) a [] base = 0 := by
  interval_cases k <;> simp [extSum, uE]

omit hd in
lemma extSum_triE_small (a : V) (base : List V) (k : ℕ) (hk : k ≤ 1) :
    extSum G k (triE G a) a [] base = 0 := by
  interval_cases k <;> simp [extSum, triE]

omit hd in
lemma cumU_eq (a v : V) (L : List V) :
    cumU G a v L = uE G a v L + tailSt (cumU G a) v L := by
  cases L with
  | nil => simp [cumU, uE, tailSt]
  | cons x L => rfl

lemma extSum_cumU_succ_le (a : V) (k : ℕ) (v : V) (e base : List V) :
    extSum G (k + 1) (cumU G a) v e base
      ≤ extSum G (k + 1) (uE G a) v e base + d * extSum G k (cumU G a) v e base := by
  have h : cumU G a = fun x l => uE G a x l + tailSt (cumU G a) x l := by
    funext x l
    exact cumU_eq a x l
  conv_lhs => rw [h]
  rw [extSum_add]
  exact Nat.add_le_add_left (extSum_tailSt_le hd k _ v e base) _

lemma extSum_cumU_small (a : V) (k : ℕ) (hk : k ≤ 2) :
    extSum G k (cumU G a) a [] [] = 0 := by
  have h0 : extSum G 0 (cumU G a) a [] [] = 0 := rfl
  have h1 : extSum G 1 (cumU G a) a [] [] = 0 := by
    have := extSum_cumU_succ_le hd a 0 a [] []
    rw [extSum_uE_small a [] 1 (by omega), h0] at this
    simpa using this
  have h2 : extSum G 2 (cumU G a) a [] [] = 0 := by
    have := extSum_cumU_succ_le hd a 1 a [] []
    rw [extSum_uE_small a [] 2 (by omega), h1] at this
    simpa using this
  interval_cases k <;> assumption

lemma extSum_cumU_le (a : V) (m : ℕ) :
    extSum G (m + 3) (cumU G a) a [] [] ≤ (m + 1) * d ^ m * ups G a := by
  induction m with
  | zero =>
    have := extSum_cumU_succ_le hd a 2 a [] []
    rw [extSum_cumU_small hd a 2 le_rfl] at this
    have h3 := extSum_uE_le hd a [] 0 a []
    simp only [pow_zero, one_mul, zero_add, mul_zero, add_zero] at this h3 ⊢
    exact this.trans h3
  | succ m ih =>
    have := extSum_cumU_succ_le hd a (m + 3) a [] []
    have h3 := extSum_uE_le hd a [] (m + 1) a []
    calc extSum G (m + 1 + 3) (cumU G a) a [] []
        ≤ d ^ (m + 1) * ups G a + d * ((m + 1) * d ^ m * ups G a) :=
          this.trans (Nat.add_le_add h3 (Nat.mul_le_mul_left _ ih))
      _ = (m + 1 + 1) * d ^ (m + 1) * ups G a := by ring

omit hd in
lemma extSum_disP_le (a : V) (k : ℕ) :
    extSum G k (disP G a) a [] []
      ≤ extSum G k (triE G a) a [] [] + extSum G k (cumU G a) a [] [] := by
  rw [← extSum_add]
  exact extSum_le_of_inv (Wk G a) [] (fun v e w h hw => Wk_step [] v e w h hw)
    (fun y l h => disP_le a y l h) k a [] rfl

lemma extSum_disP_small (a : V) (k : ℕ) (hk : k ≤ 1) : extSum G k (disP G a) a [] [] = 0 := by
  have := extSum_disP_le (G := G) a k
  rw [extSum_triE_small a [] k hk, extSum_cumU_small hd a k (by omega)] at this
  omega

lemma extSum_disP_two (a : V) : extSum G 2 (disP G a) a [] [] ≤ tau G a := by
  have := extSum_disP_le (G := G) a 2
  rw [extSum_cumU_small hd a 2 le_rfl] at this
  exact this.trans (extSum_triE_two a a [] [])

lemma extSum_disP_ge_three (a : V) (m : ℕ) :
    extSum G (m + 3) (disP G a) a [] [] ≤ d ^ (m + 1) * tau G a + (m + 1) * d ^ m * ups G a :=
  (extSum_disP_le a (m + 3)).trans
    (Nat.add_le_add (extSum_triE_le hd a [] (m + 1) a []) (extSum_cumU_le hd a m))

omit hd in
lemma sum_nbr_comm (g : V → V → ℕ) :
    ∑ v, ∑ w ∈ nbr G v, g v w = ∑ w, ∑ v ∈ nbr G w, g v w := by
  refine Finset.sum_comm' fun v w => ?_
  simp only [Finset.mem_univ, mem_nbr, true_and, and_true]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma sum_nbr_le (g : V → ℕ) : ∑ v, ∑ w ∈ nbr G v, g w ≤ d * ∑ w, g w := by
  rw [sum_nbr_comm (fun _ w => g w), Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hd w)

/-- Removing the first vertex of the paths: the disagreements with the first vertex are counted
by `disP`, the others are disagreements on a shorter path. -/
lemma XT_succ_le (k : ℕ) :
    XT G (k + 1) ≤ d * XT G k + ∑ a, extSum G (k + 1) (disP G a) a [] [] := by
  have hv : ∀ v : V, extSum G (k + 1) (Xc G 1) v [] []
      ≤ ∑ w ∈ nbr G v, extSum G k (Xc G 1) w [] [] + extSum G (k + 1) (disP G v) v [] [] := by
    intro v
    have hav : av G v ([] ++ []) = nbr G v := av_nil v
    rw [extSum_succ, extSum_succ, hav, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := extSum_rebase (G := G) k (Xc G 1) [v] [] w []
    have h2 := extSum_rebase (G := G) k (disP G v) [v] [] w []
    have h3 : (fun x l => Xc G 1 x (l ++ [v]))
        = fun x l => Xc G 1 x l + disP G v x (l ++ [v]) := by
      funext x l
      exact Xc_one_append x v l
    simp only [List.nil_append, List.append_nil] at h1 h2
    rw [h1, h3, extSum_add, h2]
    exact Nat.add_le_add_right (extSum_base_le k _ w [] [v]) _
  calc XT G (k + 1) ≤ ∑ v, (∑ w ∈ nbr G v, extSum G k (Xc G 1) w [] []
          + extSum G (k + 1) (disP G v) v [] []) := Finset.sum_le_sum fun v _ => hv v
    _ = ∑ v, ∑ w ∈ nbr G v, extSum G k (Xc G 1) w [] []
          + ∑ a, extSum G (k + 1) (disP G a) a [] [] := Finset.sum_add_distrib
    _ ≤ d * XT G k + ∑ a, extSum G (k + 1) (disP G a) a [] [] :=
        Nat.add_le_add_right (sum_nbr_le hd _) _

omit hd in
lemma XT_zero : XT G 0 = 0 := by simp [XT, extSum, Xc]

lemma XT_one : XT G 1 = 0 := by
  have h := XT_succ_le hd 0
  rw [XT_zero, Finset.sum_eq_zero fun a _ => extSum_disP_small hd a 1 le_rfl] at h
  simpa using h

lemma XT_two : XT G 2 ≤ Tri G := by
  have h := XT_succ_le hd 1
  rw [XT_one hd] at h
  simp only [mul_zero, zero_add] at h
  exact h.trans (Finset.sum_le_sum fun a _ => extSum_disP_two hd a)

/-- The number of disagreeing ancestors over the paths with `m + 3` edges. -/
theorem XT_le (m : ℕ) :
    XT G (m + 3) ≤ (m + 2) * d ^ (m + 1) * Tri G + (m + 1) ^ 2 * d ^ m * Ups G := by
  have hN : ∀ m : ℕ, ∑ a, extSum G (m + 3) (disP G a) a [] []
      ≤ d ^ (m + 1) * Tri G + (m + 1) * d ^ m * Ups G := by
    intro m
    calc ∑ a, extSum G (m + 3) (disP G a) a [] []
        ≤ ∑ a, (d ^ (m + 1) * tau G a + (m + 1) * d ^ m * ups G a) :=
          Finset.sum_le_sum fun a _ => extSum_disP_ge_three hd a m
      _ = d ^ (m + 1) * Tri G + (m + 1) * d ^ m * Ups G := by
          rw [Finset.sum_add_distrib, Tri, Ups, Finset.mul_sum, Finset.mul_sum]
  induction m with
  | zero =>
    have h := XT_succ_le hd 2
    have h2 := XT_two hd
    have h3 := hN 0
    calc XT G 3 ≤ d * Tri G + (d ^ (0 + 1) * Tri G + (0 + 1) * d ^ 0 * Ups G) :=
          h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h2) h3)
      _ = (0 + 2) * d ^ (0 + 1) * Tri G + (0 + 1) ^ 2 * d ^ 0 * Ups G := by ring
  | succ m ih =>
    have h := XT_succ_le hd (m + 3)
    have h3 := hN (m + 1)
    calc XT G (m + 1 + 3)
        ≤ d * ((m + 2) * d ^ (m + 1) * Tri G + (m + 1) ^ 2 * d ^ m * Ups G)
          + (d ^ (m + 1 + 1) * Tri G + (m + 1 + 1) * d ^ (m + 1) * Ups G) :=
          h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ih) h3)
      _ = (m + 1 + 2) * d ^ (m + 1 + 1) * Tri G
          + ((m + 1) ^ 2 + (m + 2)) * (d ^ (m + 1) * Ups G) := by ring
      _ ≤ (m + 1 + 2) * d ^ (m + 1 + 1) * Tri G + (m + 1 + 1) ^ 2 * d ^ (m + 1) * Ups G := by
          have e : (m + 1) ^ 2 + (m + 2) ≤ (m + 1 + 1) ^ 2 := by nlinarith
          calc (m + 1 + 2) * d ^ (m + 1 + 1) * Tri G
                + ((m + 1) ^ 2 + (m + 2)) * (d ^ (m + 1) * Ups G)
              ≤ (m + 1 + 2) * d ^ (m + 1 + 1) * Tri G
                + (m + 1 + 1) ^ 2 * (d ^ (m + 1) * Ups G) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _
            _ = _ := by ring

end Regular

section Total

variable {d : ℕ} (hreg : ∀ v, (nbr G v).card = d)
include hreg

lemma Tot_le_XT (k : ℕ) : Tot G d k ≤ XT G k := by
  refine Finset.sum_le_sum fun v _ => ?_
  refine extSum_le_of_inv (fun v e => (v :: e).Nodup) [] ?_
    (fun y l h => dl_le_Xc hreg y l (List.nodup_cons.mp h).2) k v [] (List.nodup_singleton v)
  intro v e w h hw
  rw [mem_av, List.append_nil] at hw
  refine List.nodup_cons.mpr ⟨?_, h⟩
  rw [List.mem_cons, not_or]
  exact ⟨fun hwv => G.ne_of_adj hw.1 hwv.symm, hw.2⟩

omit hreg in
lemma PT_succ (n : ℕ) : PT G d (n + 1) = d * PT G d n + Tot G d n := by
  simp only [PT, Tot, psi_succ_eq, Finset.sum_add_distrib, Finset.mul_sum]

omit hreg in
lemma PT_zero : PT G d 0 = 0 := by simp [PT, psi]

lemma PT_small (n : ℕ) (hn : n ≤ 2) : PT G d n = 0 := by
  have hd : ∀ v, (nbr G v).card ≤ d := fun v => (hreg v).le
  have h0 : Tot G d 0 = 0 := Nat.le_zero.mp ((Tot_le_XT hreg 0).trans XT_zero.le)
  have h1 : Tot G d 1 = 0 := Nat.le_zero.mp ((Tot_le_XT hreg 1).trans (XT_one hd).le)
  have e1 : PT G d 1 = 0 := by rw [PT_succ, PT_zero, h0]; rfl
  have e2 : PT G d 2 = 0 := by rw [PT_succ, e1, h1]; rfl
  interval_cases n
  · exact PT_zero
  · exact e1
  · exact e2

lemma PT_three : PT G d 3 ≤ Tri G := by
  have hd : ∀ v, (nbr G v).card ≤ d := fun v => (hreg v).le
  rw [PT_succ, PT_small hreg 2 le_rfl, mul_zero, zero_add]
  exact (Tot_le_XT hreg 2).trans (XT_two hd)

/-- The total potential (`proof.md`, line 345). -/
theorem PT_le (m : ℕ) :
    PT G d (m + 4) ≤ (m + 2) ^ 2 * d ^ (m + 1) * Tri G + (m + 2) ^ 3 * d ^ m * Ups G := by
  have hd : ∀ v, (nbr G v).card ≤ d := fun v => (hreg v).le
  induction m with
  | zero =>
    have h3 := (Tot_le_XT hreg 3).trans (XT_le hd 0)
    have h := PT_three hreg
    rw [PT_succ]
    calc d * PT G d 3 + Tot G d 3
        ≤ d * Tri G + ((0 + 2) * d ^ (0 + 1) * Tri G + (0 + 1) ^ 2 * d ^ 0 * Ups G) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h) h3
      _ = 3 * (d * Tri G) + Ups G := by ring
      _ ≤ 4 * (d * Tri G) + 8 * Ups G :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_mul_of_pos_left _ (by norm_num))
      _ = (0 + 2) ^ 2 * d ^ (0 + 1) * Tri G + (0 + 2) ^ 3 * d ^ 0 * Ups G := by ring
  | succ m ih =>
    have h3 := (Tot_le_XT hreg (m + 4)).trans (XT_le hd (m + 1))
    rw [PT_succ]
    have e1 : (m + 2) ^ 2 + (m + 3) ≤ (m + 1 + 2) ^ 2 := by nlinarith
    have e2 : (m + 2) ^ 3 + (m + 2) ^ 2 ≤ (m + 1 + 2) ^ 3 := by nlinarith [sq_nonneg (m + 2)]
    calc d * PT G d (m + 4) + Tot G d (m + 4)
        ≤ d * ((m + 2) ^ 2 * d ^ (m + 1) * Tri G + (m + 2) ^ 3 * d ^ m * Ups G)
          + ((m + 1 + 2) * d ^ (m + 1 + 1) * Tri G + (m + 1 + 1) ^ 2 * d ^ (m + 1) * Ups G) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) h3
      _ = ((m + 2) ^ 2 + (m + 3)) * (d ^ (m + 1 + 1) * Tri G)
          + ((m + 2) ^ 3 + (m + 2) ^ 2) * (d ^ (m + 1) * Ups G) := by ring
      _ ≤ (m + 1 + 2) ^ 2 * (d ^ (m + 1 + 1) * Tri G)
          + (m + 1 + 2) ^ 3 * (d ^ (m + 1) * Ups G) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ e1) (Nat.mul_le_mul_right _ e2)
      _ = _ := by ring

end Total

end Tree

end UpperMatching
