import UpperMatching.Basic

/-!
# The benchmark graph `r · K_{d,d}` and the low matching counts

* `matchPoly_union`: the matching polynomial is multiplicative over parts with no edges between
  them;
* `matchPoly_insert`: the deletion recursion at one vertex;
* `matchPoly_blockGraph`: the matching polynomial of `blockGraph d r` is `blockPoly d ^ r`;
* `matchCount_blockGraph_perfect`: the benchmark has `(d!)^r` perfect matchings;
* `matchCount_one_of_regular`, `matchCount_two_of_regular`, `matchCount_le_two_eq`: the numbers of
  matchings with at most two edges are the same for every `d`-regular graph on `2 d r` vertices.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

section General

variable {V : Type*} (G : SimpleGraph V)

lemma matchFam_mono {S S' : Finset V} (h : S ⊆ S') : matchFam G S ⊆ matchFam G S' := by
  intro M hM
  rw [mem_matchFam] at hM ⊢
  exact ⟨fun e he => ⟨(hM.1 e he).1, fun v hv => h ((hM.1 e he).2 v hv)⟩, hM.2⟩

/-- A set of vertices spanning no edge has only the empty matching. -/
lemma matchPoly_eq_one_of_indep {S : Finset V} (h : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) :
    matchPoly G S = 1 := by
  have hF : matchFam G S = {∅} := by
    ext M
    rw [Finset.mem_singleton]
    constructor
    · intro hM
      rw [mem_matchFam] at hM
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨hE, hS⟩ := hM.1 e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hE
        exact h a (hS a (Sym2.mem_mk_left a b)) b (hS b (Sym2.mem_mk_right a b)) hE
    · rintro rfl
      exact empty_mem_matchFam S
  rw [matchPoly, hF]
  simp

lemma matchPoly_empty : matchPoly G ∅ = 1 :=
  matchPoly_eq_one_of_indep G fun a ha => absurd ha (Finset.notMem_empty a)

/-- The matching polynomial is multiplicative over parts with no edges between them. -/
theorem matchPoly_union {V : Type*} (G : SimpleGraph V) [DecidableEq V] {S S' : Finset V}
    (hdisj : Disjoint S S') (hno : ∀ a ∈ S, ∀ b ∈ S', ¬G.Adj a b) :
    matchPoly G (S ∪ S') = matchPoly G S * matchPoly G S' := by
  rw [matchPoly, matchPoly, matchPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  -- an edge inside `S ∪ S'` lies inside `S` or inside `S'`
  have hside : ∀ e : Sym2 V, e ∈ G.edgeSet → (∀ v ∈ e, v ∈ S ∪ S') →
      (∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∈ S') := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro hE hS
      rw [SimpleGraph.mem_edgeSet] at hE
      have ha := hS a (Sym2.mem_mk_left a b)
      have hb := hS b (Sym2.mem_mk_right a b)
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · left
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      · exact absurd hE (hno a ha b hb)
      · exact absurd hE.symm (hno b hb a ha)
      · right
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  -- an edge cannot lie inside both
  have hnot : ∀ e : Sym2 V, (∀ v ∈ e, v ∈ S) → (∀ v ∈ e, v ∈ S') → False := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h1 h2
      exact Finset.disjoint_left.mp hdisj (h1 a (Sym2.mem_mk_left a b))
        (h2 a (Sym2.mem_mk_left a b))
  refine Finset.sum_nbij'
    (fun M => (M.filter fun e => ∀ v ∈ e, v ∈ S, M.filter fun e => ∀ v ∈ e, v ∈ S'))
    (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    rw [mem_matchFam] at hM
    rw [Finset.mem_product, mem_matchFam, mem_matchFam]
    refine ⟨⟨fun e he => ?_, fun e he f hf => ?_⟩, ⟨fun e he => ?_, fun e he f hf => ?_⟩⟩
    · rw [Finset.mem_filter] at he
      exact ⟨(hM.1 e he.1).1, he.2⟩
    · exact hM.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
    · rw [Finset.mem_filter] at he
      exact ⟨(hM.1 e he.1).1, he.2⟩
    · exact hM.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
  · rintro ⟨M1, M2⟩ hp
    rw [Finset.mem_product, mem_matchFam, mem_matchFam] at hp
    obtain ⟨⟨h1, d1⟩, ⟨h2, d2⟩⟩ := hp
    rw [mem_matchFam]
    refine ⟨fun e he => ?_, fun e he f hf hef v hve hvf => ?_⟩
    · rcases Finset.mem_union.mp he with he | he
      · exact ⟨(h1 e he).1, fun v hv => Finset.mem_union_left _ ((h1 e he).2 v hv)⟩
      · exact ⟨(h2 e he).1, fun v hv => Finset.mem_union_right _ ((h2 e he).2 v hv)⟩
    · rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
      · exact d1 e he f hf hef v hve hvf
      · exact Finset.disjoint_left.mp hdisj ((h1 e he).2 v hve) ((h2 f hf).2 v hvf)
      · exact Finset.disjoint_left.mp hdisj ((h1 f hf).2 v hvf) ((h2 e he).2 v hve)
      · exact d2 e he f hf hef v hve hvf
  · intro M hM
    rw [mem_matchFam] at hM
    show (M.filter fun e => ∀ v ∈ e, v ∈ S) ∪ (M.filter fun e => ∀ v ∈ e, v ∈ S') = M
    ext e
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he
      rcases hside e (hM.1 e he).1 (hM.1 e he).2 with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
  · rintro ⟨M1, M2⟩ hp
    rw [Finset.mem_product, mem_matchFam, mem_matchFam] at hp
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hp
    show (((M1 ∪ M2).filter fun e => ∀ v ∈ e, v ∈ S),
      ((M1 ∪ M2).filter fun e => ∀ v ∈ e, v ∈ S')) = (M1, M2)
    refine Prod.ext ?_ ?_
    · ext e
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, hS⟩
        · exact he
        · exact (hnot e hS (h2 e he).2).elim
      · exact fun he => ⟨Or.inl he, (h1 e he).2⟩
    · ext e
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, hS⟩
        · exact (hnot e (h1 e he).2 hS).elim
        · exact he
      · exact fun he => ⟨Or.inr he, (h2 e he).2⟩
  · intro M hM
    rw [mem_matchFam] at hM
    show X ^ M.card = X ^ (M.filter fun e => ∀ v ∈ e, v ∈ S).card
      * X ^ (M.filter fun e => ∀ v ∈ e, v ∈ S').card
    rw [← pow_add, ← Finset.card_union_of_disjoint]
    · congr 2
      ext e
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      constructor
      · intro he
        rcases hside e (hM.1 e he).1 (hM.1 e he).2 with h | h
        · exact Or.inl ⟨he, h⟩
        · exact Or.inr ⟨he, h⟩
      · rintro (h | h) <;> exact h.1
    · rw [Finset.disjoint_left]
      intro e he he'
      exact hnot e (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2

/-- Deletion recursion: a matching of `S ∪ {v}` either avoids `v`, or consists of an edge `vw`
and a matching of `S - w`. -/
theorem matchPoly_insert [DecidableEq V] {S : Finset V} {v : V} (hv : v ∉ S) :
    matchPoly G (insert v S)
      = matchPoly G S + ∑ w ∈ S.filter (G.Adj v), X * matchPoly G (S.erase w) := by
  rw [matchPoly, ← Finset.sum_filter_add_sum_filter_not (matchFam G (insert v S))
    (fun M => ∀ e ∈ M, v ∉ e)]
  congr 1
  · rw [matchPoly]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext M
    rw [Finset.mem_filter, mem_matchFam, mem_matchFam]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun e he => ⟨(h1 e he).1, fun u hu => ?_⟩, h2⟩
      rcases Finset.mem_insert.mp ((h1 e he).2 u hu) with rfl | h
      · exact absurd hu (h3 e he)
      · exact h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun e he => ⟨(h1 e he).1, fun u hu => Finset.mem_insert_of_mem ((h1 e he).2 u hu)⟩,
        h2⟩, fun e he hve => hv ((h1 e he).2 v hve)⟩
  · simp only [matchPoly, Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij (fun p => insert s(v, p.1) p.2) ?_ ?_ ?_ ?_
    · rintro ⟨w, M⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter, mem_matchFam] at hp
      obtain ⟨⟨hwS, hvw⟩, hM1, hM2⟩ := hp
      have hmem : ∀ f ∈ M, ∀ u ∈ f, u ≠ v ∧ u ≠ w := by
        intro f hf u hu
        have := Finset.mem_erase.mp ((hM1 f hf).2 u hu)
        exact ⟨fun h => hv (h ▸ this.2), this.1⟩
      rw [Finset.mem_filter, mem_matchFam]
      refine ⟨⟨fun e he => ?_, fun e he f hf hef u hue huf => ?_⟩, fun h => ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | he
        · refine ⟨hvw, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hwS
        · exact ⟨(hM1 e he).1, fun u hu =>
            Finset.mem_insert_of_mem (Finset.mem_of_mem_erase ((hM1 e he).2 u hu))⟩
      · rcases Finset.mem_insert.mp he with rfl | he <;>
          rcases Finset.mem_insert.mp hf with rfl | hf
        · exact hef rfl
        · have := hmem f hf u huf
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact this.1 rfl
          · exact this.2 rfl
        · have := hmem e he u hue
          rcases Sym2.mem_iff.mp huf with rfl | rfl
          · exact this.1 rfl
          · exact this.2 rfl
        · exact hM2 e he f hf hef u hue huf
      · exact h s(v, w) (Finset.mem_insert_self _ _) (Sym2.mem_mk_left v w)
    · rintro ⟨w, M⟩ hp ⟨w', M'⟩ hp' heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_matchFam] at hp hp'
      obtain ⟨⟨hwS, hvw⟩, hM1, hM2⟩ := hp
      obtain ⟨⟨hwS', hvw'⟩, hM1', hM2'⟩ := hp'
      have hnotin : ∀ (w : V) (M : Finset (Sym2 V)),
          (∀ e ∈ M, e ∈ G.edgeSet ∧ ∀ u ∈ e, u ∈ S.erase w) → ∀ x : V, s(v, x) ∉ M := by
        intro w M hM x hx
        exact hv (Finset.mem_of_mem_erase ((hM _ hx).2 v (Sym2.mem_mk_left v x)))
      simp only at heq
      have hww : w = w' := by
        have h : s(v, w) ∈ insert s(v, w') M' := heq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp h with h | h
        · exact Sym2.congr_right.mp h
        · exact absurd h (hnotin w' M' hM1' w)
      subst hww
      have hMM : M = M' := by
        rw [← Finset.erase_insert (hnotin w M hM1 w), heq,
          Finset.erase_insert (hnotin w M' hM1' w)]
      rw [hMM]
    · intro M hM
      rw [Finset.mem_coe, Finset.mem_filter, mem_matchFam] at hM
      obtain ⟨⟨hM1, hM2⟩, hM3⟩ := hM
      push Not at hM3
      obtain ⟨e, he, hve⟩ := hM3
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      have hvw : G.Adj v w := (hM1 _ he).1
      have hwS : w ∈ S := by
        rcases Finset.mem_insert.mp ((hM1 _ he).2 w (Sym2.mem_mk_right v w)) with h | h
        · exact absurd h hvw.ne'
        · exact h
      refine ⟨⟨w, M.erase s(v, w)⟩, ?_, Finset.insert_erase he⟩
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_matchFam]
      refine ⟨⟨hwS, hvw⟩, fun f hf => ?_, fun e' he' f hf => ?_⟩
      · rw [Finset.mem_erase] at hf
        refine ⟨(hM1 f hf.2).1, fun u hu => ?_⟩
        have hne : ∀ x : V, x ∈ s(v, w) → u ≠ x := by
          rintro x hx rfl
          exact hM2 f hf.2 _ he hf.1 u hu hx
        rw [Finset.mem_erase]
        refine ⟨hne w (Sym2.mem_mk_right v w), ?_⟩
        rcases Finset.mem_insert.mp ((hM1 f hf.2).2 u hu) with h | h
        · exact absurd h (hne v (Sym2.mem_mk_left v w))
        · exact h
      · exact hM2 e' (Finset.mem_of_mem_erase he') f (Finset.mem_of_mem_erase hf)
    · rintro ⟨w, M⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter, mem_matchFam] at hp
      have hnotin : s(v, w) ∉ M := fun hx =>
        hv (Finset.mem_of_mem_erase ((hp.2.1 _ hx).2 v (Sym2.mem_mk_left v w)))
      show X * X ^ M.card = X ^ (insert s(v, w) M).card
      rw [Finset.card_insert_of_notMem hnotin, pow_succ, mul_comm]

end General

/-! ### The matching polynomial of a complete bipartite graph -/

/-- `∑_j (a choose j) (b choose j) j! x^j`, the matching polynomial of `K_{a,b}`. -/
noncomputable def kPoly (a b : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (a + 1),
    C ((a.choose j : ℚ) * (b.choose j : ℚ) * (j.factorial : ℚ)) * X ^ j

lemma kPoly_coeff (a b j : ℕ) :
    (kPoly a b).coeff j = (a.choose j : ℚ) * (b.choose j : ℚ) * (j.factorial : ℚ) := by
  rw [kPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    rw [Finset.mem_range, not_lt] at hj
    have : a.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]

lemma kPoly_self (d : ℕ) : kPoly d d = blockPoly d := by
  rw [kPoly, blockPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq]

lemma kPoly_zero_left (b : ℕ) : kPoly 0 b = 1 := by
  simp [kPoly]

/-- The recursion `K_{a+1,b}`: delete one vertex of the left side. -/
lemma kPoly_succ (a b : ℕ) :
    kPoly (a + 1) b = kPoly a b + b • (X * kPoly a (b - 1)) := by
  ext j
  rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply]
  cases j with
  | zero =>
    simp [kPoly_coeff]
  | succ j =>
    rw [Polynomial.coeff_X_mul, kPoly_coeff, kPoly_coeff, kPoly_coeff, nsmul_eq_mul]
    have h : b * (b - 1).choose j = b.choose (j + 1) * (j + 1) := by
      cases b with
      | zero => simp
      | succ b => exact Nat.add_one_mul_choose_eq b j
    have hq : (b : ℚ) * ((b - 1).choose j : ℚ) = (b.choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
      exact_mod_cast h
    rw [Nat.choose_succ_succ, Nat.factorial_succ]
    push_cast
    linear_combination (-(a.choose j : ℚ) * (j.factorial : ℚ)) * hq

/-! ### The graph `r · K_{d,d}` -/

variable {d r : ℕ}

/-- Left side of block `i`. -/
def sideL (i : Fin r) : Finset (Fin r × (Fin d ⊕ Fin d)) :=
  Finset.univ.map ⟨fun x => (i, Sum.inl x), fun _ _ h => by simpa using h⟩

/-- Right side of block `i`. -/
def sideR (i : Fin r) : Finset (Fin r × (Fin d ⊕ Fin d)) :=
  Finset.univ.map ⟨fun x => (i, Sum.inr x), fun _ _ h => by simpa using h⟩

lemma mem_sideL {i : Fin r} {p : Fin r × (Fin d ⊕ Fin d)} :
    p ∈ sideL i ↔ p.1 = i ∧ p.2.isLeft = true := by
  unfold sideL
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases p with ⟨j, x | y⟩
    · rintro ⟨rfl, -⟩; exact ⟨x, Finset.mem_univ _, rfl⟩
    · rintro ⟨-, h⟩; simp at h

lemma mem_sideR {i : Fin r} {p : Fin r × (Fin d ⊕ Fin d)} :
    p ∈ sideR i ↔ p.1 = i ∧ p.2.isRight = true := by
  unfold sideR
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases p with ⟨j, x | y⟩
    · rintro ⟨-, h⟩; simp at h
    · rintro ⟨rfl, -⟩; exact ⟨y, Finset.mem_univ _, rfl⟩

lemma card_sideL (i : Fin r) : (sideL (d := d) i).card = d := by simp [sideL]

lemma card_sideR (i : Fin r) : (sideR (d := d) i).card = d := by simp [sideR]

lemma mem_block {i : Fin r} {p : Fin r × (Fin d ⊕ Fin d)} :
    p ∈ sideL i ∪ sideR i ↔ p.1 = i := by
  rw [Finset.mem_union, mem_sideL, mem_sideR]
  rcases p with ⟨j, x | y⟩ <;> simp

lemma blockGraph_adj {p q : Fin r × (Fin d ⊕ Fin d)} :
    (blockGraph d r).Adj p q ↔
      p.1 = q.1 ∧ (p.2.isLeft = true ∧ q.2.isRight = true ∨ p.2.isRight = true ∧ q.2.isLeft = true) :=
  Iff.rfl

lemma not_isLeft_and_isRight {x : Fin d ⊕ Fin d} (h1 : x.isLeft = true) (h2 : x.isRight = true) :
    False := by
  cases x <;> simp at h1 h2

/-- The part of block `i` on `A` (left) and `B` (right) is a complete bipartite graph. -/
lemma matchPoly_sides (i : Fin r) (A : Finset (Fin r × (Fin d ⊕ Fin d))) :
    ∀ B : Finset (Fin r × (Fin d ⊕ Fin d)), A ⊆ sideL i → B ⊆ sideR i →
      matchPoly (blockGraph d r) (A ∪ B) = kPoly A.card B.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro B _ hB
    rw [Finset.empty_union, Finset.card_empty, kPoly_zero_left]
    refine matchPoly_eq_one_of_indep _ fun a ha b hb hadj => ?_
    rw [blockGraph_adj] at hadj
    have ha' := (mem_sideR.mp (hB ha)).2
    have hb' := (mem_sideR.mp (hB hb)).2
    rcases hadj.2 with h | h
    · exact not_isLeft_and_isRight h.1 ha'
    · exact not_isLeft_and_isRight h.2 hb'
  | insert v A hvA ih =>
    intro B hA hB
    have hvL : v ∈ sideL i := hA (Finset.mem_insert_self v A)
    have hA' : A ⊆ sideL i := fun x hx => hA (Finset.mem_insert_of_mem hx)
    have hLR : ∀ x, x ∈ sideL (d := d) i → x ∈ sideR i → False := fun x h1 h2 =>
      not_isLeft_and_isRight (mem_sideL.mp h1).2 (mem_sideR.mp h2).2
    have hvAB : v ∉ A ∪ B := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hvA h
      · exact hLR v hvL (hB h)
    have hfilter : (A ∪ B).filter ((blockGraph d r).Adj v) = B := by
      ext w
      rw [Finset.mem_filter, Finset.mem_union, blockGraph_adj]
      constructor
      · rintro ⟨hw | hw, -, h | h⟩
        · exact (not_isLeft_and_isRight (mem_sideL.mp (hA' hw)).2 h.2).elim
        · exact (not_isLeft_and_isRight (mem_sideL.mp hvL).2 h.1).elim
        · exact hw
        · exact hw
      · intro hw
        have h1 := mem_sideL.mp hvL
        have h2 := mem_sideR.mp (hB hw)
        exact ⟨Or.inr hw, h1.1.trans h2.1.symm, Or.inl ⟨h1.2, h2.2⟩⟩
    have hterm : ∀ w ∈ B, X * matchPoly (blockGraph d r) ((A ∪ B).erase w)
        = X * kPoly A.card (B.card - 1) := by
      intro w hw
      have hwA : w ∉ A := fun h => hLR w (hA' h) (hB hw)
      have he : (A ∪ B).erase w = A ∪ B.erase w := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hx, h | h⟩
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        · rintro (h | h)
          · exact ⟨fun hxw => hwA (hxw ▸ h), Or.inl h⟩
          · exact ⟨h.1, Or.inr h.2⟩
      rw [he, ih (B.erase w) hA' ((Finset.erase_subset w B).trans hB),
        Finset.card_erase_of_mem hw]
    rw [Finset.insert_union, matchPoly_insert _ hvAB, ih B hA' hB, hfilter,
      Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_insert_of_notMem hvA, kPoly_succ]

/-- One block `K_{d,d}` has matching polynomial `∑_j (d choose j)² j! x^j`. -/
lemma matchPoly_block (i : Fin r) :
    matchPoly (blockGraph d r) (sideL i ∪ sideR i) = blockPoly d := by
  rw [matchPoly_sides i _ _ (Finset.Subset.refl _) (Finset.Subset.refl _), card_sideL, card_sideR,
    kPoly_self]

lemma matchPoly_blocks (I : Finset (Fin r)) :
    matchPoly (blockGraph d r) (I.biUnion fun i => sideL i ∪ sideR i) = blockPoly d ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [matchPoly_empty]
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, matchPoly_union, matchPoly_block, ih,
      Finset.card_insert_of_notMem hi, pow_succ, mul_comm]
    · rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_biUnion] at hp'
      obtain ⟨j, hj, hpj⟩ := hp'
      rw [mem_block] at hp hpj
      exact hi (by rw [← hp, hpj]; exact hj)
    · intro a ha b hb hadj
      rw [Finset.mem_biUnion] at hb
      obtain ⟨j, hj, hbj⟩ := hb
      rw [mem_block] at ha hbj
      rw [blockGraph_adj] at hadj
      exact hi (by rw [← ha, hadj.1, hbj]; exact hj)

/-- The matching polynomial of `r · K_{d,d}`. -/
theorem matchPoly_blockGraph (d r : ℕ) :
    matchPoly (blockGraph d r) Finset.univ = blockPoly d ^ r := by
  have h := matchPoly_blocks (d := d) (Finset.univ : Finset (Fin r))
  have hu : (Finset.univ : Finset (Fin r)).biUnion (fun i => sideL (d := d) i ∪ sideR i)
      = Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨p.1, mem_block.mpr rfl⟩
  rw [hu] at h
  simpa using h

theorem card_blockGraph_vertices (d r : ℕ) :
    Fintype.card (Fin r × (Fin d ⊕ Fin d)) = 2 * d * r := by
  simp; ring

theorem blockGraph_isRegular (d r : ℕ) : (blockGraph d r).IsRegularOfDegree d := by
  intro p
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases p with ⟨i, x | y⟩
  · have : (blockGraph d r).neighborFinset (i, Sum.inl x) = sideR i := by
      ext q
      rw [SimpleGraph.mem_neighborFinset, blockGraph_adj, mem_sideR]
      rcases q with ⟨j, x' | y'⟩ <;> simp [eq_comm]
    rw [this, card_sideR]
  · have : (blockGraph d r).neighborFinset (i, Sum.inr y) = sideL i := by
      ext q
      rw [SimpleGraph.mem_neighborFinset, blockGraph_adj, mem_sideL]
      rcases q with ⟨j, x' | y'⟩ <;> simp [eq_comm]
    rw [this, card_sideL]

lemma blockPoly_coeff (d j : ℕ) :
    (blockPoly d).coeff j = (d.choose j : ℚ) ^ 2 * (j.factorial : ℚ) := by
  rw [← kPoly_self, kPoly_coeff, sq]

lemma natDegree_blockPoly_le (d : ℕ) : (blockPoly d).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [blockPoly_coeff, Nat.choose_eq_zero_of_lt hN]
  simp

/-- Perfect matchings of the benchmark. -/
theorem matchCount_blockGraph_perfect (d r : ℕ) :
    matchCount (blockGraph d r) (d * r) = d.factorial ^ r := by
  have h := matchPoly_coeff (G := blockGraph d r) (r * d)
  rw [matchPoly_blockGraph, Polynomial.coeff_pow_of_natDegree_le (natDegree_blockPoly_le d),
    blockPoly_coeff, Nat.choose_self] at h
  rw [Nat.mul_comm d r]
  have h' : ((d.factorial ^ r : ℕ) : ℚ) = (matchCount (blockGraph d r) (r * d) : ℚ) := by
    rw [← h]
    push_cast
    ring
  exact_mod_cast h'.symm

/-! ### Matchings with at most two edges in a regular graph -/

/-- Size one for a regular graph: the number of edges. -/
theorem matchCount_one_of_regular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) :
    matchCount G 1 = d * r * d := by
  rw [matchCount_one]
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, hV] at h
  have h2 : 2 * G.edgeFinset.card = 2 * (d * r * d) := by
    rw [← h]; ring
  exact Nat.eq_of_mul_eq_mul_left two_pos h2

/-- Two different edges with two common ends do not exist. -/
lemma eq_of_mem_of_mem {V : Type*} {e f : Sym2 V} {v v' : V} (hvv : v ≠ v')
    (h1 : v ∈ e) (h2 : v' ∈ e) (h3 : v ∈ f) (h4 : v' ∈ f) : e = f := by
  rw [(Sym2.mem_and_mem_iff hvv).mp ⟨h1, h2⟩, (Sym2.mem_and_mem_iff hvv).mp ⟨h3, h4⟩]

/-- Size two for a regular graph (additive form of `C(Nd,2) − 2N·C(d,2)`, `N = d r`). -/
theorem matchCount_two_of_regular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) :
    matchCount G 2 + 2 * (d * r) * d.choose 2 = (d * r * d).choose 2 := by
  have hE : G.edgeFinset.card = d * r * d :=
    (matchCount_one (G := G)).symm.trans (matchCount_one_of_regular G d r hreg hV)
  -- the matchings with two edges are the pairs of edges with no common end
  have hA : ((matchFam G Finset.univ).filter fun M => M.card = 2)
      = (G.edgeFinset.powersetCard 2).filter PairwiseDisjointEdges := by
    ext M
    rw [Finset.mem_filter, Finset.mem_filter, mem_matchFam, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (h1 e he).1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨fun e he => ⟨SimpleGraph.mem_edgeFinset.mp (h1 he), fun v _ => Finset.mem_univ v⟩,
        h2⟩, h3⟩
  -- the other pairs: choose the common end and two of the edges at it
  have hB : (G.edgeFinset.powersetCard 2).filter (fun M => ¬PairwiseDisjointEdges M)
      = Finset.univ.biUnion fun v : V =>
          (G.edgeFinset.filter fun e => v ∈ e).powersetCard 2 := by
    ext M
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hM, hc⟩, hn⟩
      unfold PairwiseDisjointEdges at hn
      push Not at hn
      obtain ⟨e, he, f, hf, hef, v, hve, hvf⟩ := hn
      refine ⟨v, Finset.mem_univ v, ?_⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun g hg => ?_, hc⟩
      rw [Finset.mem_filter]
      refine ⟨hM hg, ?_⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hf hg
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
        first | assumption | exact absurd rfl hef
    · rintro ⟨v, -, hM⟩
      rw [Finset.mem_powersetCard] at hM
      obtain ⟨hM, hc⟩ := hM
      refine ⟨⟨fun g hg => (Finset.mem_filter.mp (hM hg)).1, hc⟩, fun hP => ?_⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      have hx := (Finset.mem_filter.mp (hM (Finset.mem_insert_self x {y}))).2
      have hy := (Finset.mem_filter.mp
        (hM (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
      exact hP x (Finset.mem_insert_self x {y}) y
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy v hx hy
  have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint fun v : V =>
      (G.edgeFinset.filter fun e => v ∈ e).powersetCard 2 := by
    intro v _ v' _ hvv
    rw [Function.onFun, Finset.disjoint_left]
    intro M hM hM'
    rw [Finset.mem_powersetCard] at hM hM'
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hM.2
    have hx := (Finset.mem_filter.mp (hM.1 (Finset.mem_insert_self x {y}))).2
    have hy := (Finset.mem_filter.mp
      (hM.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
    have hx' := (Finset.mem_filter.mp (hM'.1 (Finset.mem_insert_self x {y}))).2
    have hy' := (Finset.mem_filter.mp
      (hM'.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
    exact hxy (eq_of_mem_of_mem hvv hx hx' hy hy')
  have hinc : ∀ v : V, (G.edgeFinset.filter fun e => v ∈ e).card = d := by
    intro v
    have : (G.edgeFinset.filter fun e => v ∈ e) = G.incidenceFinset v := by
      ext e
      rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset]
      rfl
    rw [this, SimpleGraph.card_incidenceFinset_eq_degree, hreg.degree_eq]
  have hBcard : ((G.edgeFinset.powersetCard 2).filter
      (fun M => ¬PairwiseDisjointEdges M)).card = 2 * (d * r) * d.choose 2 := by
    rw [hB, Finset.card_biUnion hdisj]
    simp only [Finset.card_powersetCard, hinc, Finset.sum_const, Finset.card_univ, smul_eq_mul, hV]
    ring
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.edgeFinset.powersetCard 2)
    (p := PairwiseDisjointEdges)
  rw [hBcard, Finset.card_powersetCard, hE] at hsplit
  rw [matchCount_eq_card, hA]
  exact hsplit

/-- Sizes 0, 1, 2 agree with the benchmark for every input. -/
theorem matchCount_le_two_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r k : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) (hk : k ≤ 2) :
    matchCount G k = matchCount (blockGraph d r) k := by
  have hreg' := blockGraph_isRegular d r
  have hV' := card_blockGraph_vertices d r
  interval_cases k
  · rw [matchCount_zero, matchCount_zero]
  · rw [matchCount_one_of_regular G d r hreg hV,
      matchCount_one_of_regular (blockGraph d r) d r hreg' hV']
  · have h1 := matchCount_two_of_regular G d r hreg hV
    have h2 := matchCount_two_of_regular (blockGraph d r) d r hreg' hV'
    omega

end UpperMatching
