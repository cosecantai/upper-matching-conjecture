import UpperMatching.Interior.Defs

/-!
# Rounding the good edges: the linear-algebra step

`proof.md`, lines 463–465.  For an instance `Γ` (a `d`-regular graph) we work with the adjacency
operator `op` on functions `Γ.V → ℝ` (not divided by `d`), and prove by Cauchy–Schwarz and double
counting, without spectral theory:

* `op_contr`: `‖A f‖² ≤ d² ‖f‖²` (the contraction property of `P = A / d`);
* `walk5_eq_ip`: the number of walks with five edges from `u` to `w` is the inner product of the
  rows `A² e_u` and `A³ e_w`;
* `cn_ge_of_walk`: if `w` is joined to both `u` and `v` by at least `(39/40) d⁴` walks with five
  edges, then `u` and `v` have at least `9 d / 10` common neighbours.
-/

open Finset

open scoped Classical

namespace UpperMatching.Round

variable (Γ : Inst)

/-- The adjacency indicator, as a real number. -/
noncomputable def adj (u v : Γ.V) : ℝ := if Γ.G.Adj u v then 1 else 0

/-- The number of common neighbours of `u` and `v`. -/
noncomputable def cn (u v : Γ.V) : ℕ := (univ.filter fun x => Γ.G.Adj u x ∧ Γ.G.Adj v x).card

/-- The adjacency operator `f ↦ A f`. -/
noncomputable def op (f : Γ.V → ℝ) (w : Γ.V) : ℝ := ∑ x, adj Γ w x * f x

/-- The standard inner product of two real functions on the vertices. -/
noncomputable def ip (f g : Γ.V → ℝ) : ℝ := ∑ w, f w * g w

/-- The row `A e_u`. -/
noncomputable def row1 (u : Γ.V) : Γ.V → ℝ := fun w => adj Γ w u

/-- The row `A² e_u`. -/
noncomputable def row2 (u : Γ.V) : Γ.V → ℝ := op Γ (row1 Γ u)

/-- The row `A³ e_u`. -/
noncomputable def row3 (u : Γ.V) : Γ.V → ℝ := op Γ (row2 Γ u)

variable {Γ}

lemma adj_comm (u v : Γ.V) : adj Γ u v = adj Γ v u := by
  simp only [adj, Γ.G.adj_comm]

lemma adj_mul_self (u v : Γ.V) : adj Γ u v * adj Γ u v = adj Γ u v := by
  unfold adj; split_ifs <;> simp

lemma adj_nonneg (u v : Γ.V) : 0 ≤ adj Γ u v := by
  unfold adj; split_ifs <;> simp

/-- The degree of every vertex is `d`. -/
lemma card_nbrs (u : Γ.V) : (univ.filter fun x => Γ.G.Adj u x).card = Γ.d := by
  have h := Γ.hreg u
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at h
  convert h

lemma sum_adj (u : Γ.V) : ∑ x, adj Γ u x = Γ.d := by
  unfold adj
  rw [Finset.sum_boole, card_nbrs]

lemma sum_adj' (u : Γ.V) : ∑ x, adj Γ x u = Γ.d := by
  simp only [adj_comm _ u, sum_adj]

lemma ip_comm (f g : Γ.V → ℝ) : ip Γ f g = ip Γ g f := by
  unfold ip; exact Finset.sum_congr rfl fun w _ => mul_comm _ _

lemma ip_self_nonneg (f : Γ.V → ℝ) : 0 ≤ ip Γ f f :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The adjacency operator is self-adjoint. -/
lemma ip_op (f g : Γ.V → ℝ) : ip Γ (op Γ f) g = ip Γ f (op Γ g) := by
  unfold ip op
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  rw [adj_comm x w]; ring

/-- Contraction: `‖A f‖² ≤ d² ‖f‖²`. -/
lemma op_contr (f : Γ.V → ℝ) : ip Γ (op Γ f) (op Γ f) ≤ (Γ.d : ℝ) ^ 2 * ip Γ f f := by
  have h1 : ∀ w, op Γ f w * op Γ f w ≤ (Γ.d : ℝ) * ∑ x, adj Γ w x * (f x) ^ 2 := by
    intro w
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Γ.V) (fun x => adj Γ w x)
      (fun x => adj Γ w x * f x)
    have e1 : ∑ x, adj Γ w x * (adj Γ w x * f x) = op Γ f w := by
      unfold op
      exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, adj_mul_self]
    have e2 : ∑ x, adj Γ w x ^ 2 = Γ.d := by
      rw [← sum_adj w]
      exact Finset.sum_congr rfl fun x _ => by rw [pow_two, adj_mul_self]
    have e3 : ∑ x, (adj Γ w x * f x) ^ 2 = ∑ x, adj Γ w x * (f x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, pow_two (adj Γ w x), adj_mul_self]
    rw [e1, e2, e3] at h
    calc op Γ f w * op Γ f w = op Γ f w ^ 2 := (pow_two _).symm
      _ ≤ _ := h
  calc ip Γ (op Γ f) (op Γ f) ≤ ∑ w, (Γ.d : ℝ) * ∑ x, adj Γ w x * (f x) ^ 2 :=
        Finset.sum_le_sum fun w _ => h1 w
    _ = (Γ.d : ℝ) * ∑ x, ∑ w, adj Γ w x * (f x) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Γ.d : ℝ) * ∑ x, (Γ.d : ℝ) * (f x) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, sum_adj']
    _ = (Γ.d : ℝ) ^ 2 * ip Γ f f := by
        unfold ip
        rw [← Finset.mul_sum]
        have : ∑ x, f x ^ 2 = ∑ x, f x * f x :=
          Finset.sum_congr rfl fun x _ => pow_two _
        rw [this]; ring

lemma op_add (f g : Γ.V → ℝ) (w : Γ.V) :
    op Γ (fun x => f x + g x) w = op Γ f w + op Γ g w := by
  unfold op
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma ip_add_left (f g k : Γ.V → ℝ) :
    ip Γ (fun x => f x + g x) k = ip Γ f k + ip Γ g k := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma ip_add_right (k f g : Γ.V → ℝ) :
    ip Γ k (fun x => f x + g x) = ip Γ k f + ip Γ k g := by
  rw [ip_comm, ip_add_left, ip_comm f, ip_comm g]

/-- `⟨A e_u, A e_v⟩` is the number of common neighbours. -/
lemma ip_row1 (u v : Γ.V) : ip Γ (row1 Γ u) (row1 Γ v) = cn Γ u v := by
  unfold ip row1 cn adj
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : Γ.G.Adj w u <;> by_cases h2 : Γ.G.Adj w v <;>
    simp [h1, h2, Γ.G.adj_comm u w, Γ.G.adj_comm v w]

lemma ip_row1_self (u : Γ.V) : ip Γ (row1 Γ u) (row1 Γ u) = Γ.d := by
  unfold ip row1
  rw [← sum_adj' u]
  exact Finset.sum_congr rfl fun w _ => adj_mul_self _ _

lemma ip_row2_le (u : Γ.V) : ip Γ (row2 Γ u) (row2 Γ u) ≤ (Γ.d : ℝ) ^ 3 := by
  have h := op_contr (row1 Γ u)
  rw [ip_row1_self] at h
  calc ip Γ (row2 Γ u) (row2 Γ u) ≤ (Γ.d : ℝ) ^ 2 * Γ.d := h
    _ = (Γ.d : ℝ) ^ 3 := by ring

lemma ip_row3_le (u : Γ.V) : ip Γ (row3 Γ u) (row3 Γ u) ≤ (Γ.d : ℝ) ^ 5 := by
  have h := op_contr (row2 Γ u)
  have h2 := ip_row2_le u
  calc ip Γ (row3 Γ u) (row3 Γ u) ≤ (Γ.d : ℝ) ^ 2 * ip Γ (row2 Γ u) (row2 Γ u) := h
    _ ≤ (Γ.d : ℝ) ^ 2 * (Γ.d : ℝ) ^ 3 := by gcongr
    _ = (Γ.d : ℝ) ^ 5 := by ring

/-- The number of walks with five edges as a sum of products of adjacency indicators. -/
lemma walk5_eq_sum (u v : Γ.V) :
    (Γ.walk5 u v : ℝ) = ∑ p1, ∑ p2, ∑ p3, ∑ p4,
      adj Γ u p1 * adj Γ p1 p2 * adj Γ p2 p3 * adj Γ p3 p4 * adj Γ p4 v := by
  unfold Inst.walk5
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Nat.cast_sum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p4 _ => ?_
  unfold adj
  by_cases h1 : Γ.G.Adj u p1 <;> by_cases h2 : Γ.G.Adj p1 p2 <;> by_cases h3 : Γ.G.Adj p2 p3 <;>
    by_cases h4 : Γ.G.Adj p3 p4 <;> by_cases h5 : Γ.G.Adj p4 v <;> simp [h1, h2, h3, h4, h5]

/-- `(A⁵)_{uv} = ⟨A² e_u, A³ e_v⟩`. -/
lemma walk5_eq_ip (u v : Γ.V) : (Γ.walk5 u v : ℝ) = ip Γ (row2 Γ u) (row3 Γ v) := by
  rw [walk5_eq_sum]
  have key : ∀ w, row2 Γ u w * row3 Γ v w = ∑ p1, ∑ p3, ∑ p4,
      adj Γ u p1 * adj Γ p1 w * adj Γ w p3 * adj Γ p3 p4 * adj Γ p4 v := by
    intro w
    unfold row3 row2 op row1
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p3 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p4 _ => ?_
    rw [adj_comm w p1, adj_comm p1 u]
    ring
  unfold ip
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => (key w).symm

/-- The linear-algebra step (`proof.md`, lines 463–465): if `w` is joined to both `u` and `v` by
at least `(39/40) d⁴` walks with five edges, then `u` and `v` have at least `9 d / 10` common
neighbours.  (The source obtains `4 d / 5`.) -/
theorem cn_ge_of_walk {u v w : Γ.V} (hu : 39 * Γ.d ^ 4 ≤ 40 * Γ.walk5 u w)
    (hv : 39 * Γ.d ^ 4 ≤ 40 * Γ.walk5 v w) : 9 * Γ.d ≤ 10 * cn Γ u v := by
  rcases Nat.eq_zero_or_pos Γ.d with hd0 | hdpos
  · rw [hd0]; exact Nat.zero_le _
  have hD : (0 : ℝ) < Γ.d := by exact_mod_cast hdpos
  set D : ℝ := (Γ.d : ℝ) with hDdef
  have hu' : 39 * D ^ 4 ≤ 40 * (Γ.walk5 u w : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hu
    push_cast at h
    exact h
  have hv' : 39 * D ^ 4 ≤ 40 * (Γ.walk5 v w : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hv
    push_cast at h
    exact h
  -- the vectors
  set f : Γ.V → ℝ := fun x => row1 Γ u x + row1 Γ v x with hf
  set s : Γ.V → ℝ := fun x => row2 Γ u x + row2 Γ v x with hs
  set b : Γ.V → ℝ := row3 Γ w with hb
  have hsop : s = op Γ f := by
    funext x
    simp only [hs, hf, row2]
    rw [op_add]
  -- the norm of `f`
  have hff : ip Γ f f = 2 * D + 2 * (cn Γ u v : ℝ) := by
    rw [hf, ip_add_left, ip_add_right, ip_add_right, ip_row1_self, ip_row1_self, ip_row1,
      ip_comm (row1 Γ v) (row1 Γ u), ip_row1]
    ring
  have hss : ip Γ s s ≤ D ^ 2 * (2 * D + 2 * (cn Γ u v : ℝ)) := by
    rw [hsop, ← hff]; exact op_contr f
  have hsb : ip Γ s b = (Γ.walk5 u w : ℝ) + (Γ.walk5 v w : ℝ) := by
    rw [hs, ip_add_left, walk5_eq_ip, walk5_eq_ip]
  have hbb : ip Γ b b ≤ D ^ 5 := ip_row3_le w
  -- `‖D s - 2 b‖² ≥ 0`
  have hexp : ∑ x, (D * s x - 2 * b x) ^ 2
      = D ^ 2 * ip Γ s s - 4 * D * ip Γ s b + 4 * ip Γ b b := by
    unfold ip
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hnn : 0 ≤ ∑ x, (D * s x - 2 * b x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [hexp] at hnn
  -- combine
  have h1 : (19 / 5) * D ^ 5 ≤ D ^ 2 * ip Γ s s := by
    have : 4 * D * ip Γ s b ≥ 4 * D * ((39 / 20) * D ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hsb]; linarith
    nlinarith
  have h2 : D ^ 2 * ip Γ s s ≤ D ^ 4 * (2 * D + 2 * (cn Γ u v : ℝ)) := by
    calc D ^ 2 * ip Γ s s ≤ D ^ 2 * (D ^ 2 * (2 * D + 2 * (cn Γ u v : ℝ))) := by gcongr
      _ = _ := by ring
  have h3 : (19 / 5) * D ≤ 2 * D + 2 * (cn Γ u v : ℝ) := by
    have hD4 : (0 : ℝ) < D ^ 4 := by positivity
    have : D ^ 4 * ((19 / 5) * D) ≤ D ^ 4 * (2 * D + 2 * (cn Γ u v : ℝ)) := by
      calc D ^ 4 * ((19 / 5) * D) = (19 / 5) * D ^ 5 := by ring
        _ ≤ _ := h1.trans h2
    exact le_of_mul_le_mul_left this hD4
  have h4 : (9 : ℝ) * D ≤ 10 * (cn Γ u v : ℝ) := by linarith
  have h5 : ((9 * Γ.d : ℕ) : ℝ) ≤ ((10 * cn Γ u v : ℕ) : ℝ) := by
    push_cast
    exact h4
  exact Nat.cast_le.mp h5

end UpperMatching.Round
