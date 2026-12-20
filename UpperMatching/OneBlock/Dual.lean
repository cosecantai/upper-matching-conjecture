import UpperMatching.Basic

/-!
# The one-block inequality: the polynomial side (Lemma 3.4)

`mu a b` is the matching polynomial of the complete bipartite graph `K_{a,b}`.  With
`b = blockPoly d = mu d d`, `p = b' / d = d * mu (d-1) (d-1)` and `C = b - x p = mu d (d-1)`
we produce polynomials `f 0, f 1, …` with
`(d - i) f i - x i (i - 1) f (i - 1) = p - i C` for `0 ≤ i ≤ d` and `f i - f j` coefficientwise
nonnegative for `i ≤ j ≤ d - 1` (`exists_dual`).

The `f i` are given by the two-index recursion `phi`; everything follows from the two contiguous
relations `mu_succ_left`, `mu_succ_right` of the polynomials `mu a b`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace OneBlock

/-! ### Coefficientwise nonnegativity -/

/-- All coefficients are nonnegative. -/
def Nn (p : ℚ[X]) : Prop := ∀ k, 0 ≤ p.coeff k

lemma nn_zero : Nn 0 := fun k => by simp

lemma nn_one : Nn 1 := fun k => by
  rw [coeff_one]; split_ifs <;> norm_num

lemma nn_X : Nn X := fun k => by
  rw [coeff_X]; split_ifs <;> norm_num

lemma nn_C {c : ℚ} (h : 0 ≤ c) : Nn (C c) := fun k => by
  rw [coeff_C]; split_ifs <;> simp [h]

lemma nn_natCast (n : ℕ) : Nn (n : ℚ[X]) := by
  rw [← C_eq_natCast]; exact nn_C (Nat.cast_nonneg n)

lemma Nn.add {p q : ℚ[X]} (hp : Nn p) (hq : Nn q) : Nn (p + q) := fun k => by
  simpa [coeff_add] using add_nonneg (hp k) (hq k)

lemma Nn.mul {p q : ℚ[X]} (hp : Nn p) (hq : Nn q) : Nn (p * q) := fun k => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma Nn.pow {p : ℚ[X]} (hp : Nn p) (n : ℕ) : Nn (p ^ n) := by
  induction n with
  | zero => simpa using nn_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

lemma Nn.sum {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]} (h : ∀ i ∈ s, Nn (f i)) :
    Nn (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]; exact Finset.sum_nonneg fun i hi => h i hi k

/-! ### The matching polynomial of `K_{a,b}` -/

/-- The matching polynomial of the complete bipartite graph `K_{a,b}`:
`∑_k (a choose k) (b choose k) k! x^k`. -/
noncomputable def mu (a b : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (a + 1),
    C ((a.choose k : ℚ) * (b.choose k : ℚ) * (k.factorial : ℚ)) * X ^ k

lemma mu_coeff (a b k : ℕ) :
    (mu a b).coeff k = (a.choose k : ℚ) * (b.choose k : ℚ) * (k.factorial : ℚ) := by
  rw [mu, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ a
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
    · simp
    · intro j hj
      have : k ≠ j := by
        have := Finset.mem_range.mp hj
        omega
      simp [this]

lemma nn_mu (a b : ℕ) : Nn (mu a b) := fun k => by
  rw [mu_coeff]; positivity

lemma blockPoly_eq_mu (d : ℕ) : blockPoly d = mu d d := by
  ext k
  rw [mu_coeff, blockPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ d
  · rw [Finset.sum_eq_single k]
    · simp [sq]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
    · simp
    · intro j hj
      have : k ≠ j := by
        have := Finset.mem_range.mp hj
        omega
      simp [this]

lemma mu_comm (a b : ℕ) : mu a b = mu b a := by
  ext k
  rw [mu_coeff, mu_coeff]
  ring

@[simp] lemma mu_zero_right (a : ℕ) : mu a 0 = 1 := by
  ext k
  rw [mu_coeff, coeff_one]
  cases k with
  | zero => simp
  | succ k => simp

@[simp] lemma mu_zero_left (b : ℕ) : mu 0 b = 1 := by
  rw [mu_comm, mu_zero_right]

/-- Deleting a vertex on the right: it is free, or it is matched to one of the `a` vertices on
the left. -/
lemma mu_succ_right (a b : ℕ) :
    mu a (b + 1) = mu a b + (a : ℚ[X]) * X * mu (a - 1) b := by
  ext k
  rw [coeff_add, mul_assoc, coeff_natCast_mul, mu_coeff, mu_coeff]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, mu_coeff, Nat.choose_succ_succ' b k]
    cases a with
    | zero => simp
    | succ a =>
      have h := Nat.add_one_mul_choose_eq a k
      have h' : ((a + 1 : ℕ) : ℚ) * (a.choose k : ℚ)
          = ((a + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
        exact_mod_cast h
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast at h' ⊢
      linear_combination (-(b.choose k : ℚ) * (k.factorial : ℚ)) * h'

/-- Deleting a vertex on the left. -/
lemma mu_succ_left (a b : ℕ) :
    mu (a + 1) b = mu a b + (b : ℚ[X]) * X * mu a (b - 1) := by
  rw [mu_comm (a + 1) b, mu_succ_right, mu_comm b a, mu_comm (b - 1) a]

/-- Marking an edge of a matching of `K_{d,d}`. -/
lemma derivative_mu_self (d : ℕ) :
    derivative (mu d d) = (d : ℚ[X]) * ((d : ℚ[X]) * mu (d - 1) (d - 1)) := by
  ext k
  rw [coeff_derivative, coeff_natCast_mul, coeff_natCast_mul, mu_coeff, mu_coeff]
  cases d with
  | zero => simp
  | succ a =>
    have h := Nat.add_one_mul_choose_eq a k
    have h' : ((a + 1 : ℕ) : ℚ) * (a.choose k : ℚ)
        = ((a + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast h
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    push_cast at h'
    linear_combination (-((a : ℚ) + 1) * (a.choose k : ℚ) * (k.factorial : ℚ)
      - ((a + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) * (k.factorial : ℚ)) * h'

/-! ### The polynomials `p` and `C` -/

/-- `p = b' / d`. -/
noncomputable def pPoly (d : ℕ) : ℚ[X] := (d : ℚ[X]) * mu (d - 1) (d - 1)

/-- `C = b - x p`. -/
noncomputable def cPoly (d : ℕ) : ℚ[X] := mu d (d - 1)

lemma natCast_mul_pPoly (d : ℕ) : (d : ℚ[X]) * pPoly d = derivative (blockPoly d) := by
  rw [blockPoly_eq_mu, derivative_mu_self, pPoly]

lemma X_mul_pPoly_add_cPoly (d : ℕ) : X * pPoly d + cPoly d = blockPoly d := by
  rw [blockPoly_eq_mu, pPoly, cPoly]
  cases d with
  | zero => simp
  | succ a =>
    rw [mu_succ_right (a + 1) a, Nat.add_sub_cancel]
    ring

/-! ### The dual polynomials -/

/-- `phi n a = ∑_t n (n-1) ⋯ (n-t+1) x^t mu (a-t) (a-1-t)`, by recursion.  The dual polynomial
`f i` for degree `d` is `phi (d-1-i) (d-1)`. -/
noncomputable def phi : ℕ → ℕ → ℚ[X]
  | 0, a => mu a (a - 1)
  | n + 1, a => mu a (a - 1) + ((n + 1 : ℕ) : ℚ[X]) * X * phi n (a - 1)

lemma phi_zero (a : ℕ) : phi 0 a = mu a (a - 1) := rfl

lemma phi_succ (n a : ℕ) :
    phi (n + 1) a = mu a (a - 1) + ((n + 1 : ℕ) : ℚ[X]) * X * phi n (a - 1) := rfl

lemma nn_phi (n a : ℕ) : Nn (phi n a) := by
  induction n generalizing a with
  | zero => exact nn_mu _ _
  | succ n ih =>
    rw [phi_succ]
    exact (nn_mu _ _).add (((nn_natCast _).mul nn_X).mul (ih _))

lemma nn_phi_succ_sub (n a : ℕ) : Nn (phi (n + 1) a - phi n a) := by
  induction n generalizing a with
  | zero =>
    have : phi (0 + 1) a - phi 0 a = X * phi 0 (a - 1) := by
      simp only [phi_succ, phi_zero]; push_cast; ring
    rw [this]
    exact nn_X.mul (nn_phi _ _)
  | succ n ih =>
    have : phi (n + 1 + 1) a - phi (n + 1) a
        = X * phi (n + 1) (a - 1)
          + ((n + 1 : ℕ) : ℚ[X]) * X * (phi (n + 1) (a - 1) - phi n (a - 1)) := by
      rw [phi_succ (n + 1) a, phi_succ n a]; push_cast; ring
    rw [this]
    exact (nn_X.mul (nn_phi _ _)).add (((nn_natCast _).mul nn_X).mul (ih _))

lemma nn_phi_sub {m n : ℕ} (h : m ≤ n) (a : ℕ) : Nn (phi n a - phi m a) := by
  induction n, h using Nat.le_induction with
  | base => simpa using nn_zero
  | succ n _ ih =>
    have : phi (n + 1) a - phi m a = (phi (n + 1) a - phi n a) + (phi n a - phi m a) := by ring
    rw [this]
    exact (nn_phi_succ_sub n a).add ih

/-- The recurrence for `phi`, in the variables `n = d - 1 - i` and `δ = i`. -/
lemma phi_rec (n δ : ℕ) :
    ((n + 1 : ℕ) : ℚ[X]) * phi n (n + δ)
        - X * (δ : ℚ[X]) * ((δ : ℚ[X]) - 1) * phi (n + 1) (n + δ)
      = ((n + δ + 1 : ℕ) : ℚ[X]) * mu (n + δ) (n + δ)
        - (δ : ℚ[X]) * mu (n + δ + 1) (n + δ) := by
  induction n with
  | zero =>
    rw [phi_succ, phi_zero, phi_zero]
    simp only [Nat.zero_add]
    cases δ with
    | zero => simp
    | succ e =>
      have h1 := mu_succ_left (e + 1) (e + 1)
      have h2 := mu_succ_right (e + 1) e
      have h3 := mu_succ_left e e
      simp only [Nat.add_sub_cancel] at h1 h2 h3 ⊢
      push_cast at h1 h2 h3 ⊢
      linear_combination ((e : ℚ[X]) + 1) * h1 - h2 + (((e : ℚ[X]) + 1) * X) * h3
  | succ n ih =>
    have e1 : n + 1 + δ = (n + δ) + 1 := by omega
    rw [phi_succ (n + 1), phi_succ n, e1]
    have h1 := mu_succ_left (n + δ + 1) (n + δ + 1)
    have h2 := mu_succ_right (n + δ + 1) (n + δ)
    simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    push_cast at h1 h2 ih ⊢
    linear_combination ((n : ℚ[X]) + 1 + 1) * X * ih + (δ : ℚ[X]) * h1
      - ((n : ℚ[X]) + 1 + 1) * h2

/-- **Lemma 3.4.**  The dual polynomials: they satisfy the recurrence, and they decrease
coefficientwise along `0, 1, …, d - 1`. -/
theorem exists_dual (d : ℕ) :
    ∃ f : ℕ → ℚ[X],
      (∀ i, i ≤ d →
        ((d - i : ℕ) : ℚ[X]) * f i - X * (i : ℚ[X]) * ((i : ℚ[X]) - 1) * f (i - 1)
          = pPoly d - (i : ℚ[X]) * cPoly d) ∧
      ∀ i j, i ≤ j → j + 1 ≤ d → Nn (f i - f j) := by
  cases d with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [pPoly]
    · intro i j _ hj
      omega
  | succ a =>
    refine ⟨fun i => phi (a - i) a, ?_, ?_⟩
    · intro i hi
      rw [pPoly, cPoly]
      simp only [Nat.add_sub_cancel]
      rcases Nat.lt_or_ge i (a + 1) with hlt | hge
      · -- `i ≤ a`
        obtain ⟨n, rfl⟩ : ∃ n, a = n + i := ⟨a - i, by omega⟩
        have h := phi_rec n i
        have e1 : n + i + 1 - i = n + 1 := by omega
        have e2 : n + i - i = n := by omega
        rw [e1, e2]
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp only [Nat.add_zero] at h ⊢
          push_cast at h ⊢
          linear_combination h
        · have e3 : n + i - (i - 1) = n + 1 := by omega
          rw [e3]
          exact h
      · -- `i = a + 1`
        obtain rfl : i = a + 1 := by omega
        have h1 := mu_succ_left a a
        simp only [Nat.sub_self, Nat.add_sub_cancel, phi_zero]
        push_cast
        linear_combination ((a : ℚ[X]) + 1) * h1
    · intro i j hij hj
      exact nn_phi_sub (by omega) a

end OneBlock

end UpperMatching
