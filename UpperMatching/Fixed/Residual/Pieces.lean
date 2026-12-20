import UpperMatching.Fixed.Residual.Weighted

/-!
# Residual counts (Lemma 5.7): the weighted sums of one piece at the weight `x = d`

The value at `x = d` of the matching polynomial of a complete bipartite piece `K_{a,b}` and of a
clique `K_a`, with `a, b ≤ d + C`, compared with `d!`:

* `bip_bound`: `P_{a,b}(d) d^d ≤ K₁ d! d^{a+b} e^{d - (a+b)/2}`;
* `clique_bound`: `Q_a(d)^4 (a+1) d^{2d} ≤ K₂ (d!)² d^{4a} e^{2d - 2a}`, the factor `a + 1` being
  the loss of a clique cell (`(2j-1)!! ≤ √((2j)!) (2j+1)^{-1/4}`).

The factorial estimate behind both is `factorial_mul_pow_self_le`:
`j! d^d ≤ (2e)^C d! d^j e^{d-j}` for `j ≤ d + C` (the estimate `w!/d! ≤ (e/d)^{d-w}` of the proof of Lemma 5.7(i)).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Residual

/-! ### Factorials -/

lemma factorial_pow_le {j d : ℕ} (h : j ≤ d) : j.factorial ^ d ≤ d.factorial ^ j := by
  induction d, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    calc j.factorial ^ (d + 1) = j.factorial ^ d * j.factorial := pow_succ _ _
      _ ≤ d.factorial ^ j * (d + 1) ^ j :=
          Nat.mul_le_mul ih ((Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left (by omega) j))
      _ = (d + 1).factorial ^ j := by rw [Nat.factorial_succ, mul_pow, mul_comm]

lemma pow_self_le_factorial_mul_exp (d : ℕ) :
    (d : ℝ) ^ d ≤ (d.factorial : ℝ) * Real.exp d := by
  have h := Real.pow_div_factorial_le_exp (x := (d : ℝ)) (Nat.cast_nonneg d) d
  rwa [div_le_iff₀ (by positivity), mul_comm] at h

/-- `j! d^{d-j} ≤ d! e^{d-j}` for `j ≤ d`. -/
lemma factorial_mul_pow_le {j d : ℕ} (h : j ≤ d) :
    (j.factorial : ℝ) * (d : ℝ) ^ (d - j) ≤ (d.factorial : ℝ) * Real.exp ((d : ℝ) - j) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : j = 0 := by omega
    simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have hexp : Real.exp (((j + m : ℕ) : ℝ) - j) = Real.exp m := by
    push_cast; ring_nf
  rw [hexp, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.pos_iff_ne_zero.mp hd)]
  have h1 : ((j.factorial : ℝ)) ^ (j + m) ≤ ((j + m).factorial : ℝ) ^ j := by
    exact_mod_cast factorial_pow_le h
  have h2 := pow_self_le_factorial_mul_exp (j + m)
  calc ((j.factorial : ℝ) * ((j + m : ℕ) : ℝ) ^ m) ^ (j + m)
      = (j.factorial : ℝ) ^ (j + m) * ((((j + m : ℕ) : ℝ)) ^ (j + m)) ^ m := by ring
    _ ≤ ((j + m).factorial : ℝ) ^ j
          * (((j + m).factorial : ℝ) * Real.exp ((j + m : ℕ) : ℝ)) ^ m := by gcongr
    _ = (((j + m).factorial : ℝ) * Real.exp m) ^ (j + m) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          show ((m : ℝ) * ((j + m : ℕ) : ℝ)) = ((j + m : ℕ) : ℝ) * m by ring]
        ring

/-- `j! d^d ≤ (2e)^C d! d^j e^{d-j}` for `j ≤ d + C`, `C ≤ d`. -/
lemma factorial_mul_pow_self_le {C d j : ℕ} (hC : C ≤ d) (hj : j ≤ d + C) :
    (j.factorial : ℝ) * (d : ℝ) ^ d
      ≤ (2 * Real.exp 1) ^ C * (d.factorial : ℝ) * (d : ℝ) ^ j * Real.exp ((d : ℝ) - j) := by
  have he : (1 : ℝ) ≤ 2 * Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hK : (1 : ℝ) ≤ (2 * Real.exp 1) ^ C := one_le_pow₀ he
  rcases le_or_gt j d with h | h
  · have h1 := factorial_mul_pow_le h
    calc (j.factorial : ℝ) * (d : ℝ) ^ d
        = ((j.factorial : ℝ) * (d : ℝ) ^ (d - j)) * (d : ℝ) ^ j := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ ((d.factorial : ℝ) * Real.exp ((d : ℝ) - j)) * (d : ℝ) ^ j := by gcongr
      _ = 1 * ((d.factorial : ℝ) * (d : ℝ) ^ j * Real.exp ((d : ℝ) - j)) := by ring
      _ ≤ (2 * Real.exp 1) ^ C * ((d.factorial : ℝ) * (d : ℝ) ^ j * Real.exp ((d : ℝ) - j)) := by
          gcongr
      _ = _ := by ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hm : m ≤ C := by omega
    have h1 : ((d + m).factorial : ℝ) ≤ (d.factorial : ℝ) * (2 * (d : ℝ)) ^ m := by
      have h0 := Nat.factorial_mul_descFactorial (n := d + m) (k := m) (by omega)
      rw [Nat.add_sub_cancel] at h0
      have h2 : (d + m).descFactorial m ≤ (2 * d) ^ m :=
        (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) m)
      rw [← h0]
      exact_mod_cast Nat.mul_le_mul_left _ h2
    have hexp : Real.exp ((d : ℝ) - ((d + m : ℕ) : ℝ)) = Real.exp (-(m : ℝ)) := by
      push_cast; ring_nf
    have h3 : (2 : ℝ) ^ m ≤ (2 * Real.exp 1) ^ C * Real.exp (-(m : ℝ)) := by
      have h4 : (2 * Real.exp 1) ^ m ≤ (2 * Real.exp 1) ^ C := pow_le_pow_right₀ he hm
      have h5 : (2 * Real.exp 1) ^ m * Real.exp (-(m : ℝ)) = 2 ^ m := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        simp
      rw [← h5]
      gcongr
    rw [hexp]
    calc ((d + m).factorial : ℝ) * (d : ℝ) ^ d
        ≤ (d.factorial : ℝ) * (2 * (d : ℝ)) ^ m * (d : ℝ) ^ d := by gcongr
      _ = (d.factorial : ℝ) * (d : ℝ) ^ (d + m) * 2 ^ m := by ring
      _ ≤ (d.factorial : ℝ) * (d : ℝ) ^ (d + m)
            * ((2 * Real.exp 1) ^ C * Real.exp (-(m : ℝ))) := by gcongr
      _ = _ := by ring

lemma choose_le (d j u : ℕ) (h : j + u ≤ 2 * d) :
    ((j + u).choose j : ℝ) ≤ (2 * (d : ℝ)) ^ u / (u.factorial : ℝ) := by
  rw [Nat.choose_symm_add]
  calc (((j + u).choose u : ℕ) : ℝ) ≤ ((j + u : ℕ) : ℝ) ^ u / (u.factorial : ℝ) :=
        Nat.choose_le_pow_div u (j + u)
    _ ≤ _ := by
        gcongr
        exact_mod_cast h

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have := Real.exp_one_lt_d9
    norm_num
    linarith
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).mp h

lemma exp_two_le : Real.exp 2 ≤ 16 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

lemma sum_pow_div_factorial_reflect {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    ∑ j ∈ Finset.range (a + 1), x ^ (a - j) / ((a - j).factorial : ℝ) ≤ Real.exp x := by
  have h := Finset.sum_range_reflect (fun u => x ^ u / (u.factorial : ℝ)) (a + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  exact Real.sum_le_exp_of_nonneg hx _

/-! ### The complete bipartite piece -/

/-- The constant of `bip_bound`. -/
noncomputable def K1 (C : ℕ) : ℝ := (2 * Real.exp 1) ^ C * Real.exp 8

lemma K1_pos (C : ℕ) : 0 < K1 C := by
  unfold K1
  positivity

lemma bip_term (C d j u u' : ℕ) (hC : C ≤ d) (ha : j + u ≤ d + C) (hb : j + u' ≤ d + C) :
    ((j + u).choose j : ℝ) * ((j + u').choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j
        * (d : ℝ) ^ d
      ≤ (2 * Real.exp 1) ^ C * (d.factorial : ℝ) * (d : ℝ) ^ ((j + u) + (j + u'))
          * Real.exp ((d : ℝ) - (((j + u : ℕ) : ℝ) + ((j + u' : ℕ) : ℝ)) / 2)
          * ((4 : ℝ) ^ u / (u.factorial : ℝ)) * ((4 : ℝ) ^ u' / (u'.factorial : ℝ)) := by
  have h1 := choose_le d j u (by omega)
  have h2 := choose_le d j u' (by omega)
  have h3 := factorial_mul_pow_self_le hC (j := j) (by omega)
  set s : ℝ := Real.exp (1 / 2) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hexp : Real.exp ((d : ℝ) - j)
      = Real.exp ((d : ℝ) - (((j + u : ℕ) : ℝ) + ((j + u' : ℕ) : ℝ)) / 2) * s ^ u * s ^ u' := by
    rw [hs, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h4 : (2 * s) ^ u ≤ 4 ^ u :=
    pow_le_pow_left₀ (by positivity) (by linarith [exp_half_le_two]) u
  have h5 : (2 * s) ^ u' ≤ 4 ^ u' :=
    pow_le_pow_left₀ (by positivity) (by linarith [exp_half_le_two]) u'
  set X : ℝ := Real.exp ((d : ℝ) - (((j + u : ℕ) : ℝ) + ((j + u' : ℕ) : ℝ)) / 2) with hX
  have hX0 : 0 < X := Real.exp_pos _
  calc ((j + u).choose j : ℝ) * ((j + u').choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j
        * (d : ℝ) ^ d
      = ((j + u).choose j : ℝ) * ((j + u').choose j : ℝ) * ((j.factorial : ℝ) * (d : ℝ) ^ d)
          * (d : ℝ) ^ j := by ring
    _ ≤ ((2 * (d : ℝ)) ^ u / (u.factorial : ℝ)) * ((2 * (d : ℝ)) ^ u' / (u'.factorial : ℝ))
          * ((2 * Real.exp 1) ^ C * (d.factorial : ℝ) * (d : ℝ) ^ j * Real.exp ((d : ℝ) - j))
          * (d : ℝ) ^ j := by gcongr
    _ = (2 * Real.exp 1) ^ C * (d.factorial : ℝ) * (d : ℝ) ^ ((j + u) + (j + u')) * X
          * ((2 * s) ^ u / (u.factorial : ℝ)) * ((2 * s) ^ u' / (u'.factorial : ℝ)) := by
        rw [hexp]
        ring
    _ ≤ _ := by gcongr

/-- The complete bipartite piece at the weight `d`. -/
lemma bip_bound (C d a b : ℕ) (hC : C ≤ d) (ha : a ≤ d + C) (hb : b ≤ d + C) :
    (∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j) * (d : ℝ) ^ d
      ≤ K1 C * (d.factorial : ℝ) * (d : ℝ) ^ (a + b)
          * Real.exp ((d : ℝ) - ((a : ℝ) + (b : ℝ)) / 2) := by
  set A : ℝ := (2 * Real.exp 1) ^ C * (d.factorial : ℝ) * (d : ℝ) ^ (a + b)
    * Real.exp ((d : ℝ) - ((a : ℝ) + (b : ℝ)) / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ j ∈ Finset.range (a + 1),
      (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j * (d : ℝ) ^ d
        ≤ A * Real.exp 4 * ((4 : ℝ) ^ (a - j) / ((a - j).factorial : ℝ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases lt_or_ge b j with hbj | hbj
    · rw [Nat.choose_eq_zero_of_lt hbj]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      positivity
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ a by omega)
      obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le hbj
      have h := bip_term C d j u u' hC ha hb
      have h4 : (4 : ℝ) ^ u' / (u'.factorial : ℝ) ≤ Real.exp 4 :=
        Real.pow_div_factorial_le_exp 4 (by norm_num) u'
      rw [Nat.add_sub_cancel_left]
      refine h.trans ?_
      rw [← hA]
      calc A * ((4 : ℝ) ^ u / (u.factorial : ℝ)) * ((4 : ℝ) ^ u' / (u'.factorial : ℝ))
          ≤ A * ((4 : ℝ) ^ u / (u.factorial : ℝ)) * Real.exp 4 := by gcongr
        _ = _ := by ring
  calc (∑ j ∈ Finset.range (a + 1),
        (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j) * (d : ℝ) ^ d
      = ∑ j ∈ Finset.range (a + 1),
          (a.choose j : ℝ) * (b.choose j : ℝ) * (j.factorial : ℝ) * (d : ℝ) ^ j * (d : ℝ) ^ d :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.range (a + 1),
          A * Real.exp 4 * ((4 : ℝ) ^ (a - j) / ((a - j).factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = A * Real.exp 4
          * ∑ j ∈ Finset.range (a + 1), (4 : ℝ) ^ (a - j) / ((a - j).factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ A * Real.exp 4 * Real.exp 4 := by
        gcongr
        exact sum_pow_div_factorial_reflect (by norm_num) a
    _ = _ := by
        rw [hA, K1, show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
        ring

/-! ### The clique piece -/

/-- The constant of `clique_bound`. -/
noncomputable def K2 (C : ℕ) : ℝ := (2 * Real.exp 1) ^ (2 * C) * Real.exp 8 ^ 4

lemma K2_pos (C : ℕ) : 0 < K2 C := by
  unfold K2
  positivity

/-- Termwise bounds for fourth powers pass to the sums. -/
lemma sum_pow_four_le {ι : Type*} (s : Finset ι) (t σ : ι → ℝ) {P Q : ℝ} (hP : 0 < P)
    (hQ : 0 ≤ Q) (ht : ∀ j ∈ s, 0 ≤ t j) (hσ : ∀ j ∈ s, 0 ≤ σ j)
    (h : ∀ j ∈ s, t j ^ 4 * P ≤ Q * σ j ^ 4) :
    (∑ j ∈ s, t j) ^ 4 * P ≤ Q * (∑ j ∈ s, σ j) ^ 4 := by
  set ρ : ℝ := Real.sqrt (Real.sqrt (Q / P)) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ4 : ρ ^ 4 = Q / P := by
    have h1 : ρ ^ 2 = Real.sqrt (Q / P) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (Q / P) ^ 2 = Q / P := Real.sq_sqrt (div_nonneg hQ hP.le)
    calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ = Q / P := by rw [h1, h2]
  have h1 : ∀ j ∈ s, t j ≤ ρ * σ j := by
    intro j hj
    have h2 : t j ^ 4 ≤ (ρ * σ j) ^ 4 := by
      rw [mul_pow, hρ4, div_mul_eq_mul_div, le_div_iff₀ hP]
      exact h j hj
    exact (pow_le_pow_iff_left₀ (ht j hj) (mul_nonneg hρ0 (hσ j hj)) (by norm_num)).mp h2
  have h2 : ∑ j ∈ s, t j ≤ ρ * ∑ j ∈ s, σ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h1
  have h3 : (∑ j ∈ s, t j) ^ 4 ≤ (ρ * ∑ j ∈ s, σ j) ^ 4 :=
    pow_le_pow_left₀ (Finset.sum_nonneg ht) h2 4
  rw [mul_pow, hρ4, div_mul_eq_mul_div, le_div_iff₀ hP] at h3
  exact h3

lemma clique_term (C d j v : ℕ) (hC : C ≤ d) (ha : 2 * j + v ≤ d + C) :
    (((2 * j + v).choose (2 * j) : ℝ) * (df j : ℝ) * (d : ℝ) ^ j) ^ 4
        * ((((2 * j + v : ℕ) : ℝ) + 1) * (d : ℝ) ^ (2 * d))
      ≤ ((2 * Real.exp 1) ^ (2 * C) * (d.factorial : ℝ) ^ 2 * (d : ℝ) ^ (4 * (2 * j + v))
            * Real.exp (2 * (d : ℝ) - 2 * ((2 * j + v : ℕ) : ℝ)))
          * ((8 : ℝ) ^ v / (v.factorial : ℝ)) ^ 4 := by
  have h1 := choose_le d (2 * j) v (by omega)
  have h2 : (df j : ℝ) ^ 4 * (2 * (j : ℝ) + 1) ≤ ((2 * j).factorial : ℝ) ^ 2 := by
    exact_mod_cast df_pow_four_le j
  have h3 := factorial_mul_pow_self_le hC (j := 2 * j) (by omega)
  have h4 : (((2 * j + v : ℕ) : ℝ) + 1) ≤ (2 * (j : ℝ) + 1) * ((v : ℝ) + 1) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) v]
  have h5 : (v : ℝ) + 1 ≤ 2 ^ v := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := v))
  set c : ℝ := ((2 * j + v).choose (2 * j) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set E : ℝ := Real.exp (2 * (d : ℝ) - 2 * ((2 * j + v : ℕ) : ℝ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hexp : Real.exp ((d : ℝ) - ((2 * j : ℕ) : ℝ)) ^ 2 = E * Real.exp 2 ^ v := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h6 : Real.exp 2 ^ v ≤ 16 ^ v := pow_le_pow_left₀ (Real.exp_pos _).le exp_two_le v
  have hdf : 0 ≤ (df j : ℝ) := Nat.cast_nonneg _
  calc (c * (df j : ℝ) * (d : ℝ) ^ j) ^ 4
        * ((((2 * j + v : ℕ) : ℝ) + 1) * (d : ℝ) ^ (2 * d))
      ≤ (c * (df j : ℝ) * (d : ℝ) ^ j) ^ 4
        * (((2 * (j : ℝ) + 1) * ((v : ℝ) + 1)) * (d : ℝ) ^ (2 * d)) := by gcongr
    _ = c ^ 4 * ((df j : ℝ) ^ 4 * (2 * (j : ℝ) + 1)) * ((v : ℝ) + 1) * (d : ℝ) ^ (4 * j)
          * ((d : ℝ) ^ d) ^ 2 := by ring
    _ ≤ c ^ 4 * (((2 * j).factorial : ℝ) ^ 2) * (2 ^ v) * (d : ℝ) ^ (4 * j)
          * ((d : ℝ) ^ d) ^ 2 := by gcongr
    _ = c ^ 4 * ((((2 * j).factorial : ℝ)) * (d : ℝ) ^ d) ^ 2 * (2 ^ v) * (d : ℝ) ^ (4 * j) := by
        ring
    _ ≤ ((2 * (d : ℝ)) ^ v / (v.factorial : ℝ)) ^ 4
          * ((2 * Real.exp 1) ^ C * (d.factorial : ℝ) * (d : ℝ) ^ (2 * j)
              * Real.exp ((d : ℝ) - ((2 * j : ℕ) : ℝ))) ^ 2 * (2 ^ v) * (d : ℝ) ^ (4 * j) := by
        gcongr
    _ = ((2 * Real.exp 1) ^ (2 * C) * (d.factorial : ℝ) ^ 2 * (d : ℝ) ^ (4 * (2 * j + v)) * E)
          * (Real.exp 2 ^ v * ((16 : ℝ) ^ v * 2 ^ v) / (v.factorial : ℝ) ^ 4) := by
        rw [mul_pow _ (Real.exp ((d : ℝ) - ((2 * j : ℕ) : ℝ))) 2, hexp]
        have h16 : ((2 : ℝ) ^ v) ^ 4 = 16 ^ v := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [div_pow, mul_pow 2 (d : ℝ) v, mul_pow ((2 : ℝ) ^ v), h16]
        ring
    _ ≤ ((2 * Real.exp 1) ^ (2 * C) * (d.factorial : ℝ) ^ 2 * (d : ℝ) ^ (4 * (2 * j + v)) * E)
          * ((16 : ℝ) ^ v * ((16 : ℝ) ^ v * 16 ^ v) / (v.factorial : ℝ) ^ 4) := by
        gcongr
        norm_num
    _ = _ := by
        have h8 : ((8 : ℝ) ^ v) ^ 4 = 16 ^ v * (16 ^ v * 16 ^ v) := by
          rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [div_pow, h8]

lemma sum_sigma_le (a : ℕ) :
    ∑ j ∈ Finset.range (a + 1),
        (if 2 * j ≤ a then (8 : ℝ) ^ (a - 2 * j) / ((a - 2 * j).factorial : ℝ) else 0)
      ≤ Real.exp 8 := by
  rw [← Finset.sum_filter]
  have hinj : ∀ j ∈ (Finset.range (a + 1)).filter (fun j => 2 * j ≤ a),
      ∀ j' ∈ (Finset.range (a + 1)).filter (fun j => 2 * j ≤ a),
      a - 2 * j = a - 2 * j' → j = j' := by
    intro j hj j' hj' h
    rw [Finset.mem_filter] at hj hj'
    omega
  rw [← Finset.sum_image (f := fun v => (8 : ℝ) ^ v / (v.factorial : ℝ)) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (a + 1)) ?_
    (fun _ _ _ => by positivity)).trans (Real.sum_le_exp_of_nonneg (by norm_num) _)
  intro v hv
  rw [Finset.mem_image] at hv
  obtain ⟨j, -, rfl⟩ := hv
  rw [Finset.mem_range]
  omega

/-- The clique piece at the weight `d`: the fourth power of the weighted sum, with the factor
`a + 1` of the clique loss. -/
lemma clique_bound (C d a : ℕ) (hC : C ≤ d) (hd : 1 ≤ d) (ha : a ≤ d + C) :
    (∑ j ∈ Finset.range (a + 1), (a.choose (2 * j) : ℝ) * (df j : ℝ) * (d : ℝ) ^ j) ^ 4
        * (((a : ℝ) + 1) * (d : ℝ) ^ (2 * d))
      ≤ K2 C * (d.factorial : ℝ) ^ 2 * (d : ℝ) ^ (4 * a)
          * Real.exp (2 * (d : ℝ) - 2 * (a : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set Q : ℝ := (2 * Real.exp 1) ^ (2 * C) * (d.factorial : ℝ) ^ 2 * (d : ℝ) ^ (4 * a)
    * Real.exp (2 * (d : ℝ) - 2 * (a : ℝ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hmain := sum_pow_four_le (Finset.range (a + 1))
    (fun j => (a.choose (2 * j) : ℝ) * (df j : ℝ) * (d : ℝ) ^ j)
    (fun j => if 2 * j ≤ a then (8 : ℝ) ^ (a - 2 * j) / ((a - 2 * j).factorial : ℝ) else 0)
    (P := ((a : ℝ) + 1) * (d : ℝ) ^ (2 * d)) (Q := Q) (by positivity) hQ0
    (fun j _ => by positivity)
    (fun j _ => by split_ifs <;> positivity) ?_
  · refine hmain.trans ?_
    have h1 := sum_sigma_le a
    have h2 : (∑ j ∈ Finset.range (a + 1),
        (if 2 * j ≤ a then (8 : ℝ) ^ (a - 2 * j) / ((a - 2 * j).factorial : ℝ) else 0)) ^ 4
        ≤ Real.exp 8 ^ 4 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) h1 4
    calc Q * _ ≤ Q * Real.exp 8 ^ 4 := by gcongr
      _ = _ := by rw [hQ, K2]; ring
  · intro j _
    by_cases hj : 2 * j ≤ a
    · simp only [hj, ↓reduceIte]
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_sub_cancel_left]
      exact clique_term C d j v hC ha
    · simp only [hj, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

end Residual

end Fixed

end UpperMatching
