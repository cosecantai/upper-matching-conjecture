import UpperMatching.Interior.Defs
import UpperMatching.OneBlock

/-!
# Lemma 4.4, step 1: logarithmic derivatives count path-injective tree maps

`G` is a graph on a finite vertex set.  A *state* is a vertex `v` together with the list `anc` of
its ancestors (the most recent first).  `tl G n v anc` is the number of maps of plane rooted
trees with `n` edges into `G` that send the root to `v`, preserve adjacency, and in which no
vertex has the same image as one of its ancestors or as a member of `anc`.  It is defined by the
recursion that splits off the first child of the root and its subtree:
`tl (n+1) v anc = ∑_{w ∼ v, w ∉ anc} ∑_{m ≤ n} tl m w (v :: anc) · tl (n-m) v anc`.

* `ser_mul_matchPoly`: the generating series of `(-1)^n tl n v anc` is the ratio
  `F_{G - anc - v} / F_{G - anc}` of matching polynomials (`proof.md`, line 337).
* `logDerivCoeff_matchPoly`: `j [z^j] log F_G = (-1)^{j-1} (1/2) ∑_v tl j v []`.
* `tl_le`: `tl n v anc ≤ catalan n · d^n ≤ (4d)^n` in a graph of maximum degree `d`.
-/

set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace UpperMatching

namespace Tree

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The neighbours of `v`. -/
noncomputable def nbr (v : V) : Finset V := Finset.univ.filter fun w => G.Adj v w

/-- The available children at the state `(v, anc)`: the neighbours of `v` outside `anc`. -/
noncomputable def av (v : V) (anc : List V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ w ∉ anc

/-- The number of path-injective maps of plane rooted trees with `n` edges, rooted at `v`,
avoiding the ancestors `anc`. -/
noncomputable def tl : ℕ → V → List V → ℕ
  | 0, _, _ => 1
  | n + 1, v, anc =>
    ∑ w ∈ av G v anc, ∑ m : Fin (n + 1), tl m w (v :: anc) * tl (n - m) v anc

variable {G}

lemma mem_nbr {v w : V} : w ∈ nbr G v ↔ G.Adj v w := by simp [nbr]

lemma mem_av {v w : V} {anc : List V} : w ∈ av G v anc ↔ G.Adj v w ∧ w ∉ anc := by simp [av]

lemma av_subset_nbr (v : V) (anc : List V) : av G v anc ⊆ nbr G v := fun _ hw =>
  mem_nbr.mpr (mem_av.mp hw).1

lemma av_nil (v : V) : av G v [] = nbr G v := by
  ext w; simp [mem_av, mem_nbr]

@[simp] lemma tl_zero (v : V) (anc : List V) : tl G 0 v anc = 1 := by rw [tl]

lemma tl_succ (n : ℕ) (v : V) (anc : List V) :
    tl G (n + 1) v anc
      = ∑ w ∈ av G v anc, ∑ m ∈ Finset.range (n + 1), tl G m w (v :: anc) * tl G (n - m) v anc := by
  rw [tl]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun m => tl G m w (v :: anc) * tl G (n - m) v anc) (n + 1)

/-! ### The generating series and the ratio of matching polynomials -/

/-- The series `∑_n (-1)^n tl n v anc z^n`. -/
noncomputable def ser (G : SimpleGraph V) (v : V) (anc : List V) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1) ^ n * (tl G n v anc : ℚ)

/-- The recursion of `tl` as an identity of series. -/
lemma ser_mul (v : V) (anc : List V) :
    (1 + PowerSeries.X * ∑ w ∈ av G v anc, ser G w (v :: anc)) * ser G v anc = 1 := by
  rw [add_mul, one_mul, mul_assoc]
  ext n
  rcases n with _ | n
  · simp [ser]
  · rw [map_add, PowerSeries.coeff_succ_X_mul, Finset.sum_mul, map_sum, PowerSeries.coeff_one,
      ite_eq_right fun h => absurd h (Nat.succ_ne_zero n)]
    have h : ∀ w ∈ av G v anc, PowerSeries.coeff n (ser G w (v :: anc) * ser G v anc)
        = (-1) ^ n * ∑ m ∈ Finset.range (n + 1),
            ((tl G m w (v :: anc) * tl G (n - m) v anc : ℕ) : ℚ) := by
      intro w _
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (ser G w (v :: anc)) * PowerSeries.coeff j (ser G v anc)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [ser, PowerSeries.coeff_mk]
      have e : ((-1 : ℚ)) ^ n = (-1) ^ m * (-1) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hm']
      rw [e]
      push_cast
      ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
    simp only [ser, PowerSeries.coeff_mk]
    rw [tl_succ]
    push_cast
    ring

lemma coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ((∑ i ∈ s, f i : ℚ[X]) : PowerSeries ℚ) = ∑ i ∈ s, ((f i : ℚ[X]) : PowerSeries ℚ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

lemma compl_cons (v : V) (anc : List V) :
    ((v :: anc).toFinset)ᶜ = (anc.toFinset)ᶜ.erase v := by
  ext w
  simp

lemma filter_erase_eq_av (v : V) (anc : List V) :
    ((((v :: anc).toFinset)ᶜ).filter (G.Adj v)) = av G v anc := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_compl, List.mem_toFinset, mem_av, List.mem_cons,
    not_or]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun hw => G.loopless.irrefl v (hw ▸ h.1), h.2⟩, h.1⟩⟩

/-- The series of `tl` is the ratio `F_{G - anc - v} / F_{G - anc}` (`proof.md`, line 337). -/
theorem ser_mul_matchPoly (v : V) (anc : List V) (hv : v ∉ anc) :
    ser G v anc * ((matchPoly G (anc.toFinset)ᶜ : ℚ[X]) : PowerSeries ℚ)
      = ((matchPoly G ((v :: anc).toFinset)ᶜ : ℚ[X]) : PowerSeries ℚ) := by
  induction hk : ((anc.toFinset)ᶜ).card using Nat.strong_induction_on generalizing v anc with
  | _ k ih =>
    have hvS : v ∈ (anc.toFinset)ᶜ := by simpa using hv
    have hrec := matchPoly_erase G hvS
    rw [← compl_cons, filter_erase_eq_av] at hrec
    have hlt : (((v :: anc).toFinset)ᶜ).card < k := by
      rw [compl_cons, Finset.card_erase_of_mem hvS, hk]
      have := Finset.card_pos.mpr ⟨v, hvS⟩
      omega
    have hw : ∀ w ∈ av G v anc,
        ((matchPoly G (((v :: anc).toFinset)ᶜ.erase w) : ℚ[X]) : PowerSeries ℚ)
          = ser G w (v :: anc) * ((matchPoly G ((v :: anc).toFinset)ᶜ : ℚ[X]) : PowerSeries ℚ) := by
      intro w hw
      have hw' : w ∉ v :: anc := by
        rw [List.mem_cons, not_or]
        exact ⟨fun h => G.loopless.irrefl v (h ▸ (mem_av.mp hw).1), (mem_av.mp hw).2⟩
      rw [ih _ hlt w (v :: anc) hw' rfl, compl_cons w]
    have hF : ((matchPoly G (anc.toFinset)ᶜ : ℚ[X]) : PowerSeries ℚ)
        = (1 + PowerSeries.X * ∑ w ∈ av G v anc, ser G w (v :: anc))
          * ((matchPoly G ((v :: anc).toFinset)ᶜ : ℚ[X]) : PowerSeries ℚ) := by
      conv_lhs => rw [hrec]
      rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, coe_sum,
        Finset.sum_congr rfl hw, ← Finset.sum_mul]
      ring
    rw [hF, ← mul_assoc, mul_comm (ser G v anc), ser_mul, one_mul]

/-- `∑_v F_{G - v} = |V| F_G - 2 z F_G'`: a matching with `k` edges leaves `|V| - 2k` vertices
free. -/
lemma sum_matchPoly_erase :
    ∑ v : V, matchPoly G (Finset.univ.erase v)
      = C (Fintype.card V : ℚ) * matchPoly G Finset.univ
        - C 2 * (X * derivative (matchPoly G Finset.univ)) := by
  have h := OneBlock.sum_free (G := G)
  have h2 : ∑ v : V, matchPoly G (Finset.univ.erase v)
      = ∑ M ∈ matchFam G Finset.univ, ∑ _w ∈ OneBlock.freeSet M, (X : ℚ[X]) ^ M.card := by
    simp only [matchPoly]
    refine Finset.sum_comm' fun v M => ?_
    rw [mem_matchFam_erase, OneBlock.mem_freeSet, mem_cover]
    simp only [Finset.mem_univ, true_and, not_exists, not_and]
    tauto
  rw [h2, h, ← C_eq_natCast]
  have : (2 : ℚ[X]) = C 2 := rfl
  rw [this]
  ring

/-- The identity of `proof.md`, line 336: `j [z^j] log F_G(z) = (-1)^{j-1} P_j` with
`2 P_j = ∑_v tl j v []` the number of path-injective maps of plane rooted trees with `j`
edges. -/
theorem logDerivCoeff_matchPoly (j : ℕ) (hj : 1 ≤ j) :
    logDerivCoeff (matchPoly G Finset.univ) j
      = -((-1) ^ j * (∑ v : V, (tl G j v [] : ℚ))) / 2 := by
  set F : ℚ[X] := matchPoly G Finset.univ with hF
  have hc : PowerSeries.constantCoeff (F : PowerSeries ℚ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, matchPoly_coeff_zero]
    exact one_ne_zero
  have h0 : ∀ v ∈ (Finset.univ : Finset V), ser G v [] * (F : PowerSeries ℚ)
      = ((matchPoly G (Finset.univ.erase v) : ℚ[X]) : PowerSeries ℚ) := by
    intro v _
    have h := ser_mul_matchPoly (G := G) v [] (by simp)
    rw [compl_cons] at h
    simpa using h
  have h1 : (∑ v : V, ser G v []) * (F : PowerSeries ℚ)
      = PowerSeries.C (Fintype.card V : ℚ) * (F : PowerSeries ℚ)
        - PowerSeries.C 2 * ((X * derivative F : ℚ[X]) : PowerSeries ℚ) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl h0, ← coe_sum, sum_matchPoly_erase,
      Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_C]
  have h2 : ∑ v : V, ser G v [] = PowerSeries.C (Fintype.card V : ℚ)
      - PowerSeries.C 2 * (((X * derivative F : ℚ[X]) : PowerSeries ℚ) * (F : PowerSeries ℚ)⁻¹) := by
    have h : (∑ v : V, ser G v []) * (F : PowerSeries ℚ) * (F : PowerSeries ℚ)⁻¹
        = (PowerSeries.C (Fintype.card V : ℚ) * (F : PowerSeries ℚ)
          - PowerSeries.C 2 * ((X * derivative F : ℚ[X]) : PowerSeries ℚ))
          * (F : PowerSeries ℚ)⁻¹ := by rw [h1]
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one] at h
    rw [h, sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one, mul_assoc]
  have h3 := congrArg (PowerSeries.coeff j) h2
  rw [map_sum, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    ite_eq_right fun h => absurd h (by omega : ¬ j = 0)] at h3
  simp only [ser, PowerSeries.coeff_mk] at h3
  rw [← Finset.mul_sum] at h3
  unfold logDerivCoeff
  linarith

/-! ### The crude bound (`proof.md`, line 341) -/

/-- A convolution of two sequences bounded by `catalan m · d^m`. -/
lemma conv_le {a b : ℕ → ℕ} {d n : ℕ} (ha : ∀ m ≤ n, a m ≤ catalan m * d ^ m)
    (hb : ∀ m ≤ n, b m ≤ catalan m * d ^ m) :
    ∑ m ∈ Finset.range (n + 1), a m * b (n - m) ≤ catalan (n + 1) * d ^ n := by
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i)) (n + 1),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  calc a m * b (n - m) ≤ (catalan m * d ^ m) * (catalan (n - m) * d ^ (n - m)) :=
        Nat.mul_le_mul (ha m hm') (hb (n - m) (Nat.sub_le n m))
    _ = catalan m * catalan (n - m) * d ^ n := by
        have e : d ^ n = d ^ m * d ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hm']
        rw [e]; ring

lemma catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)

lemma card_av_le {d : ℕ} (hd : ∀ v, (nbr G v).card ≤ d) (v : V) (anc : List V) :
    (av G v anc).card ≤ d :=
  (Finset.card_le_card (av_subset_nbr v anc)).trans (hd v)

/-- At most `catalan n` plane trees and at most `d^n` maps per tree with a given root. -/
theorem tl_le {d : ℕ} (hd : ∀ v, (nbr G v).card ≤ d) (n : ℕ) :
    ∀ (v : V) (anc : List V), tl G n v anc ≤ catalan n * d ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v anc
    rcases n with _ | n
    · simp
    · rw [tl_succ]
      calc ∑ w ∈ av G v anc, ∑ m ∈ Finset.range (n + 1), tl G m w (v :: anc) * tl G (n - m) v anc
          ≤ ∑ _w ∈ av G v anc, catalan (n + 1) * d ^ n :=
            Finset.sum_le_sum fun w _ => conv_le
              (fun m hm => ih m (Nat.lt_succ_of_le hm) w (v :: anc))
              (fun m hm => ih m (Nat.lt_succ_of_le hm) v anc)
        _ = (av G v anc).card * (catalan (n + 1) * d ^ n) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d * (catalan (n + 1) * d ^ n) := Nat.mul_le_mul_right _ (card_av_le hd v anc)
        _ = catalan (n + 1) * d ^ (n + 1) := by ring

lemma tl_le_four_pow {d : ℕ} (hd : ∀ v, (nbr G v).card ≤ d) (n : ℕ) (v : V) (anc : List V) :
    tl G n v anc ≤ 4 ^ n * d ^ n :=
  (tl_le hd n v anc).trans (Nat.mul_le_mul_right _ (catalan_le_four_pow n))

end Tree

end UpperMatching
