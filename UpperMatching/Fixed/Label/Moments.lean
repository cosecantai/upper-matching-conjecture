import UpperMatching.Fixed.Reveal

/-!
# Section 6.3 (Lemma 6.4): moments of independent retention indicators

Tools for the proof of `RevealLabelBound` (`proof.md` 690–727).  Everything is about the
expectation `bernE p F` of a function `F` of the random set `R` of retained rows (each row is
retained independently with probability `p`).

* `bernE_split`: integrate out the membership of one row.
* `Indep w G`: `G` does not depend on the membership of `w`; `bernE_indep_fun`.
* `xi p R h = 1_{h ∈ R} - p`, the centred indicator, and its moments.
* `lin p c S R = ∑_{h ∈ S} c_h ξ_h`: mean, second moment, fourth moment bound.
* `quad p c S R = ∑_{i, h ∈ S} c_{ih} ξ_i ξ_h` with zero diagonal: second moment bound.
* Cauchy–Schwarz for `bernE`, and `𝔼|X| ≥ α 𝔼X² - (4α³/27) 𝔼X⁴`.
-/

set_option linter.unusedSectionVars false

open Finset

open scoped Classical

namespace UpperMatching

namespace Fixed

namespace Label

section Moments

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Integrating out one row -/

lemma sum_univ_split (w : W) (Φ : Finset W → ℝ) :
    ∑ R : Finset W, Φ R
      = ∑ R ∈ ((Finset.univ : Finset W).erase w).powerset, (Φ R + Φ (insert w R)) := by
  have h : (Finset.univ : Finset (Finset W))
      = (insert w ((Finset.univ : Finset W).erase w)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ w), Finset.powerset_univ]
  rw [h, Finset.sum_powerset_insert (Finset.notMem_erase w _), Finset.sum_add_distrib]

/-- The expectation over `R` is the expectation of the average over the membership of `w`. -/
lemma bernE_split (p : ℝ) (w : W) (F : Finset W → ℝ) :
    bernE p F = bernE p (fun R => p * F (insert w R) + (1 - p) * F (R.erase w)) := by
  rw [Reveal.bernE_eq_sum, Reveal.bernE_eq_sum, sum_univ_split w, sum_univ_split w]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hw : w ∉ R := fun h => Finset.notMem_erase w _ (Finset.mem_powerset.1 hR h)
  have hc : R.card + 1 ≤ Fintype.card W := by
    rw [← Finset.card_insert_of_notMem hw]
    exact Finset.card_le_univ _
  have e1 : Fintype.card W - R.card = (Fintype.card W - (R.card + 1)) + 1 := by omega
  rw [Finset.card_insert_of_notMem hw, e1, pow_succ, pow_succ, Finset.insert_idem,
    Finset.erase_insert hw, Finset.erase_eq_of_notMem hw]
  ring

/-- `G` does not depend on whether `w` is retained. -/
def Indep (w : W) (G : Finset W → ℝ) : Prop := ∀ R, G (insert w R) = G (R.erase w)

lemma indep_const (w : W) (c : ℝ) : Indep w (fun _ : Finset W => c) := fun _ => rfl

lemma Indep.mul {w : W} {G G' : Finset W → ℝ} (h : Indep w G) (h' : Indep w G') :
    Indep w (fun R => G R * G' R) := fun R => by
  show G (insert w R) * G' (insert w R) = G (R.erase w) * G' (R.erase w)
  rw [h R, h' R]

lemma Indep.pow {w : W} {G : Finset W → ℝ} (h : Indep w G) (k : ℕ) :
    Indep w (fun R => G R ^ k) := fun R => by
  show G (insert w R) ^ k = G (R.erase w) ^ k
  rw [h R]

lemma bernE_indep (p : ℝ) (w : W) {G : Finset W → ℝ} (hG : Indep w G) (y1 y0 : ℝ) :
    bernE p (fun R => G R * (if w ∈ R then y1 else y0))
      = bernE p G * (p * y1 + (1 - p) * y0) := by
  rw [bernE_split p w, bernE_split p w G]
  have h1 : (fun R : Finset W => p * (G (insert w R) * (if w ∈ insert w R then y1 else y0))
        + (1 - p) * (G (R.erase w) * (if w ∈ R.erase w then y1 else y0)))
      = fun R => (p * y1 + (1 - p) * y0) * G (R.erase w) := by
    funext R
    simp only [Finset.mem_insert_self, Finset.notMem_erase, ite_true, ite_false, hG R]
    ring
  have h2 : (fun R : Finset W => p * G (insert w R) + (1 - p) * G (R.erase w))
      = fun R => G (R.erase w) := by
    funext R
    rw [hG R]
    ring
  rw [h1, h2, bernE_const_mul]
  ring

/-! ### Centred indicators -/

/-- `ξ_h = 1_{h ∈ R} - p`. -/
noncomputable def xi (p : ℝ) (R : Finset W) (h : W) : ℝ := (if h ∈ R then 1 else 0) - p

lemma xi_eq (p : ℝ) (R : Finset W) (h : W) : xi p R h = if h ∈ R then 1 - p else -p := by
  unfold xi
  split_ifs <;> ring

lemma abs_xi_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset W) (h : W) :
    |xi p R h| ≤ 1 := by
  rw [xi_eq]
  split_ifs
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

lemma xi_insert_of_ne (p : ℝ) {w h : W} (hne : h ≠ w) (R : Finset W) :
    xi p (insert w R) h = xi p (R.erase w) h := by
  unfold xi
  simp [Finset.mem_insert, Finset.mem_erase, hne]

lemma indep_xi (p : ℝ) {w h : W} (hne : h ≠ w) : Indep w (fun R => xi p R h) :=
  fun R => xi_insert_of_ne p hne R

lemma bernE_indep_fun (p : ℝ) (w : W) {G : Finset W → ℝ} (hG : Indep w G) (ψ : ℝ → ℝ) :
    bernE p (fun R => G R * ψ (xi p R w))
      = bernE p G * (p * ψ (1 - p) + (1 - p) * ψ (-p)) := by
  rw [← bernE_indep p w hG]
  congr 1
  funext R
  rw [xi_eq]
  split_ifs <;> rfl

lemma bernE_mul_xi (p : ℝ) (w : W) {G : Finset W → ℝ} (hG : Indep w G) :
    bernE p (fun R => G R * xi p R w) = 0 := by
  rw [bernE_indep_fun p w hG (fun x => x)]
  ring

lemma bernE_mul_xi_sq (p : ℝ) (w : W) {G : Finset W → ℝ} (hG : Indep w G) :
    bernE p (fun R => G R * xi p R w ^ 2) = p * (1 - p) * bernE p G := by
  rw [bernE_indep_fun p w hG (fun x => x ^ 2)]
  ring

lemma bernE_mul_xi_cube (p : ℝ) (w : W) {G : Finset W → ℝ} (hG : Indep w G) :
    bernE p (fun R => G R * xi p R w ^ 3)
      = (p * (1 - p) ^ 3 + (1 - p) * (-p) ^ 3) * bernE p G := by
  rw [bernE_indep_fun p w hG (fun x => x ^ 3)]
  ring

lemma bernE_mul_xi_four (p : ℝ) (w : W) {G : Finset W → ℝ} (hG : Indep w G) :
    bernE p (fun R => G R * xi p R w ^ 4)
      = (p * (1 - p) ^ 4 + (1 - p) * p ^ 4) * bernE p G := by
  rw [bernE_indep_fun p w hG (fun x => x ^ 4)]
  ring

lemma bernE_xi (p : ℝ) (w : W) : bernE p (fun R => xi p R w) = 0 := by
  have h := bernE_mul_xi p w (indep_const w 1)
  simpa using h

lemma bernE_xi_sq (p : ℝ) (w : W) : bernE p (fun R => xi p R w ^ 2) = p * (1 - p) := by
  have h := bernE_mul_xi_sq p w (indep_const w 1)
  simpa [bernE_const] using h

lemma bernE_xi_four (p : ℝ) (w : W) :
    bernE p (fun R => xi p R w ^ 4) = p * (1 - p) ^ 4 + (1 - p) * p ^ 4 := by
  have h := bernE_mul_xi_four p w (indep_const w 1)
  simpa [bernE_const] using h

/-- The retention indicator. -/
noncomputable def eta (R : Finset W) (h : W) : ℝ := if h ∈ R then 1 else 0

lemma eta_eq (p : ℝ) (R : Finset W) (h : W) : eta R h = xi p R h + p := by
  unfold eta xi
  ring

lemma eta_nonneg (R : Finset W) (h : W) : 0 ≤ eta R h := by
  unfold eta
  split_ifs <;> norm_num

lemma eta_le_one (R : Finset W) (h : W) : eta R h ≤ 1 := by
  unfold eta
  split_ifs <;> norm_num

lemma bernE_eta (p : ℝ) (w : W) : bernE p (fun R => eta R w) = p := by
  have h := bernE_indep p w (indep_const w 1) 1 0
  simp only [one_mul, bernE_const, mul_one, mul_zero, add_zero] at h
  exact h

lemma bernE_eta_mul_eta (p : ℝ) {i h : W} (hne : i ≠ h) :
    bernE p (fun R => eta R i * eta R h) = p * p := by
  have hI : Indep h (fun R : Finset W => eta R i) := fun R => by
    unfold eta
    simp [Finset.mem_insert, Finset.mem_erase, hne]
  have h1 := bernE_indep p h hI 1 0
  simp only [mul_one, mul_zero, add_zero] at h1
  rw [bernE_eta] at h1
  exact h1

/-! ### Linear forms -/

/-- `∑_{h ∈ S} c_h ξ_h`. -/
noncomputable def lin (p : ℝ) (c : W → ℝ) (S : Finset W) (R : Finset W) : ℝ :=
  ∑ h ∈ S, c h * xi p R h

lemma lin_insert (p : ℝ) (c : W → ℝ) {S : Finset W} {w : W} (hw : w ∉ S) (R : Finset W) :
    lin p c (insert w S) R = c w * xi p R w + lin p c S R := by
  unfold lin
  rw [Finset.sum_insert hw]

lemma indep_lin (p : ℝ) (c : W → ℝ) {S : Finset W} {w : W} (hw : w ∉ S) :
    Indep w (lin p c S) := fun R => by
  unfold lin
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [xi_insert_of_ne p (by rintro rfl; exact hw hh) R]

lemma abs_lin_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : W → ℝ) (S R : Finset W) :
    |lin p c S R| ≤ ∑ h ∈ S, |c h| := by
  unfold lin
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_xi_le hp0 hp1 R h)

lemma bernE_lin (p : ℝ) (c : W → ℝ) (S : Finset W) : bernE p (lin p c S) = 0 := by
  unfold lin
  rw [Reveal.bernE_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [bernE_const_mul, bernE_xi, mul_zero]

lemma bernE_lin_sq (p : ℝ) (c : W → ℝ) (S : Finset W) :
    bernE p (fun R => lin p c S R ^ 2) = p * (1 - p) * ∑ h ∈ S, c h ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [lin, bernE_const]
  | insert w S hw ih =>
    have h1 : (fun R => lin p c (insert w S) R ^ 2)
        = fun R => c w ^ 2 * xi p R w ^ 2
            + (2 * c w * (lin p c S R * xi p R w) + lin p c S R ^ 2) := by
      funext R
      rw [lin_insert p c hw]
      ring
    rw [h1, bernE_add, bernE_add, bernE_const_mul, bernE_const_mul, bernE_xi_sq,
      bernE_mul_xi p w (indep_lin p c hw), ih, Finset.sum_insert hw]
    ring

lemma bernE_lin_four_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : W → ℝ) (S : Finset W) :
    bernE p (fun R => lin p c S R ^ 4)
      ≤ 3 * (p * (1 - p) * ∑ h ∈ S, c h ^ 2) ^ 2 + p * (1 - p) * ∑ h ∈ S, c h ^ 4 := by
  induction S using Finset.induction_on with
  | empty => simp [lin, bernE_const]
  | insert w S hw ih =>
    have hL := indep_lin p c hw
    have h1 : (fun R => lin p c (insert w S) R ^ 4)
        = fun R => c w ^ 4 * xi p R w ^ 4
            + (4 * c w ^ 3 * (lin p c S R * xi p R w ^ 3)
              + (6 * c w ^ 2 * (lin p c S R ^ 2 * xi p R w ^ 2)
                + (4 * c w * (lin p c S R ^ 3 * xi p R w) + lin p c S R ^ 4))) := by
      funext R
      rw [lin_insert p c hw]
      ring
    rw [h1, bernE_add, bernE_add, bernE_add, bernE_add, bernE_const_mul, bernE_const_mul,
      bernE_const_mul, bernE_const_mul, bernE_xi_four,
      bernE_mul_xi_cube p w hL, bernE_mul_xi_sq p w (hL.pow 2), bernE_mul_xi p w (hL.pow 3),
      bernE_lin, bernE_lin_sq, Finset.sum_insert hw, Finset.sum_insert hw]
    have hA : 0 ≤ ∑ h ∈ S, c h ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
    have hv : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    have hm : p * (1 - p) ^ 4 + (1 - p) * p ^ 4 ≤ p * (1 - p) := by
      have e : p * (1 - p) - (p * (1 - p) ^ 4 + (1 - p) * p ^ 4)
          = p * (1 - p) * (3 * (p * (1 - p))) := by ring
      nlinarith [mul_nonneg hv hv]
    have hc4 : 0 ≤ c w ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm hc4, mul_nonneg (mul_nonneg hv hv) hc4]

/-! ### Quadratic forms with zero diagonal -/

/-- `∑_{i, h ∈ S} c_{ih} ξ_i ξ_h`. -/
noncomputable def quad (p : ℝ) (c : W → W → ℝ) (S : Finset W) (R : Finset W) : ℝ :=
  ∑ i ∈ S, ∑ h ∈ S, c i h * (xi p R i * xi p R h)

lemma quad_insert (p : ℝ) (c : W → W → ℝ) {S : Finset W} {w : W} (hw : w ∉ S)
    (hc : c w w = 0) (R : Finset W) :
    quad p c (insert w S) R
      = quad p c S R + lin p (fun h => c w h + c h w) S R * xi p R w := by
  unfold quad lin
  rw [Finset.sum_insert hw, Finset.sum_insert hw, hc, zero_mul, zero_add]
  have h1 : ∀ i ∈ S, ∑ h ∈ insert w S, c i h * (xi p R i * xi p R h)
      = c i w * (xi p R i * xi p R w) + ∑ h ∈ S, c i h * (xi p R i * xi p R h) :=
    fun i _ => Finset.sum_insert hw
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_mul]
  have h2 : ∑ h ∈ S, (c w h + c h w) * xi p R h * xi p R w
      = ∑ h ∈ S, (c w h * (xi p R w * xi p R h) + c h w * (xi p R h * xi p R w)) :=
    Finset.sum_congr rfl fun h _ => by ring
  rw [h2, Finset.sum_add_distrib]
  ring

lemma indep_quad (p : ℝ) (c : W → W → ℝ) {S : Finset W} {w : W} (hw : w ∉ S) :
    Indep w (quad p c S) := fun R => by
  unfold quad
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun h hh => ?_
  rw [xi_insert_of_ne p (by rintro rfl; exact hw hi) R,
    xi_insert_of_ne p (by rintro rfl; exact hw hh) R]

lemma bernE_quad_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : W → W → ℝ)
    (hc : ∀ i, c i i = 0) (S : Finset W) :
    bernE p (fun R => quad p c S R ^ 2)
      ≤ 2 * (p * (1 - p)) ^ 2 * ∑ i ∈ S, ∑ h ∈ S, c i h ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [quad, bernE_const]
  | insert w S hw ih =>
    have hQ := indep_quad p c hw
    have hL := indep_lin p (fun h => c w h + c h w) hw
    have h1 : (fun R => quad p c (insert w S) R ^ 2)
        = fun R => quad p c S R ^ 2
            + (2 * ((quad p c S R * lin p (fun h => c w h + c h w) S R) * xi p R w)
              + lin p (fun h => c w h + c h w) S R ^ 2 * xi p R w ^ 2) := by
      funext R
      rw [quad_insert p c hw (hc w)]
      ring
    rw [h1, bernE_add, bernE_add, bernE_const_mul, bernE_mul_xi p w (hQ.mul hL),
      bernE_mul_xi_sq p w (hL.pow 2), bernE_lin_sq]
    have hv : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    have h2 : ∑ i ∈ insert w S, ∑ h ∈ insert w S, c i h ^ 2
        = (∑ h ∈ S, c w h ^ 2 + ∑ i ∈ S, c i w ^ 2) + ∑ i ∈ S, ∑ h ∈ S, c i h ^ 2 := by
      rw [Finset.sum_insert hw, Finset.sum_insert hw, hc w]
      have h3 : ∀ i ∈ S, ∑ h ∈ insert w S, c i h ^ 2 = c i w ^ 2 + ∑ h ∈ S, c i h ^ 2 :=
        fun i _ => Finset.sum_insert hw
      rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib]
      ring
    have h4 : ∑ h ∈ S, (c w h + c h w) ^ 2
        ≤ 2 * (∑ h ∈ S, c w h ^ 2 + ∑ i ∈ S, c i w ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      nlinarith [sq_nonneg (c w h - c h w)]
    rw [h2]
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hv hv)
    nlinarith

/-! ### Inequalities for expectations -/

lemma bernE_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {F : Finset W → ℝ} (h : ∀ R, 0 ≤ F R) :
    0 ≤ bernE p F := by
  have := bernE_mono hp0 hp1 (F := fun _ => 0) (F' := F) h
  rwa [bernE_const] at this

lemma bernE_neg (p : ℝ) (F : Finset W → ℝ) : bernE p (fun R => -F R) = -bernE p F := by
  have h := bernE_const_mul p (-1) F
  simpa using h

lemma abs_bernE_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset W → ℝ) :
    |bernE p F| ≤ bernE p (fun R => |F R|) := by
  rw [abs_le]
  constructor
  · rw [← bernE_neg]
    exact bernE_mono hp0 hp1 fun R => neg_abs_le _
  · exact bernE_mono hp0 hp1 fun R => le_abs_self _

/-- Cauchy–Schwarz. -/
lemma bernE_mul_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F G : Finset W → ℝ) :
    bernE p (fun R => F R * G R) ^ 2
      ≤ bernE p (fun R => F R ^ 2) * bernE p (fun R => G R ^ 2) := by
  rw [Reveal.bernE_eq_sum, Reveal.bernE_eq_sum, Reveal.bernE_eq_sum]
  have hw : ∀ R : Finset W, 0 ≤ p ^ R.card * (1 - p) ^ (Fintype.card W - R.card) :=
    fun R => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun R _ => mul_nonneg (hw R) (sq_nonneg _))
    (fun R _ => mul_nonneg (hw R) (sq_nonneg _)) (fun R _ => le_of_eq ?_)
  ring

lemma bernE_abs_mul_le_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F G : Finset W → ℝ) :
    bernE p (fun R => |F R| * |G R|)
      ≤ Real.sqrt (bernE p (fun R => F R ^ 2) * bernE p (fun R => G R ^ 2)) := by
  have h := bernE_mul_sq_le hp0 hp1 (fun R => |F R|) (fun R => |G R|)
  simp only [sq_abs] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

lemma bernE_abs_le_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset W → ℝ) :
    bernE p (fun R => |F R|) ≤ Real.sqrt (bernE p (fun R => F R ^ 2)) := by
  have h := bernE_mul_sq_le hp0 hp1 (fun R => |F R|) (fun _ => 1)
  simp only [sq_abs, mul_one, one_pow, bernE_const] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- `|x| ≥ α x² - (4 α³ / 27) x⁴` for `α ≥ 0`. -/
lemma abs_ge_sq_sub_four {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    α * x ^ 2 - 4 * α ^ 3 / 27 * x ^ 4 ≤ |x| := by
  have hu : 0 ≤ |x| := abs_nonneg x
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : x ^ 4 = |x| ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h2]
    ring
  rw [h2, h4]
  set u := |x|
  have e : u - (α * u ^ 2 - 4 * α ^ 3 / 27 * u ^ 4)
      = u * (4 / 27 * (α * u - 3 / 2) ^ 2 * (α * u + 3)) := by ring
  have h3 : 0 ≤ u * (4 / 27 * (α * u - 3 / 2) ^ 2 * (α * u + 3)) := by positivity
  linarith

/-- A lower bound for the first absolute moment from the second and fourth moments. -/
lemma bernE_abs_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset W → ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    α * bernE p (fun R => F R ^ 2) - 4 * α ^ 3 / 27 * bernE p (fun R => F R ^ 4)
      ≤ bernE p (fun R => |F R|) := by
  rw [← bernE_const_mul, ← bernE_const_mul, ← Reveal.bernE_sub]
  exact bernE_mono hp0 hp1 fun R => abs_ge_sq_sub_four hα (F R)

/-- If `𝔼X⁴ ≤ 4 (𝔼X²)²` then `𝔼|X| ≥ √(𝔼X²) / 2`. -/
lemma bernE_abs_ge_half_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset W → ℝ)
    {m : ℝ} (hm : 0 < m) (h2 : bernE p (fun R => F R ^ 2) = m)
    (h4 : bernE p (fun R => F R ^ 4) ≤ 4 * m ^ 2) :
    Real.sqrt m / 2 ≤ bernE p (fun R => |F R|) := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hss : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hα : 0 ≤ 3 / (4 * Real.sqrt m) := by positivity
  have h := bernE_abs_ge hp0 hp1 F hα
  rw [h2] at h
  refine le_trans ?_ h
  have h5 : 4 * (3 / (4 * Real.sqrt m)) ^ 3 / 27 * bernE p (fun R => F R ^ 4)
      ≤ 4 * (3 / (4 * Real.sqrt m)) ^ 3 / 27 * (4 * m ^ 2) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have e1 : 3 / (4 * Real.sqrt m) * m = 3 / 4 * Real.sqrt m := by
    field_simp
    nlinarith
  have e2 : 4 * (3 / (4 * Real.sqrt m)) ^ 3 / 27 * (4 * m ^ 2) = 1 / 4 * Real.sqrt m := by
    have : m ^ 2 = Real.sqrt m ^ 4 := by
      have e3 : m ^ 2 = (Real.sqrt m ^ 2) ^ 2 := by rw [hss]
      rw [e3]
      ring
    rw [this]
    field_simp
    ring
  linarith

/-- Markov's inequality with fourth moments. -/
lemma bernE_indicator_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset W → ℝ)
    (bad : Finset W → Prop) {t : ℝ} (ht : 0 < t) (h : ∀ R, bad R → t ≤ |F R|) :
    bernE p (fun R => if bad R then 1 else 0) ≤ bernE p (fun R => F R ^ 4) / t ^ 4 := by
  rw [div_eq_inv_mul, ← bernE_const_mul]
  refine bernE_mono hp0 hp1 fun R => ?_
  split_ifs with hb
  · have h1 := h R hb
    have h2 : t ^ 4 ≤ F R ^ 4 := by
      have : t ^ 4 ≤ |F R| ^ 4 := pow_le_pow_left₀ ht.le h1 4
      have e : |F R| ^ 4 = F R ^ 4 := by
        rw [show |F R| ^ 4 = (|F R| ^ 2) ^ 2 by ring, sq_abs]
        ring
      rwa [e] at this
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · positivity

end Moments

end Label

end Fixed

end UpperMatching
