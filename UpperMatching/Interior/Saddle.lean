import UpperMatching.Interior.Statements
import UpperMatching.Interior.Bernoulli

/-!
# Section 4.1 and Lemma 4.2: the saddle and the bound (C.3)

Proofs of four propositions of `Interior/Statements.lean`, from the Bernoulli representation of
`Interior/Bernoulli.lean`:

* `saddleExists : SaddleExists` (`proof.md`, lines 273 and 299): the mean size of the benchmark
  is continuous on `[0, ∞)`, is `0` at `0` and tends to `N` at infinity;
* `saddleUnique : SaddleUnique` (`proof.md`, line 299): for `N > 0` the mean size of the
  benchmark is strictly increasing;
* `charFnBound : CharFnBound`, equation (C.3) (`proof.md`, lines 301–304);
* `saddleVariance_of : BlockScale → SaddleVariance` (`proof.md`, lines 290 and 299).
-/

open Polynomial Finset Filter

open scoped Classical Real Topology

namespace UpperMatching

open _root_.UpperMatching.Bernoulli

/-- Existence of the saddle (`proof.md`, lines 273 and 299). -/
theorem saddleExists : SaddleExists := by
  intro Γ k hk hkN
  have hF := posFactored_FH Γ
  have hlt : (k : ℝ) < (Γ.N : ℝ) := by exact_mod_cast hkN
  obtain ⟨x₁, hx₁0, hx₁⟩ : ∃ x₁ : ℝ, 0 ≤ x₁ ∧ (k : ℝ) < pmean Γ.FH x₁ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      (hF.tendsto_pmean_atTop.eventually (lt_mem_nhds hlt))).exists
  have hmem : (k : ℝ) ∈ Set.Icc (pmean Γ.FH 0) (pmean Γ.FH x₁) :=
    ⟨by rw [pmean_zero_right]; exact Nat.cast_nonneg k, hx₁.le⟩
  obtain ⟨x, hx, hxk⟩ := intermediate_value_Icc hx₁0
    (hF.factored.continuousOn_pmean.mono Set.Icc_subset_Ici_self) hmem
  have hxk : pmean Γ.FH x = k := hxk
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxk⟩
  rintro rfl
  rw [pmean_zero_right] at hxk
  have : k = 0 := by exact_mod_cast hxk.symm
  omega

/-- Uniqueness of the saddle (`proof.md`, line 299). -/
theorem saddleUnique : SaddleUnique := by
  intro Γ k x x' hN hs hs'
  refine ((posFactored_FH Γ).strictMonoOn_pmean hN).injOn (Set.mem_Ici.mpr hs.1.le)
    (Set.mem_Ici.mpr hs'.1.le) ?_
  show pmean Γ.FH x = pmean Γ.FH x'
  rw [hs.2, hs'.2]

/-- Equation (C.3) (`proof.md`, lines 301–304). -/
theorem charFnBound : CharFnBound := fun Γ _ t hx =>
  ⟨(factored_FG Γ).norm_pchar_le hx.le t, (factored_FH Γ).norm_pchar_le hx.le t⟩

/-- Lemma 4.2, the variance at the saddle (`proof.md`, lines 290 and 299), from the block
scale (C.2). -/
theorem saddleVariance_of (hbs : BlockScale) : SaddleVariance := by
  intro Γ k x hs
  obtain ⟨hx, hk⟩ := hs
  obtain ⟨-, h2, h3⟩ := hbs Γ.d x hx
  have hq : (Γ.r : ℝ) * pmean (blockR Γ.d) x = k := by rw [← pmean_FH Γ hx.le, hk]
  have hV := pvar_FH Γ hx.le
  have hr0 : (0 : ℝ) ≤ Γ.r := Nat.cast_nonneg _
  have hkN : (k : ℝ) ≤ Γ.N := by
    rw [← hk]
    exact (factored_FH Γ).pmean_le hx.le
  have hkN' : k ≤ Γ.N := by exact_mod_cast hkN
  have hm : Γ.mIn k
      = Γ.r * min ((Γ.d : ℝ) - pmean (blockR Γ.d) x) (pmean (blockR Γ.d) x) := by
    rw [Inst.mIn, Nat.cast_min, Nat.cast_sub hkN', mul_min_of_nonneg _ _ hr0, mul_sub, hq,
      min_comm]
    simp only [Inst.N, Nat.cast_mul]
    rw [mul_comm]
  rw [hV, hm]
  refine ⟨?_, mul_le_mul_of_nonneg_left h3 hr0⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h2 hr0

end UpperMatching
