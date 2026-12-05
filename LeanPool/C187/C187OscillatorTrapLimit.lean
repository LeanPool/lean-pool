/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HilbertFormGraph
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Monotone cutoff recovery of the literal oscillator domain. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C187.PassB

private theorem lintegral_trap_eq_iSup_cutoffs {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V : X → ℝ} (hV : Measurable V) {f : X → ℝ}
    (hf : AEMeasurable f μ) :
    (∫⁻ x, ENNReal.ofReal (V x * (f x) ^ 2) ∂μ) =
      ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (V x) n * (f x) ^ 2) ∂μ := by
  let F (n : ℕ) (x : X) := ENNReal.ofReal (min (V x) n * (f x) ^ 2)
  have hFm (n : ℕ) : AEMeasurable (F n) μ :=
    (((hV.min measurable_const).aemeasurable).mul (hf.pow_const 2)).ennreal_ofReal
  have hFmono : Monotone F := by
    intro n m hnm x
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hnm)) (sq_nonneg _))
  rw [← lintegral_iSup' hFm (ae_of_all μ (fun x n m hnm => hFmono hnm x))]
  apply lintegral_congr
  intro x
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · obtain ⟨n, hn⟩ := exists_nat_ge (V x)
    exact le_iSup_of_le n (by
      change ENNReal.ofReal (V x * f x ^ 2) ≤ ENNReal.ofReal (min (V x) n * f x ^ 2)
      rw [min_eq_left hn])
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))

attribute [local irreducible] oscillatorWeight in
/-- Uniform control of the cut harmonic trap quadratic integrals restores the
exact physical harmonic form domain for a state in the zero-trap graph. -/
theorem oscillatorFormDomain_of_bounded_trap_cutoffs {N M : ℕ} {ωx ωy : ℝ}
    (u : oscillatorHilbertGraph N M 0 0) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hbound : ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (min (oscillatorWeight ωx ωy x) n *
        (oscillatorHilbertState N M 0 0 u x) ^ 2)) ≤ K) :
    oscillatorHilbertState N M 0 0 u ∈ oscillatorFormDomain ωx ωy := by
  let f := oscillatorHilbertState N M 0 0 u
  let V := oscillatorWeight (N := N) (M := M) ωx ωy
  have hV : Measurable V := (continuous_oscillatorWeight ωx ωy).measurable
  have hpos (x : Configuration N M) : 0 ≤ V x := oscillatorWeight_nonneg ωx ωy x
  have hg : AEMeasurable (fun x => V x * (f x) ^ 2) volume :=
    hV.aemeasurable.mul ((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2)
  have hl : (∫⁻ x, ENNReal.ofReal (V x * (f x) ^ 2)) ≤ K :=
    (lintegral_trap_eq_iSup_cutoffs hV (Lp.aestronglyMeasurable f).aemeasurable).trans_le
      (iSup_le hbound)
  have hi : Integrable (fun x => V x * (f x) ^ 2) :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
      (ae_of_all _ fun x => mul_nonneg (hpos x) (sq_nonneg _))).mp (ne_top_of_le_ne_top hK hl)
  have ht : WeightFinite V f := by
    simpa only [WeightFinite, abs_of_nonneg (hpos _)] using hi
  have hbase : f ∈ oscillatorFormDomain (N := N) (M := M) 0 0 :=
    mem_oscillatorFormDomain_iff.mpr ⟨oscillatorHilbertData N M u, u.property, rfl⟩
  exact ⟨hbase.1, ht, hbase.2.2⟩

end C187.PassB
