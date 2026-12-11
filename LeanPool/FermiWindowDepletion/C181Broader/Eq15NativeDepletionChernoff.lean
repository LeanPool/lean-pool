/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50NativeOriginalCountMonotone
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16OriginalCountMassStructure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Eq15 Native Depletion Chernoff -/

public section
noncomputable section

open Set Filter MeasureTheory C182Fredholm
open scoped Pointwise

namespace C181Broader

/-- Finite lower-tail and exact-atom Laplace upper bounds for the original
observed count. The sign is the main-text depletion sign: the moment is
at `-u`, `u ≥ 0`. The actual angular aperture law and its observed
cardinality map are unchanged. No pressure limit is assumed. -/
theorem eq15_native_original_depletion_chernoff {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Finset (PhysicalSpace d))
    (hX : AEMeasurable (fun ω => (X ω).card) P)
    (law : CampbellWindow.IsOrderedDeterminantal P X
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) (k : ℕ) :
    let ρ := Measure.map (fun ω => (X ω).card) P
    let M := eq50NativeOriginalMomentSeries A F (-u) R
    0 < M ∧ ρ.real {k} ≤ ρ.real (Iic k) ∧
      ρ.real (Iic k) ≤ Real.exp (Real.log M + u * R * (k : ℝ)) := by
  intro ρ M
  let g (n : ℕ) := Real.exp ((-u) * R * (n : ℝ))
  let : IsProbabilityMeasure ρ :=
    (eq16_original_count_mass_logConcave_interval A F hA hF hR P X hX law).1
  have hcoeff : (-u) * R ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hR
  have hInt : Integrable g ρ := by
    apply (integrable_const (μ := ρ) (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete
    refine Eventually.of_forall fun n => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos ((-u) * R * (n : ℝ))).le, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hcoeff (Nat.cast_nonneg n))
  have hM : M = ∫ n : ℕ, g n ∂ρ :=
    eq50_native_original_moment_series_eq_count A F hA hF (-u) R P X hX law
  have hMpos : 0 < M := by
    rw [hM]
    exact integral_exp_pos hInt
  have hs : MeasurableSet (Iic k) := MeasurableSet.of_discrete
  have hK : 0 < g k := Real.exp_pos _
  have hprod : ρ.real (Iic k) * g k ≤ M := calc
    _ = ∫ _ : ℕ in Iic k, g k ∂ρ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ n in Iic k, g n ∂ρ := by
      apply setIntegral_mono_on (integrable_const (μ := ρ) (g k)).integrableOn
        hInt.integrableOn hs
      intro n hn
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (mem_Iic.mp hn)) hcoeff)
    _ ≤ ∫ n : ℕ, g n ∂ρ :=
      setIntegral_le_integral hInt (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = M := hM.symm
  refine ⟨hMpos, measureReal_mono (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)), ?_⟩
  calc
    _ ≤ M / g k := (le_div_iff₀ hK).2 hprod
    _ = Real.exp (Real.log M - ((-u) * R * (k : ℝ))) := by
      rw [Real.exp_sub, Real.exp_log hMpos]
    _ = _ := by congr 1; ring

end C181Broader
