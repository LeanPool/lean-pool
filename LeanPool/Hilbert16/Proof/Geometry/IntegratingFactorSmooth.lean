/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Analytic detail of the Melnikov density, source §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov.ConnectionData
variable {I : Type*} [Fintype I]

/-- Smoothness of the finite-interval integrating factor in the source Melnikov formula. -/
theorem integratingFactor_smooth (D : ConnectionData I) (hγ : ContDiff ℝ ∞ D.gamma) :
    ContDiff ℝ ∞ D.integratingFactor := by
  have hmem (t : ℝ) : D.gamma t ∈ D.domain := by
    obtain ⟨s, hs, he⟩ := D.gamma_range ▸ mem_range_self t
    rw [← he]
    exact D.curve_mem_domain s (D.interval_subset_arcDomain (Ioo_subset_Icc_self hs))
  have hk : ContDiff ℝ ∞ D.cofactorAlong :=
    D.K_smooth.comp_contDiff hγ hmem
  have hd (t : ℝ) : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, D.cofactorAlong u)
      (D.cofactorAlong t) t :=
    intervalIntegral.integral_hasDerivAt_right (hk.continuous.intervalIntegrable 0 t)
      (hk.continuous.stronglyMeasurableAtFilter _ _) hk.continuous.continuousAt
  have hp : ContDiff ℝ ∞ (fun t ↦ ∫ u in (0 : ℝ)..t, D.cofactorAlong u) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    simpa only [funext (fun t ↦ (hd t).deriv)] using hk
  exact hp.neg.exp

end Hilbert16.Melnikov.ConnectionData
