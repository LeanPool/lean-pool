/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.MidpointKernels
public import LeanPool.TwoHarmonicPrice.NativePhysicalFrontierAngle
public import LeanPool.TwoHarmonicPrice.NativePhysicalFrontierClock

/-! # Epigraph membership for the retained-clock likelihood experiment -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace C201.AppendixB

private theorem measurable_entropyWeight : Measurable (fun t : ℝ => 2 * (t * Real.tanh t)) := by
  have ht : Measurable Real.tanh := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from
        funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  exact measurable_const.mul (measurable_id.mul ht)

private theorem entropyWeight_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 2 * (t * Real.tanh t) := by
  have h : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos _).le
  exact mul_nonneg (by norm_num) (mul_nonneg ht h)

/-- Apply the fixed-duration estimates to the original visible displacement
and conditional likelihood. The actual composition-product likelihood
agrees almost everywhere under the clock-averaged symmetric law. -/
theorem physicalFrontierEpigraph_mem_of_expClock {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountableOrCountablyGenerated ℝ Ω] (K L : Kernel ℝ Ω) [IsMarkovKernel K]
    [IsMarkovKernel L] (hKL : ∀ᵐ t ∂expMeasure 1, K t ≪ L t) {m σ : ℝ} (hm : 0 < m)
    {Z : ℝ × Ω → ℝ} (hZ : Measurable Z)
    (hZi :
      ∀ t,
        0 ≤ t →
          Integrable (fun ω => (Z (t, ω)) ^ 2 * midpointWeight |midpointKernelLog K L (t, ω)|)
            (midpointKernelAverage K L t))
    (hZbound :
      ∀ t,
        0 ≤ t →
          (∫ ω,
              (Z (t, ω)) ^ 2 *
                midpointWeight |midpointKernelLog K L (t, ω)| ∂midpointKernelAverage K L t) ≤
            (2 * m) * t)
    (hEi :
      ∀ t,
        0 ≤ t →
          Integrable
            (fun ω =>
              2 * (|midpointKernelLog K L (t, ω)| * Real.tanh |midpointKernelLog K L (t, ω)|))
            (midpointKernelAverage K L t))
    (hEbound :
      ∀ t,
        0 ≤ t →
          (∫ ω,
              2 *
                (|midpointKernelLog K L (t, ω)| *
                  Real.tanh |midpointKernelLog K L (t, ω)|) ∂midpointKernelAverage K L t) ≤
            σ * t) :
    ((1 -
            physicalFrontierCorrelation ((expMeasure 1).compProd (midpointKernelAverage K L))
              1 Z) /
          m,
        (1 -
            physicalFrontierCorrelation ((expMeasure 1).compProd (midpointKernelAverage K L))
              2 Z) /
          m,
        σ / m) ∈
      frontierEpigraph := by
  let _ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let τ := expMeasure 1
  let A := midpointKernelAverage K L
  let S := τ.compProd A
  let u : ℝ × Ω → ℝ := fun p => |midpointKernelLog K L p|
  let uJoint : ℝ × Ω → ℝ := fun p => |midpointRNLog (τ.compProd K) (τ.compProd L) p|
  have hu : Measurable u := continuous_abs.measurable.comp (measurable_midpointKernelLog K L)
  have huJoint : Measurable uJoint :=
    continuous_abs.measurable.comp (measurable_midpointRNLog (τ.compProd K) (τ.compProd L))
  have hu_readback : u =ᵐ[S] uJoint :=
    (midpointKernelLog_compProd τ K L hKL).symm.mono (fun _ hx => congrArg abs hx)
  obtain ⟨hZi', hZbound'⟩ :=
    physicalUnitClock_average_bound A
      ((hZ.pow_const 2).mul (continuous_midpointWeight.measurable.comp hu))
      (fun x => mul_nonneg (sq_nonneg (Z x)) (midpointWeight_nonneg (u x))) hZi hZbound
  obtain ⟨hEi', hEbound'⟩ :=
    physicalUnitClock_average_bound A (measurable_entropyWeight.comp hu)
      (fun x => entropyWeight_nonneg (abs_nonneg (midpointKernelLog K L x))) hEi hEbound
  have hZe :
    (fun x => (Z x) ^ 2 * midpointWeight (u x)) =ᵐ[S]
      (fun x => (Z x) ^ 2 * midpointWeight (uJoint x)) :=
    hu_readback.mono fun x hx => congrArg (fun y => (Z x) ^ 2 * midpointWeight y) hx
  have hEe :
    (fun x => 2 * (u x * Real.tanh (u x))) =ᵐ[S]
      (fun x => 2 * (uJoint x * Real.tanh (uJoint x))) :=
    hu_readback.mono fun _ hx => congrArg (fun y => 2 * (y * Real.tanh y)) hx
  exact
    physicalFrontierEpigraph_mem_of_real_displacement hm hZ huJoint
      (fun x => abs_nonneg (midpointRNLog (τ.compProd K) (τ.compProd L) x)) (hZi'.congr hZe)
      (by rwa [← integral_congr_ae hZe]) (hEi'.congr hEe) (by rwa [← integral_congr_ae hEe])

end C201.AppendixB
