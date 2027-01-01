/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ManifoldTheorem
public import LeanPool.LiYau.Vector.DilationFamily

/-! # Linear dilations in global volume coordinates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {ψ : X ≃ₜ E}

/-- Global smooth coordinates sending the reference volume to additive Haar measure. -/
structure VolumeCoordinates (I : ModelWithCorners ℝ E H) (μ : Measure X) (ν : Measure E)
    (ψ : X ≃ₜ E) : Prop where
  forward : ContMDiff I 𝓘(ℝ,E) ∞ ψ
  inverse : ContMDiff 𝓘(ℝ,E) I ∞ ψ.symm
  volume : μ.map ψ = ν

/-- Transport a linear change of coordinates back to the manifold. -/
def linearChange (ψ : X ≃ₜ E) (L : E ≃L[ℝ] E) : X ≃ₜ X :=
  (ψ.trans L.toHomeomorph).trans ψ.symm

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [IsManifold I ∞ X] [ν.IsAddHaarMeasure] in
theorem VolumeCoordinates.integral (h : VolumeCoordinates I μ ν ψ)
    (c : Continuous f) : (∫ x, f x ∂μ) = ∫ y, f (ψ.symm y) ∂ν := by
  change _ = ∫ y, (f ∘ ψ.symm) y ∂ν
  rw [← h.volume,integral_map ψ.continuous.measurable.aemeasurable
    (c.comp ψ.symm.continuous).aestronglyMeasurable]
  simp

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    [IsManifold I ∞ X] [ν.IsAddHaarMeasure] in
theorem VolumeCoordinates.density (h : VolumeCoordinates I μ ν ψ) : SmoothDensity I μ ν := by
  intro x
  refine ⟨ψ.toOpenPartialHomeomorph,fun _ => 1,⟨fun y _ => h.forward y,fun y _ => h.inverse y,
    fun _ _ => contDiffAt_const,fun _ _ => one_pos,?_⟩,mem_univ _⟩
  intro g c _ _
  change (∫ y, g y ∂μ) = ∫ z in univ, 1 * g (ψ.symm z) ∂ν
  simpa using h.integral c

omit [LocallyCompactSpace X] [SecondCountableTopology X] [IsManifold I ∞ X] in
theorem VolumeCoordinates.jacobian (h : VolumeCoordinates I μ ν ψ) (L : E ≃L[ℝ] E) :
    ConstantJacobian μ (linearChange ψ L) := by
  let b := |LinearMap.det (L.symm : E →ₗ[ℝ] E)|
  have r : ν.map L = ENNReal.ofReal b • ν := by
    ext U m
    rw [Measure.map_apply L.continuous.measurable m,ν.addHaar_preimage_continuousLinearEquiv]
    rfl
  refine ⟨b,?_⟩
  intro f c
  change (∫ x, (f ∘ linearChange ψ L) x ∂μ) = _
  rw [h.integral (c.comp (linearChange ψ L).continuous),h.integral c]
  have z := integral_map (μ:=ν) L.continuous.measurable.aemeasurable
    (c.comp ψ.symm.continuous).aestronglyMeasurable
  rw [r,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] at z
  simpa [b,linearChange,Function.comp_def] using z.symm

end VectorForm
end
end LiYau
