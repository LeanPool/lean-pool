/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.LinearHomogeneous

/-! # The anisotropic coordinate dilations of the homogeneous theorem -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ : Type*} [Fintype κ]

/-- The linear dilation with the specified weight in each coordinate. -/
def anisotropic (σ : κ → ℕ) (a : ℝ) (p : 0 < a) :
    (κ → ℝ) ≃L[ℝ] (κ → ℝ) :=
  ContinuousLinearEquiv.piCongrRight (fun i =>
    (LinearEquiv.smulOfUnit (M:=ℝ) (Units.mk0 (a^(σ i)) (by positivity))).toContinuousLinearEquiv)

omit [Fintype κ] in
theorem anisotropic_apply (σ : κ → ℕ) (a : ℝ) (p : 0 < a) (x : κ → ℝ) (i : κ) :
    anisotropic σ a p x i = a^(σ i) * x i := rfl

variable {H X ι : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (κ → ℝ) H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {ψ : X ≃ₜ (κ → ℝ)}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {ν : Measure (κ → ℝ)} [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- Transport the weighted coordinate dilation back through the chart. -/
def coordinateDilation (ψ : X ≃ₜ (κ → ℝ)) (σ : κ → ℕ) (a : ℝ) (x : X) :=
  ψ.symm fun i => a^(σ i) * ψ x i

theorem weighted_homogeneous [I.Boundaryless] (σ : κ → ℕ)
    (c : VolumeCoordinates I μ ν ψ)
    (q : ∀ a > 0, ∀ i, ∀ f : X → ℝ, CMDiff ∞ f → ∀ x,
      horizontal (V i) (f ∘ coordinateDilation ψ σ a) x =
        a * horizontal (V i) f (coordinateDilation ψ σ a x))
    (e : SubunitDistance V) (r : Hypoelliptic μ V 0) (l : LocalInterior V 0) :
    letI := c.density.locallyFinite
    ∃ B : ∀ i, Adjoint μ (V i) ((0 : ι → X → ℝ) i),
      ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales V δ M ∧ Estimates B p δ M := by
  let := c.density.locallyFinite
  have b : DegreeOne V ψ (anisotropic σ) := q
  exact ⟨_,b.homogeneous c e r l⟩

end
end LiYau.VectorForm
