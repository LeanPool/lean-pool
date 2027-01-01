/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TriangularScaling

/-! # The coordinate fields of a degree-one system are triangular -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ : Type*} [Fintype κ]
variable {H X ι : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (κ → ℝ) H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {ψ : X ≃ₜ (κ → ℝ)}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {ν : Measure (κ → ℝ)} [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]



variable {σ : κ → ℕ}

/-- The coordinate representation of the tangent field under the chart differential. -/
def inCoordinates (ψ : X ≃ₜ (κ → ℝ)) (v : Field I X) (x : κ → ℝ) :=
  mvfderiv I ψ (ψ.symm x) (v.val (ψ.symm x))

omit [ν.IsAddHaarMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] in
theorem inCoordinates_smooth (c : VolumeCoordinates I μ ν ψ) (v : Field I X) :
    ContDiff ℝ ∞ (inCoordinates ψ v) :=
  ((c.forward.mvfderiv v.property (by simp : ∞ + 1 ≤ ∞)).comp c.inverse).contDiff

omit [ν.IsAddHaarMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [Fintype ι] in
theorem DegreeOne.triangular (d : DegreeOne V ψ (anisotropic σ))
    (c : VolumeCoordinates I μ ν ψ) (j : ∀ i, 0 < σ i) (i : ι) :
    Triangular σ (inCoordinates ψ (V i)) := by
  apply triangular_of_scaling j (inCoordinates_smooth c _)
  intro a p x
  let L := anisotropic σ a p
  let F := linearChange ψ L
  have b : Scales V F a := c.scales (d a p)
  have e : L ∘ ψ = ψ ∘ F := by ext y; simp [F,linearChange]
  have z := congrArg (fun g : X → (κ → ℝ) =>
    mvfderiv I g (ψ.symm x) ((V i).val (ψ.symm x))) e
  have h := (c.forward (ψ.symm x)).mdifferentiableAt (by simp)
  have l : MDifferentiableAt 𝓘(ℝ,κ → ℝ) 𝓘(ℝ,κ → ℝ) L (ψ (ψ.symm x)) :=
    L.differentiable.differentiableAt.mdifferentiableAt
  rw [mvfderiv_comp_apply _ l h,mvfderiv_eq_fderiv,L.hasFDerivAt.fderiv,
    mvfderiv_comp_apply _ ((c.forward _).mdifferentiableAt (by simp))
      ((b.smooth _).mdifferentiableAt (by simp)),b.push,map_smul] at z
  rw [show F (ψ.symm x) = ψ.symm (L x) by simp [F,linearChange]] at z
  exact z

end
end LiYau.VectorForm
