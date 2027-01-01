/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketPropagation
public import LeanPool.LiYau.Vector.BracketAccessible

/-! # All-scale estimates with the control metric constructed from rank at zero -/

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

theorem LocalFlows.weighted [I.Boundaryless] [PreconnectedSpace X] (f : LocalFlows V)
    (d : DegreeOne V ψ (anisotropic σ)) (c : VolumeCoordinates I μ ν ψ)
    (j : ∀ i, 0 < σ i) (b : BracketRank V (ψ.symm 0)) :
    letI := c.density.locallyFinite
    letI := (f.accessible (d.global_rank c j b)).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ (Hypoelliptic μ W 0 → LocalInterior W 0 →
      ∃ B : ∀ i, Adjoint μ (W i) ((0 : ι → X → ℝ) i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales W δ M ∧ Estimates B p δ M) := by
  have c₁ := c.forward
  have c₂ := c.inverse
  have c₃ := c.volume
  have e := f.subunit (d.global_rank c j b)
  let _ := (f.accessible (d.global_rank c j b)).metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  have C : VolumeCoordinates I μ ν ψ := ⟨c₁,c₂,c₃⟩
  have D : DegreeOne W ψ (anisotropic σ) := d
  exact ⟨w,weighted_homogeneous σ C D w⟩

end
end LiYau.VectorForm
