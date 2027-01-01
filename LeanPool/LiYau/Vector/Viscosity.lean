/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import LeanPool.LiYau.Vector.ContactEnergy
public import LeanPool.LiYau.Vector.Chart
public import LeanPool.LiYau.Form.IntrinsicSlope

/-! # Viscosity subsolutions of the horizontal eikonal inequality are energy admissible -/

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
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] (D : HasAdjoints μ V)
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D


theorem contact_admissible [I.Boundaryless] (b : Continuous f) (p : Contact V f) :
    (hV).Admissible dV f := by
  apply (hV).admissible_patch dV
  intro x
  obtain ⟨φ,K,L,c,k,m,i,l⟩ := neighborhood V x toEuclidean
  obtain ⟨T,t,h,s⟩ := exists_compact_subset isOpen_interior m
  exact ⟨interior T,isOpen_interior,h,contact_on D c k ⟨x,interior_subset m⟩ t s i l b p⟩

end VectorForm
end
end LiYau
