/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ContactLip
public import LeanPool.LiYau.Vector.Viscosity

/-! # The distance is bounded above by the intrinsic supremum -/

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


variable [I.Boundaryless]

theorem ControlDistance.admissible (h : ControlDistance V) (l : LipschitzWith 1 f) :
    (hV).Admissible dV f :=
  contact_admissible D l.continuous (h.contact l)

theorem ControlDistance.lower (h : ControlDistance V) (x y : X) :
    ∃ f : X → ℝ, (hV).Admissible dV f ∧ f x - f y = dist x y := by
  refine ⟨fun z => dist z y,h.admissible D ?_,by simp⟩
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  exact abs_dist_sub_le _ _ _

end VectorForm
end
end LiYau
