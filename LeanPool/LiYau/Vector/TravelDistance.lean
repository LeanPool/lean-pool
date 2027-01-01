/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TravelAC
public import LeanPool.LiYau.Vector.ACUpper
public import LeanPool.LiYau.Vector.TravelMetric

/-! # Agreement of travel time with integrated polar speed -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}

variable [I.Boundaryless] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

theorem ControlDistance.subunit (h : ControlDistance V) : SubunitDistance V := by
  intro x y
  constructor
  · rintro _ ⟨γ,σ,k,rfl,rfl,rfl⟩
    have b : LipschitzWith 1 (fun z => dist z (γ 1)) :=
      LipschitzWith.of_dist_le_mul fun z w => by
        rw [NNReal.coe_one,one_mul,Real.dist_eq]
        exact abs_dist_sub_le _ _ _
    simpa using k.upper b.continuous (h.contact b)
  intro w j
  apply (h x y).2
  intro r p
  obtain ⟨γ,k,a,b⟩ := Travel.ac p
  exact j ⟨γ,_,k,a,b,by simp⟩

theorem Accessible.subunit [PreconnectedSpace X] (A : Accessible V) :
    @SubunitDistance E H X ι _ _ _ I A.metric _ _ _ V :=
  @ControlDistance.subunit E H X ι _ _ _ I A.metric _ _ _ V _ _ _ _ A.control

end VectorForm
end
end LiYau
