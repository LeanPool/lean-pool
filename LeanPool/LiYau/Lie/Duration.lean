/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Accessible

/-! # The travel-time metric realizes the smooth dual distance -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


namespace Accessible
variable [IsTopologicalGroup X] [PreconnectedSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [FiniteDimensional ℝ E] (A : Accessible V)
include A

/-- The metric defined by the infimum of admissible travel times. -/
abbrev metric : MetricSpace X :=
  MetricSpace.ofDistTopology (duration V) A.reachable.duration_zero A.reachable.duration_symm
    A.reachable.duration_triangle (by
      intro S
      constructor
      · intro p x i
        obtain ⟨r,h,k⟩ := A.reachable.separate p i
        exact ⟨r,h,fun y j => k y ((A.reachable.below x y).trans_lt j)⟩
      intro p
      apply isOpen_iff_mem_nhds.mpr
      intro x i
      obtain ⟨r,q,k⟩ := p x i
      filter_upwards [A.nearby x q] with y hy
      obtain ⟨s,l,b⟩ := hy
      exact k y (b.lower.trans_lt l)) (fun x y i =>
        A.reachable.eq x y (le_antisymm ((A.reachable.below x y).trans_eq i)
          (A.reachable.nonneg x y)))

theorem control :
    let : MetricSpace X := A.metric
    ControlDistance V := by
  have h := A.reachable.infimum
  intro
  exact h

variable [I.Boundaryless]

theorem dual_eq (x y : X) : dual V x y = duration V x y := by
  have h := A.control
  have l := A.reachable.lub x y
  let : MetricSpace X := A.metric
  have c : ControlDistance V := h
  exact l.unique (c.metric x y)

theorem approximate (k : dual V x y < r) : ∃ s < r, Travel V x y s := by
  rw [A.dual_eq] at k
  by_contra! b
  exact k.not_ge ((A.reachable.infimum x y).2 fun s i => le_of_not_gt fun q => b s q i)

end Accessible
end Horizontal
end
end LiYau
