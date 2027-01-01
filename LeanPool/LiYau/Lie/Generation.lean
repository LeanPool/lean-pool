/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdSmooth

/-! # The control distance from infinitesimal generation at the identity -/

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


/-- The horizontal vectors generate the whole tangent space under repeated
application of the differential of the adjoint representation at the identity. -/
def Generates (V : ι → GroupLieAlgebra I X) : Prop :=
  ∀ S : Submodule ℝ E, (∀ i, tangentSpaceCastModel I (1:X) (V i) ∈ S) →
    (∀ i, ∀ w ∈ S, infinitesimal (V i) w ∈ S) → S = ⊤

variable [I.Boundaryless] [FiniteDimensional ℝ E]
namespace Generates
variable (h : Generates V)
include h

theorem ad : AdGenerating V := by
  classical
  intro S k d
  apply h S k
  intro i w hw
  let b := fun j => if i = j then (1:ℝ) else 0
  have l : ∑ j, b j ^ 2 ≤ 1 := by simp [b,ite_pow]
  obtain ⟨γ,j,e⟩ := curve V b 1
  have m := d w hw γ b j e l _ (flow_action w j e.self_of_nhds)
  simpa [b,ite_smul] using m

variable [IsTopologicalGroup X]
theorem accessible : Accessible V := h.ad.accessible

variable [PreconnectedSpace X]
theorem reachable : Reachable V := h.accessible.reachable

variable [LocallyCompactSpace X] [SecondCountableTopology X]
/-- The control metric obtained from bracket generation. -/
abbrev metric : MetricSpace X := h.accessible.metric

theorem control :
    let : MetricSpace X := h.metric
    ControlDistance V := h.accessible.control

theorem dual_duration (x y : X) : dual V x y = duration V x y :=
  h.accessible.dual_eq x y

theorem travel_iff : (∃ s < r, Travel V x y s) ↔ dual V x y < r := by
  constructor
  · rintro ⟨s,p,k⟩
    exact ((h.reachable.below x y).trans k.lower).trans_lt p
  exact h.accessible.approximate

end Generates
end Horizontal
end
end LiYau
