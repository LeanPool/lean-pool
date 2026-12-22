/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdODE

/-! # Local integral curves with a prescribed initial Lie algebra direction -/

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


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable (W : Weights (adLayer V))



/-- The derivative equation of a curve following the left-invariant field. -/
def Moves (v : GroupLieAlgebra I X) (γ : ℝ → X) (t : ℝ) :=
  HasMFDerivAt 𝓘(ℝ,ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mulInvariantVectorField v (γ t)))

/-- A local integral curve through the identity. -/
def Flow (v : GroupLieAlgebra I X) (γ : ℝ → X) : Prop :=
  γ 0 = 1 ∧ ∀ᶠ t in 𝓝 0, Moves v γ t

theorem flow_exists (v : GroupLieAlgebra I X) : ∃ γ, Flow v γ := by
  obtain ⟨γ,j,h⟩ := curve (fun _ : Fin 1 => v) (fun _ => 1) 1
  exact ⟨γ,j,by simpa [Velocity,Moves] using h⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem Flow.regular (h : Flow v γ) : ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ 0 := by
  apply regular_arc (V:=fun _ : Fin 1 => v) (a:=fun _ => 1)
  simpa [Velocity,Moves] using h.2

omit [I.Boundaryless] [FiniteDimensional ℝ E] [LieGroup I ∞ X] in
theorem Flow.travel {i : ι} (h : Flow (V i) γ) :
    ∀ᶠ t in 𝓝 0, Travel V 1 (γ t) |t| := by
  classical
  let a := fun j => if i = j then (1:ℝ) else 0
  have b : ∑ j, a j ^ 2 ≤ 1 := by simp [a,ite_pow]
  have k : ∀ᶠ t in 𝓝 0, Velocity V γ t a := by
    simpa [Velocity,Moves,a,ite_smul] using h.2
  simpa only [h.1] using travel_near_zero k b

end Weighted
end Horizontal
end
end LiYau
