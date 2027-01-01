/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdFlag
public import LeanPool.LiYau.Growth.Block
public import LeanPool.LiYau.Growth.Detector

/-! # The ideal acting trivially on the bounded adjoint quotients -/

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
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
omit [Fintype ι]
local notation "T" => tangentSpaceCastModel I (1:X)

open Growth

theorem stable_deriv {U : Submodule ℝ E} (h : Stable (adjointHom I X) U)
    (v : E) {w : E} (j : w ∈ U) : adjointDerivative I X v w ∈ U := by
  obtain ⟨γ,b⟩ := Large.line_exists ((T).symm v)
  have e : HasDerivAt (fun t => Ad I (γ t) w) (adjointDerivative I X v w) 0 := by
    have d := (Weighted.derivative_Ad _ (b.2 0)).clm_apply (hasDerivAt_const (0:ℝ) w)
    simpa [b.1,Ad_one] using! d
  apply U.isClosed_of_finiteDimensional.mem_of_tendsto e.tendsto_slope_zero_right
  exact Eventually.of_forall fun t => U.smul_mem _ (U.sub_mem (h _ _ j) (h _ _ j))

theorem adFlag_deriv (n : ℕ) (v : E) {w : E} (j : w ∈ adFlag I X n) :
    adjointDerivative I X v w ∈ adFlag I X n :=
  stable_deriv (flag_stable (adjointHom I X) n) v j

/-- Lie algebra directions whose adjoint derivative lowers the adjoint flag by one step. -/
def lowering (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] : Submodule ℝ E where
  carrier := {v | ∀ n : ℕ, ∀ w ∈ adFlag I X (n+1), adjointDerivative I X v w ∈ adFlag I X n}
  zero_mem' := fun n w _ => by simp
  add_mem' := by
    intro v u h j n w k
    rw [map_add]
    exact (adFlag I X n).add_mem (h n w k) (j n w k)
  smul_mem' := by
    intro r v h n w k
    rw [map_smul]
    exact (adFlag I X n).smul_mem _ (h n w k)

theorem lowering_stable : Stable (adjointHom I X) (lowering I X) := by
  intro x v h n w j
  change adjointDerivative I X (Ad I x v) w ∈ _
  rw [adjoint_natural]
  exact flag_stable (adjointHom I X) n x _
    (h n _ (flag_stable (adjointHom I X) (n+1) x⁻¹ w j))

theorem lowering_ideal (v : E) {w : E} (h : w ∈ lowering I X) :
    adjointDerivative I X v w ∈ lowering I X :=
  stable_deriv lowering_stable v h

end Horizontal
end
end LiYau
