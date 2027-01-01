/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AttainExp

/-! # A short-path family with identity limiting differential -/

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
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}

/-- Directions whose rank-one operators are realized by controlled chart families. -/
def attainable (W : Weights (adLayer V)) : Submodule ℝ E where
  carrier := {v | ∀ l : E →L[ℝ] ℝ, Attain W (l.smulRight v)}
  zero_mem' := by
    intro l
    have e : l.smulRight (0:E) = 0 := by ext; simp
    rw [e]
    exact Attain.zero W
  add_mem' := by
    intro x y h k l
    have e : l.smulRight (x+y) = l.smulRight x + l.smulRight y := by ext; simp [smul_add]
    rw [e]
    exact (h l).add (k l)
  smul_mem' := by
    intro c x h l
    have e : l.smulRight (c • x) = (c • l).smulRight x := by ext; simp [smul_smul,mul_comm]
    rw [e]
    exact h _

variable [IsTopologicalGroup X]

theorem attainable_full : attainable W = ⊤ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  apply limit_generates W
  · exact fun i l => Attain.basic W i l
  intro i w j
  let B := W.rescale (bracketOp (V i)) 1 0
  have t (r : ℝ) : NormedSpace.exp (r • B) w ∈ attainable W := by
    intro l
    have e : l.smulRight (NormedSpace.exp (r • B) w) =
        NormedSpace.exp (r • B) * l.smulRight w := by
      ext z
      change l z • NormedSpace.exp (r • B) w = NormedSpace.exp (r • B) (l z • w)
      rw [map_smul]
    rw [e]
    exact (j l).exp i r
  have d : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • B) w) (B w) 0 := by
    simpa [NormedSpace.exp_zero] using!
      (hasDerivAt_exp_smul_const B (0:ℝ)).clm_apply (hasDerivAt_const _ w)
  apply (attainable W).isClosed_of_finiteDimensional.mem_of_tendsto d.tendsto_slope_zero_right
  exact Eventually.of_forall fun r => (attainable W).smul_mem _ ((attainable W).sub_mem (t _) (t _))

theorem attainable_identity : Attain W 1 := by
  apply Attain.full
  intro v
  exact (show v ∈ attainable W by rw [attainable_full]; trivial)

end Weighted
end Horizontal
end
end LiYau
