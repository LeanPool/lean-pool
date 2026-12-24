/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightLimit
public import LeanPool.LiYau.Operator.Transport

/-! # Transport of frames along constant horizontal velocities -/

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

omit [Fintype ι]

theorem act_derivative (x : X) (v : GroupLieAlgebra I X) (w : E) :
    mvfderiv I (fun y : X => Ad I y w) x (mulInvariantVectorField v x) =
      Ad I x (bracketOp v w) := by
  let f := fun y : X => Ad I y w
  have b (z) : MDifferentiableAt I 𝓘(ℝ,E) f z :=
    ((smooth_action w) z).mdifferentiableAt (by simp)
  have k : MDifferentiableAt I I (x * ·) 1 :=
    (contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have j := mvfderiv_comp_apply (1:X) (b (x*1)) k v
  have e : f ∘ (x * ·) = (Ad I x) ∘ f := by ext z;exact Ad_mul x z w
  have d := (Ad I x).hasFDerivAt (x:=f 1)
  rw [mul_one,e,mvfderiv_comp_apply _ d.differentiableAt.mdifferentiableAt (b 1)] at j
  rw [bracketOp_apply]
  refine j.symm.trans ?_
  rw [mvfderiv_eq_fderiv,d.fderiv]
  rfl

theorem derivative_Ad (v : GroupLieAlgebra I X)
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mulInvariantVectorField v (γ t)))) :
    HasDerivAt (Ad I ∘ γ) (Ad I (γ t) * bracketOp v) t := by
  have q := VectorForm.hasDerivAt_comp_of_hasMFDerivAt h
    ((smooth_Ad I (γ t)).mdifferentiableAt (by simp))
  have k : HasDerivAt (Ad I ∘ γ) (deriv (Ad I ∘ γ) t) t :=
    q.differentiableAt.hasDerivAt
  suffices e : deriv (Ad I ∘ γ) t = Ad I (γ t) * bracketOp v by rwa [e] at k
  ext w
  have a : HasDerivAt (fun s => Ad I (γ s) w) (deriv (Ad I ∘ γ) t w) t := by
    simpa using! k.clm_apply (hasDerivAt_const t w)
  have j := VectorForm.hasDerivAt_comp_of_hasMFDerivAt h
    ((smooth_action (I := I) w (γ t)).mdifferentiableAt (by simp))
  change _ = Ad I (γ t) (bracketOp v w)
  rw [← act_derivative]
  exact a.unique j

end Weighted
end Horizontal
end
end LiYau
