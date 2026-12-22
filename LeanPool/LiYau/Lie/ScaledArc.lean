/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ScaledFamily

/-! # Weighted products from local one-parameter curves -/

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
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E}

omit [Fintype ι]
variable {n : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ X] in
theorem Moves.body {p : E} (l : E →L[ℝ] ℝ) (s : ℝ)
    (j : Moves v γ (s * l p)) :
    Body I (fun z => γ (s * l z)) p (l.smulRight (s • (T v))) := by
  let a := s • l
  have b := HasMFDerivAt.comp (f:=a) p j (a.hasFDerivAt (x:=p)).hasMFDerivAt
  refine ⟨b.mdifferentiableAt,fun u => ?_⟩
  erw [b.mfderiv]
  change (s * l u) • mulInvariantVectorField v (γ (s * l p)) =
    mulInvariantVectorField ((T).symm ((l u) • s • (T v))) (γ (s * l p))
  rw [map_smul,map_smul,ContinuousLinearEquiv.symm_apply_apply,
    mulInvariantVectorField_smul,mulInvariantVectorField_smul]
  simp [smul_smul,mul_comm]

/-- The rescaled adjoint action along the invariant arc. -/
def arcAdj (W : Weights (adLayer V)) (v : GroupLieAlgebra I X)
    (l : E →L[ℝ] ℝ) (n : ℕ) (z : ℝ × E) :=
  NormedSpace.exp ((-l z.2) • W.rescale (bracketOp v) (n+1) z.1)

theorem Flow.family (h : Flow v γ) (b : T v ∈ U n) (l : E →L[ℝ] ℝ) :
    Family W (fun r u => γ (r^(n+1) * l u))
      (fun z => l.smulRight (W.normalized n z.1 (T v))) (arcAdj W v l n) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have a : Tendsto (fun z : ℝ × E => z.1^(n+1) * l z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using! (show Continuous (fun z : ℝ × E => z.1^(n+1) * l z.2) by fun_prop).tendsto (0,0)
  have c := h.regular.continuousAt.tendsto
  rw [h.1] at c
  refine ⟨Eventually.of_forall (fun _ => by simp [h.1]),c.comp a,?_,?_,?_,?_⟩
  · have j := W.normalized_continuous n
    apply Continuous.continuousAt
    fun_prop
  · unfold arcAdj
    apply NormedSpace.exp_continuous.continuousAt.comp
    have j := W.rescale_continuous (bracketOp v) (n+1)
    fun_prop
  · simp [arcAdj,NormedSpace.exp_zero]
  filter_upwards [a.eventually h.2,a.eventually (h.transport_inv W b)] with z hz i p
  refine ⟨?_,i _ p _ rfl⟩
  have q : W.scale z.1 * (l.smulRight (W.normalized n z.1 (T v))) =
      l.smulRight (z.1^(n+1) • T v) := by
    ext w
    change W.scale z.1 (l w • W.normalized n z.1 (T v)) = l w • _
    rw [map_smul,W.normalized_eq b p,W.cancel p]
  rw [q]
  exact Moves.body l _ hz

end Weighted
end Horizontal
end
end LiYau
