/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdIdeal

/-! # Uniform boundedness of the remaining adjoint action -/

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

theorem adFlag_conjugate (n : ℕ) (v : E) {w : E} (j : w ∈ adFlag I X (n + 1)) :
    ∃ C : ℝ, ∀ x : X,
      ‖(adFlag I X n).mkQ (adjointDerivative I X (Ad I x v) w)‖ ≤ C := by
  let A := adjointHom I X
  obtain ⟨B,hB,b⟩ := block_bound A n
  obtain ⟨K,hK,k⟩ := block_operator A n (D:=adjointDerivative I X v)
    (fun _ => adFlag_deriv n v)
  obtain ⟨C,c⟩ := adFlag_bound j
  refine ⟨B*(K*C),fun x => ?_⟩
  rw [adjoint_natural]
  have z : Ad I x⁻¹ w ∈ adFlag I X (n+1) := flag_stable A (n+1) x⁻¹ w j
  exact (b x _ (adFlag_deriv (n+1) v z)).trans (mul_le_mul_of_nonneg_left
    ((k _).trans (mul_le_mul_of_nonneg_left (c x⁻¹) hK)) hB)

theorem lowering_bounded (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless] (v : E) :
    ∃ C : ℝ, ∀ x : X, ‖(lowering I X).mkQ (Ad I x v)‖ ≤ C := by
  apply modulo
  intro u hu
  change ¬∀ n : ℕ, ∀ w ∈ adFlag I X (n+1), adjointDerivative I X u w ∈ adFlag I X n at hu
  push Not at hu
  obtain ⟨n,w,j,k⟩ := hu
  let U := adFlag I X n
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  let f := U.mkQ.toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ E w).comp (adjointDerivative I X))
  have a : ‖f u‖ ≠ 0 := norm_ne_zero_iff.mpr (mt (Submodule.Quotient.mk_eq_zero U).mp k)
  obtain ⟨l,e,h⟩ := exists_dual_vector ℝ (f u) a
  refine ⟨l.comp f,?_,?_,?_⟩
  · have i : l (f u) = ‖f u‖ := h
    exact i.symm ▸ a
  · intro y hy
    have d : f y = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (hy n w j)
    rw [ContinuousLinearMap.comp_apply,d,map_zero]
  · obtain ⟨C,c⟩ := adFlag_conjugate n v j
    refine ⟨C,fun x => (l.le_opNorm _).trans ?_⟩
    rw [e,one_mul]
    exact c x

end Horizontal
end
end LiYau
