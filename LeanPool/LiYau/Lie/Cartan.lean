/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Lie.CartanExists
public import LeanPool.LiYau.JordanCartan
public import LeanPool.LiYau.Lie.SolvableQuotient

/-! # A Cartan subspace supplementing the lowering ideal in the solvable case -/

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
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
local notation "𝔤" => GroupLieAlgebra I X
open LieAlgebra Rotation

omit [I.Boundaryless] in
theorem ad_pow_cast (x y : GroupLieAlgebra I X) (m : ℕ) :
    (adjointDerivative I X (T x)^m) (T y) = T (((ad ℝ 𝔤 x)^m) y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,ad_cast]
    rfl

theorem solvable_supplement [IsSolvable (GroupLieAlgebra I X)] :
    ∃ U : Submodule ℝ E, U ⊔ lowering I X = ⊤ ∧
      (∀ v w : E, adjointDerivative I X v w ∈ lowering I X) ∧
      ∀ v ∈ U, ∀ w ∈ U, adjointDerivative I X v w ∈ U ∧
        ∃ n : ℕ, (adjointDerivative I X v ^ n) w = 0 := by
  have : FiniteDimensional ℝ 𝔤 :=
    Module.Finite.equiv (T).symm.toLinearEquiv
  obtain ⟨x,h⟩ := exists_isCartanSubalgebra_engel ℝ 𝔤
  let J := LieSubalgebra.engel ℝ x
  let U := J.toSubmodule.map (T).toLinearEquiv.toLinearMap
  refine ⟨U,top_unique ?_,?_,?_⟩
  · intro v _
    obtain ⟨y,rfl⟩ := (T).surjective v
    obtain ⟨w,i,z,e⟩ := Jordan.engel_cover x y
    rw [← e,map_add]
    exact Submodule.add_mem_sup ⟨w,i,rfl⟩ (lowering_solvable x z)
  · intro v w
    obtain ⟨y,rfl⟩ := (T).surjective v
    obtain ⟨z,rfl⟩ := (T).surjective w
    rw [ad_cast]
    exact lowering_solvable y z
  · rintro _ ⟨y,i,rfl⟩ _ ⟨z,j,rfl⟩
    obtain ⟨n,k⟩ := Jordan.cartan_action J (v:=y) (w:=z) i j
    change adjointDerivative I X (T y) (T z) ∈ U ∧ ∃ n : ℕ, (adjointDerivative I X (T y)^n) (T z)
      = 0
    rw [ad_cast]
    exact ⟨⟨⁅y,z⁆,J.lie_mem i j,rfl⟩,n,by rw [ad_pow_cast,k,map_zero]⟩

end Horizontal
end
end LiYau
