/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Lie.OfAssociative
public import LeanPool.LiYau.Lie.Hormander
public import LeanPool.LiYau.Weight.Operator

/-! # The horizontal filtration is compatible with every Lie bracket -/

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
local instance weightComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance weightGroup : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)

omit [Fintype ι]

/-- The Lie bracket with a fixed vector, viewed as an operator on the model space. -/
def bracketOp (v : GroupLieAlgebra I X) : E →L[ℝ] E :=
  ((T).toLinearEquiv.toLinearMap.comp
    ((LieAlgebra.ad ℝ 𝔤 v).comp (T).symm.toLinearEquiv.toLinearMap)).toContinuousLinearMap

omit [I.Boundaryless] in
theorem bracketOp_eq (v w : GroupLieAlgebra I X) :
    bracketOp v (T w) = T ⁅v,w⁆ := by
  change T (LieAlgebra.ad ℝ 𝔤 v ((T).symm (T w))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,LieAlgebra.ad_apply]

theorem bracketOp_apply (v : GroupLieAlgebra I X) (w : E) :
    bracketOp v w = infinitesimal v w := by
  obtain ⟨z,rfl⟩ := (T).surjective w
  rw [bracketOp_eq,Bracket.infinitesimal_eq_bracket]

omit [I.Boundaryless] in
theorem bracket_comm (x y : GroupLieAlgebra I X) (v : E) :
    bracketOp ⁅x,y⁆ v = bracketOp x (bracketOp y v) - bracketOp y (bracketOp x v) := by
  obtain ⟨z,rfl⟩ := (T).surjective v
  simp only [bracketOp_eq,lie_lie,map_sub]

omit [LieGroup I ∞ X] [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem layer_basic (V : ι → GroupLieAlgebra I X) (i : ι) :
    T (V i) ∈ adLayer V 0 := by
  rw [adLayer]
  exact Submodule.subset_span (mem_range_self i)

theorem layer_bracket (V : ι → GroupLieAlgebra I X) (n : ℕ) {x : E}
    (j : x ∈ adLayer V n) : Weights.Raises (adLayer V) (bracketOp ((T).symm x)) (n+1) := by
  have b (i : ι) (m : ℕ) (y : E) (p : y ∈ adLayer V m) :
      bracketOp (V i) y ∈ adLayer V (m+1) := by
    rw [bracketOp_apply]
    exact adLayer_step V m i p
  let S (d : ℕ) : Submodule ℝ E := {
    carrier := {u | Weights.Raises (adLayer V) (bracketOp ((T).symm u)) d}
    zero_mem' := by
      intro m y _
      obtain ⟨z,rfl⟩ := (T).surjective y
      simp [bracketOp_eq]
    add_mem' := by
      intro u v j k m y p
      obtain ⟨z,rfl⟩ := (T).surjective y
      have l := Submodule.add_mem _ (j m _ p) (k m _ p)
      simpa only [map_add,bracketOp_eq,add_lie] using l
    smul_mem' := by
      intro a u j m y p
      obtain ⟨z,rfl⟩ := (T).surjective y
      have l := Submodule.smul_mem _ a (j m _ p)
      simpa only [map_smul,bracketOp_eq,smul_lie] using l }
  suffices g : ∀ d, adLayer V d ≤ S (d+1) from g _ j
  intro d
  induction d with
  | zero =>
    rw [adLayer]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Weights.Raises _ (bracketOp ((T).symm (T (V i)))) _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact b i
  | succ d ih =>
    rw [adLayer]
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro u i m y k
      exact adLayer_mono V (by omega : m+(d+1) ≤ m+(d+1+1)) (ih i m y k)
    rintro _ ⟨i,w,l,rfl⟩
    intro m y k
    rw [← bracketOp_apply, ← (T).apply_symm_apply w, bracketOp_eq,
      ContinuousLinearEquiv.symm_apply_apply, bracket_comm]
    exact Submodule.sub_mem _ (by simpa only [← Nat.add_assoc] using b i _ _ (ih l m _ k))
      (by simpa only [Nat.add_assoc,Nat.add_comm 1] using ih l _ _ (b i m _ k))

end Horizontal
end
end LiYau
