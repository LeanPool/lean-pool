/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Integrate

/-! # Integration of Lie algebra automorphisms -/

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
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Integration
open Weighted Large
omit [Fintype ι]

variable {S A B : E →L[ℝ] E} {P Q F G : E → X} {u : E}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

variable {m n : X → X}

local notation "φ" => extChartAt I (1:X)
variable [IsTopologicalGroup X]


variable [SimplyConnectedSpace X]

theorem cancel_hom {g h : X →* X} (p : Realizes I S g) (q : Realizes I A h)
    (e : S * A = 1) : Function.LeftInverse g h := by
  have a : Realizes I 1 (MonoidHom.id X) := by
    refine ⟨rfl,contMDiffAt_id,Eventually.of_forall fun x P u A _ b => ?_⟩
    rw [one_mul]; exact b
  have j := p.comp q
  rw [e] at j
  have k : g.comp h = MonoidHom.id X := LocalHom.local_unique (j.unique a)
  exact fun x => DFunLike.congr_fun k x

omit [IsTopologicalGroup X] [SimplyConnectedSpace X] [I.Boundaryless] in
theorem transport (D : 𝔤 →ₗ[ℝ] 𝔤) (l : ∀ v w, ⁅D v, D w⁆ = D ⁅v, w⁆) :
    ∃ S : Op, Preserves I X S ∧ ∀ v, S (T v) = T (D v) := by
  let S := ((T).toLinearEquiv.toLinearMap.comp
    (D.comp (T).symm.toLinearEquiv.toLinearMap)).toContinuousLinearMap
  have j (v : 𝔤) : S (T v) = T (D v) := by
    change T (D ((T).symm (T v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨S,?_,j⟩
  intro v
  ext u
  obtain ⟨w,rfl⟩ := (T).surjective u
  change bracketOp ((T).symm (S (T v))) (S (T w)) = S (bracketOp v (T w))
  rw [j,j,ContinuousLinearEquiv.symm_apply_apply,bracketOp_eq,bracketOp_eq,j,l]

theorem integrate_equiv (D : 𝔤 ≃ₗ[ℝ] 𝔤) (l : ∀ v w, ⁅D v, D w⁆ = D ⁅v, w⁆) :
    ∃ g : X ≃ₜ* X, ContMDiff I I ∞ g ∧ ContMDiff I I ∞ g.symm ∧
      ∀ v, mfderiv I I g 1 v = mulInvariantVectorField (D v) (g 1) := by
  obtain ⟨S,s,j⟩ := transport D.toLinearMap l
  obtain ⟨A,a,k⟩ := transport D.symm.toLinearMap (by
    intro v w
    change ⁅D.symm v,D.symm w⁆ = D.symm ⁅v,w⁆
    apply D.injective
    rw [← l,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply])
  change ∀ v, S (T v) = T (D v) at j
  change ∀ v, A (T v) = T (D.symm v) at k
  obtain ⟨g,c,p⟩ := integrate s
  obtain ⟨h,d,q⟩ := integrate a
  have i : A*S = 1 := by
    ext x
    obtain ⟨v,rfl⟩ := (T).surjective x
    change A (S (T v)) = T v
    rw [j,k,LinearEquiv.symm_apply_apply]
  have r : S*A = 1 := by
    ext x
    obtain ⟨v,rfl⟩ := (T).surjective x
    change S (A (T v)) = T v
    rw [k,j,LinearEquiv.apply_symm_apply]
  let e : X ≃ₜ* X := {
    toFun := g, invFun := h, left_inv := cancel_hom q p i,
    right_inv := cancel_hom p q r, map_mul' := map_mul g,
    continuous_toFun := c.continuous, continuous_invFun := d.continuous }
  refine ⟨e,c,d,fun v => ?_⟩
  have t := p.derivative v
  rw [j,ContinuousLinearEquiv.symm_apply_apply] at t
  exact t

end Integration
end Horizontal
end
end LiYau
