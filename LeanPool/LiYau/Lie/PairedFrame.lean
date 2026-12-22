/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.SmoothFlow
public import LeanPool.LiYau.Lie.FamilyConjugate

/-! # Simultaneous exponential coordinates for a bracket-preserving linear map -/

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


/-- The bracket-intertwining condition for the frame map. -/
def Preserves (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X] [ChartedSpace H X]
    [Group X] [LieGroup I ∞ X] (S : E →L[ℝ] E) : Prop :=
  ∀ v : GroupLieAlgebra I X, bracketOp ((tangentSpaceCastModel I (1:X)).symm
    (S (tangentSpaceCastModel I (1:X) v))) * S = S * bracketOp v

/-- Two coordinate maps with body derivatives related by the frame map. -/
structure Pair (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (S A : Op) (P Q : E → X) : Prop where
  p : P 0 = 1
  q : Q 0 = 1
  left : ContMDiff 𝓘(ℝ,E) I ∞ P
  right : ContMDiff 𝓘(ℝ,E) I ∞ Q
  start : Body I P 0 A
  law : ∀ z, ∃ B : Op, Body I P z B ∧ Body I Q z (S * B)
  adj : ∀ z, Ad I (Q z)⁻¹ * S = S * Ad I (P z)⁻¹

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem Pair.mul (a : Pair I S A P Q) (b : Pair I S B F G) :
    Pair I S (A+B) (fun u => P u * F u) (fun u => Q u * G u) := by
  refine ⟨by simp [a.p,b.p],by simp [a.q,b.q],a.left.mul b.left,a.right.mul b.right,?_,?_,?_⟩
  · have l := a.start.mul b.start
    rw [b.p,inv_one,Ad_one] at l
    exact l
  · intro z
    obtain ⟨C,p,q⟩ := a.law z
    obtain ⟨D,f,g⟩ := b.law z
    refine ⟨_,p.mul f,?_⟩
    change Body I _ _ (S * (Ad I (F z)⁻¹ * C + D))
    rw [mul_add,← mul_assoc,← b.adj,mul_assoc]
    exact q.mul g
  intro z
  have l (x y : X) : Ad I (x*y) = Ad I x * Ad I y := by ext w; exact Ad_mul ..
  rw [mul_inv_rev,mul_inv_rev,l,l,mul_assoc,a.adj,← mul_assoc,b.adj,mul_assoc]

theorem adj_pair (l : Preserves I X S) (a : Line v γ)
    {β : ℝ → X} (b : Line ((T).symm (S (T v))) β) (s : ℝ) :
    Ad I (β s)⁻¹ * S = S * Ad I (γ s)⁻¹ := by
  let L := bracketOp v
  have x := transport_exp (f:=Ad I ∘ β) convex_univ isOpen_univ
    (mem_univ _) (mem_univ s) (l v) (by rw [Function.comp_apply,b.1,Ad_one];rfl)
    (fun t _ => derivative_Ad _ (b.2 t))
  have y := transport_exp (f:=Ad I ∘ γ) convex_univ isOpen_univ
    (mem_univ _) (mem_univ s) (show L*1 = 1*L by simp)
    (by rw [Function.comp_apply,a.1,Ad_one];rfl) (fun t _ => derivative_Ad _ (a.2 t))
  rw [mul_one,one_mul] at y
  change Ad I (β s) * S = S * NormedSpace.exp (s • L) at x
  rw [← y,Function.comp_apply] at x
  have k (z w : X) : Ad I (z*w) = Ad I z * Ad I w := by ext v;exact Ad_mul ..
  have g := congrArg (fun A => Ad I (β s)⁻¹ * A * Ad I (γ s)⁻¹) x
  rw [← mul_assoc,← k,inv_mul_cancel,show Ad I (1:X) = 1 from Ad_one I X,one_mul,mul_assoc,
    mul_assoc,
    ← k,mul_inv_cancel,show Ad I (1:X) = 1 from Ad_one I X,mul_one] at g
  exact g.symm

theorem basic (l : Preserves I X S) (v : GroupLieAlgebra I X) (c : E →L[ℝ] ℝ) :
    ∃ P Q, Pair (X:=X) I S (c.smulRight (T v)) P Q := by
  let w := (T).symm (S (T v))
  obtain ⟨γ,h⟩ := line_exists v
  obtain ⟨β,j⟩ := line_exists w
  have i {z : GroupLieAlgebra I X} {α : ℝ → X} (k : Line z α) (u : E) :
      Body I (α ∘ c) u (c.smulRight (T z)) := by
    simpa [Function.comp_def] using Moves.body (p:=u) c 1 (k.2 (1*c u))
  refine ⟨γ ∘ c,β ∘ c,by simp [h.1],by simp [j.1],
    (line_smooth h).comp c.contDiff.contMDiff,(line_smooth j).comp c.contDiff.contMDiff,
    i h 0,fun u => ⟨_,i h u,?_⟩,fun u => adj_pair l h j (c u)⟩
  have e : S * c.smulRight (T v) = c.smulRight (T w) := by
    ext x
    change S (c x • T v) = c x • T w
    rw [map_smul,show T w = S (T v) from (T).apply_symm_apply _]
  rw [e]
  exact i j u

end Integration
end Horizontal
end
end LiYau
