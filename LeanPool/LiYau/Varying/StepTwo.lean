/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.StepRank

/-! # Interior estimates at every step-two point, including rank-changing points -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ}

open Bochner
variable [Fintype ι]
local notation "H" => (ι → ℝ)
local notation "D" => (ι → ℝ) × E
local notation "K" => 𝓘(ℝ,(ι → ℝ) × E)

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem unpad {β : Type*} [Fintype β] {B : ι ⊕ β → E → ℝ}
    (j : ∀ i, B (.inl i) = A i) (h : InteriorAt (pad V) B x) : InteriorAt V A x := by
  have a := pad_agrees (β:=β) V
  have e (y z : E) : duration (pad (β:=β) V) y z = duration V y z := by
    unfold duration
    congr 1
    ext r
    exact ⟨fun q => a.restrict q (fun _ _ _ _ => mem_univ _),
      fun q => a.extend q (fun _ _ _ _ => mem_univ _)⟩
  have f (t y r) : travelCylinder (pad (β:=β) V) t y r = travelCylinder V t y r := by
    simp only [travelCylinder,e]
  obtain ⟨r,C,p,q,k⟩ := h
  refine ⟨r,C,p,q,?_⟩
  filter_upwards [k] with y hy
  intro t R l g w
  have m := hy t R l g w
  rw [f,a.caloric isOpen_univ (fun _ _ i => congrFun (j i) _) (fun _ _ => mem_univ _)] at m
  intro c n s hs
  have v := m c n s hs
  rwa [a.first (mem_univ y)] at v

theorem step_two (b : StepTwo V x) (h : ∀ i, ContDiff ℝ ∞ (A i)) :
    InteriorAt V A x := by
  let B : ι ⊕ ι → E → ℝ := Sum.elim A (fun _ => 0)
  have f (i) : ContDiff ℝ ∞ (B i) := by
    rcases i with i|i
    · exact h i
    exact contDiff_const
  have g (i) : ContDiff ℝ ∞ (fun z : (E × ℝ) × (D) =>
      ((liftFields V z.1 i).val z.2 : D)) := lift_smooth V i
  refine unpad (B:=B) (fun _ => rfl) (limit univ_mem g (limit_rank b) f
    (plane V) (plane_smooth V) (fun z a _ => ⟨lift_zoom V _,?_⟩))
  simp [plane]
end
end LiYau.Varying
