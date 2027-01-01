/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Transport

/-! # Transport along long arcs in the ideal and the Cartan subalgebra -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
open Weighted LiYau.Rotation
variable {N : ℕ} {L R : E →L[ℝ] E →L[ℝ] E} (W : Weights (layers L N))
variable {F G : ℝ → E → X} {J M K : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E} {u : E} {ρ C D : ℝ}

open NormedSpace
open Large (Line)
variable {U Y : Submodule ℝ E} {O : E →L[ℝ] E →L[ℝ] E}
local notation "adG" => adjointDerivative I X
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {a₁ a₂ a₃ b₁ b₂ : E}
omit [Fintype ι]

variable (h : Compatible (adjointDerivative I X) O R U Y)
  (eq : L = shadow O R)
  (nil : tower L (N + 1) = ⊥)
  (sub : ∀ v ∈ U, ∀ w ∈ U, adjointDerivative I X v w ∈ U)
include h eq nil

omit [I.Boundaryless] in
theorem ideal_action {v : E} (i : v ∈ Y) (a : E) (p : r ≠ 0)
    (e : Ad I x = exp ((r⁻¹ * t) • adG (exp (R a) v))) :
    Carry W I R Y r x a a (drift W v t r) := by
  intro w j
  rw [← drift_scale W nil _ _ p,e,frame_apply,frame_apply,← drift_scale W nil _ _ p]
  have z : Preserves (L v) Y := fun w _ => eq.symm ▸ h.range v w
  refine ⟨z.flow _ _ j, ?_⟩
  rw [congrArg (fun M : E →L[ℝ] E →L[ℝ] E => M v) eq]
  exact h.ideal_exp a i j _

theorem ideal_arc {v : E} (i : v ∈ Y) (a : E)
    (g : Line ((T).symm (exp (R a) v)) γ) (p : r ≠ 0) (t : ℝ) :
    Carry W I R Y r (γ (r⁻¹*t)) a a (drift W v t r) ∧
    Carry W I R Y r (γ (r⁻¹*t))⁻¹ a a (drift W v (-t) r) := by
  refine ⟨ideal_action W h eq nil i a p (g.ad_exp _),ideal_action W h eq nil i a p ?_⟩
  rw [mul_neg]
  exact line_inverse g _

include sub

omit [I.Boundaryless] in
theorem cartan_action {v : E} (i : v ∈ U) (p : r ≠ 0)
    (e : Ad I x = exp ((r⁻¹ * t) • adG v)) :
    Shift W I R U r x ((r⁻¹*t) • v) (drift W v t r) ∧
    ∀ a, Carry W I R Y r x a (a+(r⁻¹*t) • v) (drift W v t r) := by
  have b (a w : E) : Ad I x (frame W R r a w) =
      frame W R r (a+(r⁻¹*t) • v) (drift W v t r w) := by
    rw [e,frame_apply,frame_apply,← drift_scale W nil _ _ p,h.cartan_exp _ i,← eq]
  have m : Preserves (L v) U := by
    intro w j
    rw [eq,shadow_apply,h.fixed _ _ i,h.fixed _ _ j,sub_zero,add_zero]
    rw [h.2.1 v i]
    exact sub v i w j
  have z : Preserves (L v) Y := fun w _ => eq.symm ▸ h.range v w
  refine ⟨⟨fun w j => ?_,b⟩,fun a w j => ⟨?_,b a w⟩⟩
  · rw [← drift_scale W nil _ _ p];exact m.flow _ _ j
  · rw [← drift_scale W nil _ _ p];exact z.flow _ _ j


theorem cartan_arc {v : E} (i : v ∈ U) (g : Line ((T).symm v) γ) (p : r ≠ 0) (t : ℝ) :
    Shift W I R U r (γ (r⁻¹*t)) ((r⁻¹*t) • v) (drift W v t r) ∧
    Shift W I R U r (γ (r⁻¹*t))⁻¹ (-((r⁻¹*t) • v)) (drift W v (-t) r) ∧
    ∀ a, Carry W I R Y r (γ (r⁻¹*t)) (a-(r⁻¹*t) • v) a (drift W v t r) ∧
      Carry W I R Y r (γ (r⁻¹*t))⁻¹ a (a-(r⁻¹*t) • v) (drift W v (-t) r) := by
  obtain ⟨b,c⟩ := cartan_action W h eq nil sub i p (t:=t) (x:=γ (r⁻¹*t)) (g.ad_exp _)
  have e := cartan_action W h eq nil sub i p (t:=-t) (x:=(γ (r⁻¹*t))⁻¹)
    (by rw [mul_neg];exact line_inverse g _)
  rw [mul_neg,neg_smul] at e
  refine ⟨b,e.1,fun a => ⟨?_,by rw [sub_eq_add_neg];exact e.2 a⟩⟩
  simpa only [sub_add_cancel] using c (a-(r⁻¹*t) • v)

end Blow
end
end LiYau.Horizontal
