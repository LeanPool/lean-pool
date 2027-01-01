/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Reach

/-! # Generating the ideal and Cartan families by long arcs -/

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

variable {α β : ℝ → E} {D₁ : ℝ × E → E →L[ℝ] E}

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable {δ : ℝ → ℝ → X} {ξ : ℝ → E}

variable (ctrl : ControlDistance V)
  (h : Compatible (adjointDerivative I X) O R U Y)
  (eq : L = shadow O R)
  (nil : tower L (N + 1) = ⊥)
  (sub : ∀ v ∈ U, ∀ w ∈ U, adjointDerivative I X v w ∈ U)
include ctrl h eq nil

omit ctrl eq nil [I.Boundaryless] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem bounded_orbit (v : E) (α : ℝ → E) : ∃ B, ∀ r, ‖exp (R (α r)) v‖ ≤ B := by
  obtain ⟨B,_,k⟩ := h.bounded
  exact ⟨B*‖v‖,fun r => ((exp (R (α r))).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (k _) (norm_nonneg _))⟩

theorem ideal_first {v : E} (i : v ∈ Y) (l : E →L[ℝ] ℝ) :
    IdealReach V W R Y (l.smulRight (W.normalized N 0 v)) := by
  refine ⟨_,_,limit_line W v l,rfl,fun α => ?_⟩
  choose δ g using (fun r => Large.line_exists ((T).symm (exp (R (α r)) v)))
  exact ⟨_,word_line W ctrl v i (bounded_orbit h v α) g (fun _ => rfl)
    (fun r p t => (ideal_arc W h eq nil i _ (g r) p.ne' t).2) l⟩

theorem ideal_drift {v : E} (i : v ∈ Y) (a : IdealReach V W R Y A) (t : ℝ) :
    IdealReach V W R Y (drift W v t 0 * A) := by
  refine a.conjugate v t (fun α => ?_)
  choose δ g using (fun r => Large.line_exists ((T).symm (exp (R (α r)) v)))
  exact ⟨α,_,cheap_line ctrl (bounded_orbit h v α) g t,
    fun r p => ideal_arc W h eq nil i _ (g r) p.ne' t⟩

include sub

theorem cartan_first {v : E} (i : v ∈ U) (l : E →L[ℝ] ℝ) :
    CartanReach V W R U (l.smulRight (W.normalized N 0 v)) := by
  obtain ⟨γ,g⟩ := Large.line_exists ((T).symm v)
  have k := word_line W ctrl v i (ξ:=fun _ => v) (δ:=fun _ => γ) (α:=0)
    ⟨‖v‖,fun _ => le_rfl⟩ (fun _ => g) (fun _ => (h.fix _ i).symm)
    (fun r p t => (cartan_arc W h eq nil sub i g p.ne' t).2.1.carry h _) l
  exact ⟨_,_,_,limit_line W v l,rfl,k,Eventually.of_forall fun z p =>
    ⟨_,(cartan_arc W h eq nil sub i g p.ne' (l z.2)).2.1⟩⟩

theorem cartan_drift {v : E} (i : v ∈ U) (a : CartanReach V W R U A) (t : ℝ) :
    CartanReach V W R U (drift W v t 0 * A) := by
  obtain ⟨γ,g⟩ := Large.line_exists ((T).symm v)
  have c := cheap_line ctrl (ξ:=fun _ => v) (δ:=fun _ => γ)
    ⟨‖v‖,fun _ => le_rfl⟩ (fun _ => g) t
  refine a.conjugate v t h c (fun r p => ?_)
  obtain ⟨d,e,_⟩ := cartan_arc W h eq nil sub i g p.ne' t
  exact ⟨_,_,d,e⟩

theorem cross_drift {v : E} (i : v ∈ U) (a : IdealReach V W R Y A) (t : ℝ) :
    IdealReach V W R Y (drift W v t 0 * A) := by
  obtain ⟨γ,g⟩ := Large.line_exists ((T).symm v)
  have c := cheap_line ctrl (ξ:=fun _ => v) (δ:=fun _ => γ)
    ⟨‖v‖,fun _ => le_rfl⟩ (fun _ => g) t
  exact a.conjugate v t fun α => ⟨fun r => α r - (r⁻¹*t) • v,_,c,
    fun r p => (cartan_arc W h eq nil sub i g p.ne' t).2.2 _⟩

end Blow
end
end LiYau.Horizontal
