/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Partial
public import LeanPool.LiYau.Blow.Full
public import LeanPool.LiYau.Lie.Levi

/-! # Rank of the radical words modulo the lifted perfect part -/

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
variable {U Y : Submodule ℝ E}
local notation "adG" => adjointDerivative I X
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {α β : ℝ → E} {D₁ : ℝ × E → E →L[ℝ] E}

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable {D₀ : Type*} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  {q : E →L[ℝ] D₀} {j : D₀ →L[ℝ] E} {C₀ : E →L[ℝ] D₀}

open LiYau.Levi

variable (ctrl : ControlDistance V)
    (h : Modification (model (adjointDerivative I X) q j) R (enlarged q j U) Y)
    (eq : L = shadow (model (adjointDerivative I X) q j) R)
    (nil : tower L (N + 1) = ⊥)
    (sub : ∀ v ∈ U, ∀ w ∈ U, adjointDerivative I X v w ∈ U)
    (cen : U ≤ central (adjointDerivative I X) q j) (k : ∀ y ∈ Y, q y = 0)
    (r₀ : ∀ x, q (j x) = x) (triv : ∀ x, R (j x) = 0)
    (sk : ∀ x y, L x y = -L y x) (jac : ∀ x, Rotation.Derivation L (L x))
    (m : ∀ x ∈ U, model (adjointDerivative I X) q j x = adjointDerivative I X x)
include ctrl h eq nil sub cen k r₀ triv sk jac m

theorem normal_reach :
    ∃ (A B : Op) (C : E →L[ℝ] D₀), IdealReach V W R Y A ∧ CartanReach V W R U B ∧
      A+B+(W.normalized N 0).comp (j.comp C) = 1 := by
  have b : U ≤ enlarged q j U := by
    intro x i
    change normal q j x ∈ U
    rwa [normal_fix (cen i).1]
  have c : Compatible adG (model adG q j) R U Y := by
    refine ⟨⟨_,b,h⟩,m,fun x i y l => ?_⟩
    rw [model_apply,normal_fix (k _ i),normal_fix (k _ l)]
  let l : E →L[ℝ] ℝ := 0
  have p : AdditiveClass (CartanReach V W R U) := by
    refine ⟨?_,fun a b => CartanReach.add a b⟩
    simpa [l] using cartan_first W ctrl c eq nil sub (U.zero_mem) l
  have d : AdditiveClass (IdealReach V W R Y) := by
    refine ⟨?_,fun a b => IdealReach.add a b⟩
    simpa [l] using ideal_first W ctrl c eq nil (Y.zero_mem) l
  have z (x) : L (j x) = 0 := by
    ext y
    have e : normal q j (j x) = 0 := by rw [normal_apply,r₀,sub_self]
    have w : j x ∈ enlarged q j U := by change normal q j (j x) ∈ U;rw [e];exact U.zero_mem
    rw [eq,shadow_apply,h.fixed _ _ w,triv,model_apply,e]
    simp
  apply central_frame W p d nil sk jac h.cover z
  · exact fun v i l => cartan_first W ctrl c eq nil sub i l
  · exact fun v i l => ideal_first W ctrl c eq nil i l
  · exact fun v i => down_closed p W v fun _ a => cartan_drift W ctrl c eq nil sub i a
  · exact fun v i => down_closed d W v fun _ a => cross_drift W ctrl c eq nil sub i a
  · exact fun v i => down_closed d W v fun _ a => ideal_drift W ctrl c eq nil i a


theorem normal_family (stable : ∀ g : X, ∀ w ∈ Y, Ad I g w ∈ Y) :
    ∃ (F : ℝ → E → X) (J : ℝ × E → Op) (C : E →L[ℝ] D₀),
      (∀ᶠ r in 𝓝 (0:ℝ), F r 0 = 1) ∧ (∀ r u, ContMDiffAt 𝓘(ℝ,E) I 1 (F r) u) ∧
      (∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
        ∃ s ≤ D*z.1⁻¹, Travel V 1 (F z.1 z.2) s) ∧
      ContinuousAt J (0,0) ∧ J (0,0)+(W.normalized N 0).comp (j.comp C) = 1 ∧
      ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
        ∃ w, Body I (F z.1) z.2 (frame W R z.1 w * J z) ∧
          ∀ v, q ((frame W R z.1 w * J z) v) = 0 := by
  obtain ⟨A,B,C,⟨J,M,d,e,l⟩,⟨G,K,D₁,b,f,g,s⟩,a⟩ :=
    normal_reach W ctrl h eq nil sub cen k r₀ triv sk jac m
  obtain ⟨F,y⟩ := l 0
  obtain ⟨_,i,h₁⟩ := (show Compatible adG (model adG q j) R U Y by
    refine ⟨⟨_,?_,h⟩,m,fun x i y l => ?_⟩
    · intro v n
      change normal q j v ∈ U
      rwa [normal_fix (cen n).1]
    rw [model_apply,normal_fix (k _ i),normal_fix (k _ l)]).1
  refine ⟨fun r u => F r u * G r u,_,C,?_,fun r u => (y.regular r u).mul (g.regular r u),
    y.product_cost g,(d.mul b).diff,by rw [b.adj_zero,one_mul,e,f,a],?_⟩
  · filter_upwards [y.center,g.center] with r i l
    rw [i,l,one_mul]
  filter_upwards [y.law,g.law,s] with z n v o p
  obtain ⟨z₀,k₁,_⟩ := n p
  obtain ⟨m₀,g₁,_⟩ := v p
  obtain ⟨w,c⟩ := o p
  have t : Ad I (G z.1 z.2)⁻¹ * frame W R z.1 0 = frame W R z.1 w * D₁ z := by
    ext x
    simpa only [zero_add] using! c.2 0 x
  have q₀ : frame W R z.1 w * K z = frame W R z.1 0 * K z := by
    ext x
    change exp (R w) (scale W z.1 (K z x)) = exp (R 0) (scale W z.1 (K z x))
    rw [h₁.fix _ (i (m₀ x)),h₁.fix _ (i (m₀ x))]
  refine ⟨w,?_⟩
  rw [mul_add,q₀,← mul_assoc,← t,mul_assoc]
  refine ⟨k₁.mul g₁,fun x => ?_⟩
  change q (Ad I (G z.1 z.2)⁻¹ (frame W R z.1 0 (J z x)) + frame W R z.1 0 (K z x)) = 0
  simp only [frame_apply,map_zero,NormedSpace.exp_zero,map_add]
  change q (Ad I (G z.1 z.2)⁻¹ (scale W z.1 (J z x))) + q (scale W z.1 (K z x)) = 0
  rw [k _ (stable _ _ (z₀ x)),(cen (m₀ x)).1,zero_add]

end Blow
end
end LiYau.Horizontal
