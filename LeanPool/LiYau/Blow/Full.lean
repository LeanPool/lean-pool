/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Rank
public import LeanPool.LiYau.Blow.ReachArc
public import LeanPool.LiYau.Blow.Criterion

/-! # Full-rank charts in the presence of a rotational modification -/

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
variable {δ : ℝ → ℝ → X} {ξ : ℝ → E}

variable (ctrl : ControlDistance V)
  (h : Modification (adjointDerivative I X) R U Y)
  (eq : L = shadow (adjointDerivative I X) R)
  (nil : tower L (N + 1) = ⊥)
  (sub : ∀ v ∈ U, ∀ w ∈ U, adjointDerivative I X v w ∈ U)
include ctrl h eq nil

include sub

theorem reach_full :
    ∃ A B, IdealReach V W R Y A ∧ CartanReach V W R U B ∧ A+B = 1 := by
  let l : E →L[ℝ] ℝ := 0
  have p : AdditiveClass (CartanReach V W R U) := by
    refine ⟨?_,fun a b => CartanReach.add a b⟩
    simpa [l] using cartan_first W ctrl (Compatible.plain h) eq nil sub (U.zero_mem) l
  have q : AdditiveClass (IdealReach V W R Y) := by
    refine ⟨?_,fun a b => IdealReach.add a b⟩
    simpa [l] using ideal_first W ctrl (Compatible.plain h) eq nil (Y.zero_mem) l
  apply decompose p q
  have sk : ∀ v w, L v w = - L w v := eq.symm ▸ shadow_skew (adjoint_skew I X) R
  have jac : ∀ i, Rotation.Derivation L (L i) :=
    eq.symm ▸ h.jacobi (adjoint_skew I X) (ad_derivation I X)
  apply mixed_generates W nil sk jac h.cover
  · exact fun v i l => cartan_first W ctrl (Compatible.plain h) eq nil sub i l
  · exact fun v i l => ideal_first W ctrl (Compatible.plain h) eq nil i l
  · exact fun v i => down_closed p W v fun _ a =>
      cartan_drift W ctrl (Compatible.plain h) eq nil sub i a
  intro v w j
  obtain ⟨x,i,y,k,rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ Y by rw [h.cover];trivial)
  rw [down_add]
  exact (directions q).add_mem
    (down_closed q W x (fun _ a => cross_drift W ctrl (Compatible.plain h) eq nil sub i a) w j)
    (down_closed q W y (fun _ a => ideal_drift W ctrl (Compatible.plain h) eq nil k a) w j)

theorem atlas : ∃ F ρ C, Atlas V W F ρ C := by
  obtain ⟨A,B,⟨J,M,d,e,j⟩,⟨G,K,D₁,b,f,g,s⟩,l⟩ := reach_full W ctrl h eq nil sub
  obtain ⟨F,k⟩ := j 0
  have a : ∀ v, Rotation.Derivation L (R v) := eq.symm ▸ h.rotation
  refine ⟨_,criterion W a h.bounded ?_ (fun r u => (k.regular r u).mul (g.regular r u))
    (d.mul b).diff (by rw [b.adj_zero,one_mul,e,f,l]) ?_ (k.product_cost g)⟩
  · filter_upwards [k.center,g.center] with r i l
    rw [Pi.mul_apply,i,l,one_mul]
  filter_upwards [k.law,g.law,s] with z i u v p
  obtain ⟨_,k₁,_⟩ := i p
  obtain ⟨m,g₁,_⟩ := u p
  obtain ⟨w,c⟩ := v p
  have t : Ad I (G z.1 z.2)⁻¹ * frame W R z.1 0 = frame W R z.1 w * D₁ z := by
    ext x
    simpa only [zero_add] using! c.2 0 x
  have q : frame W R z.1 w * K z = frame W R z.1 0 * K z := by
    ext x
    change exp (R w) (scale W z.1 (K z x)) = exp (R 0) (scale W z.1 (K z x))
    rw [h.fix _ (m x),h.fix _ (m x)]
  refine ⟨w,?_⟩
  rw [← mul_assoc,show exp (R w) * scale W z.1 = frame W R z.1 w from rfl,
    mul_add,q,← mul_assoc,← t,mul_assoc]
  exact k₁.mul g₁

end Blow
end
end LiYau.Horizontal
