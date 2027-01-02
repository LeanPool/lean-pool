/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Grid.Matrix

/-!
# General linear group internally
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Matrix

universe u v w

/-- The internal object of general linear groups on `I` over `R`. -/
@[internal] def HGL (I : Obj) (R : Type*) [HIdx I] [Semiring R] : Obj :=
  ★ᵢ[I](GL I R)

variable {I : Obj} {R : Type*} [HIdx I] [Semiring R]

/-- The internal matrix underlying an element `g` of the general linear group. -/
@[internal] def hm (g : HGL I R) : HMatrix I I R := ★ᵢ[I](g.val)

namespace HGL
instance : One (HGL I R) := ⟨★ᵢ[I](1)⟩
instance : Mul (HGL I R) := ⟨fun a b => ★ᵢ[I](a*b)⟩
instance : Inv (HGL I R) := ⟨fun a => ★ᵢ[I](a⁻¹)⟩

instance : Group (HGL I R) where
  mul_assoc := by standardize; exact mul_assoc
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  npow k a := ★ᵢ[I](a ^ k)
  npow_zero := by standardize; exact pow_zero
  npow_succ k := by standardize; exact (pow_succ · k)
  div a b := ★ᵢ[I](a / b)
  div_eq_mul_inv := by standardize; exact div_eq_mul_inv
  zpow k a := ★ᵢ[I](a ^ k)
  zpow_zero' := by standardize; exact zpow_zero
  zpow_succ' k := by standardize; exact DivInvMonoid.zpow_succ' k
  zpow_neg' k := by standardize; exact DivInvMonoid.zpow_neg' k
  inv_mul_cancel := by standardize; exact inv_mul_cancel

end HGL

theorem hm_injective : Function.Injective (hm (I := I) (R := R)) := by
  intro x y
  standardize
  exact Units.ext

@[simp] theorem hm_one : hm (1 : HGL I R) = 1 := by standardize; rfl
theorem hm_mul (x y : HGL I R) : hm (x*y) = hm x * hm y := by standardize; rfl

example : Legal (fun (I : Obj.{0}) [HIdx I] (x : HGL I R) => hm (x⁻¹*x)) := by legal

end OAI.NumberTheory.RankCircuits.NSA
