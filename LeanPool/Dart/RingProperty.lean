/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.Algebra.Field.IsField
public import LeanPool.Dart.Attributes -- shake: keep

/-! # Ring Property -/

@[expose] public section

universe u

namespace DartLean

/-- `RingProperty` encodes a ring property. This includes a predicate defining the property, and
a proof that it is preserved under ring isomorphism.

In contradiction to the convention taken by DaRT, by default we follow the mathlib convention
that non-symmetric ring properties are stated for the left- property. -/
structure RingProperty where
  /-- The underlying predicate on rings equipped with their ring structures. -/
  toPred (R : Type u) [Ring R] : Prop
  well_defined {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S) (h : toPred R) : toPred S

/-- A ring property invariant under passage to the opposite ring. -/
structure SymmetricRingProperty extends RingProperty where
  /-- We only need to show one direction to establish the bi-implication, see
  `SymmetricRingProperty.symmetric_iff` below. -/
  symmetric {R : Type u} [Ring R] (h : toPred R) : toPred Rᵐᵒᵖ

namespace RingProperty

/-- The left-handed reading of a ring property. -/
abbrev left (P : RingProperty) (R : Type u) [Ring R] := P.toPred R
/-- The left-handed predicate evaluated on the opposite ring. -/
abbrev right (P : RingProperty) (R : Type u) [Ring R] := P.toPred Rᵐᵒᵖ

theorem left_iff_right_op {P : RingProperty} (R : Type u) [Ring R] : P.left R ↔ P.right Rᵐᵒᵖ :=
  ⟨fun h ↦ P.well_defined (RingEquiv.opOp R) h, fun h ↦ P.well_defined (RingEquiv.opOp R).symm h⟩

theorem right_iff_left_op {P : RingProperty} (R : Type u) [Ring R] : P.right R ↔ P.left Rᵐᵒᵖ := by
  rfl

theorem right_op_of_left {P : RingProperty} (R : Type u) [Ring R] (h : P.left R) : P.right Rᵐᵒᵖ :=
  left_iff_right_op R |>.mp h

theorem left_iff_right_of_isMulCommutative {P : RingProperty} {R : Type u} [Ring R] (h :
    IsMulCommutative R) :
    P.left R ↔ P.right R :=
  let : CommRing R := IsMulCommutative.instCommRing
  ⟨fun h ↦ P.well_defined (RingEquiv.toOpposite _) h, fun h ↦ P.well_defined (RingEquiv.toOpposite
    _).symm h⟩

theorem right_of_isMulCommutative {P : RingProperty} {R : Type u} [Ring R] (h₁ : IsMulCommutative
    R) (h₂ : P.left R) :
    P.right R :=
  left_iff_right_of_isMulCommutative h₁ |>.mp h₂

end RingProperty

/-- `RingPropertyULifts P P` asserts that the the ring property `P` is invariant under `ULift`.

The property appears twice because `P_n.{v}` and `P_n.{max v w}` are in different universes -/
abbrev RingPropertyULifts.{v, w} (P : RingProperty.{v}) (Q : RingProperty.{max v w}) : Prop :=
  ∀ {R : Type v} [Ring R], Q.left (ULift.{w} R) ↔ P.left R

theorem RingPropertyULifts.mp.{v, w} {P : RingProperty.{v}} {Q : RingProperty.{max v w}}
    (h : RingPropertyULifts P Q) {R : Type v} [Ring R] : Q.left (ULift.{w} R) → P.left R :=
  h.1

theorem RingPropertyULifts.mpr.{v, w} {P : RingProperty.{v}} {Q : RingProperty.{max v w}}
    (h : RingPropertyULifts P Q) {R : Type v} [Ring R] : P.left R → Q.left (ULift.{w} R) :=
  h.2

namespace SymmetricRingProperty

instance : Coe SymmetricRingProperty RingProperty := ⟨toRingProperty⟩

instance : DFunLike SymmetricRingProperty (Type u)
    (fun (R : Type u) => [Ring R] → Prop) where
  coe p := p.toPred
  coe_injective := fun u v h => by
    have := SymmetricRingProperty.mk.injEq ⟨u.toPred, u.well_defined⟩ u.symmetric
      ⟨v.toPred, v.well_defined⟩ v.symmetric
    simp [this, h]

@[simp]
theorem coe_apply (R : Type*) [Ring R] (P : SymmetricRingProperty) :
    P R = P.toPred R :=
  rfl

theorem symmetric_iff (R : Type*) [Ring R] (P : SymmetricRingProperty) :
    P.toPred R ↔ P.toPred Rᵐᵒᵖ := by
  refine ⟨fun h ↦ P.symmetric h, fun h ↦ ?_⟩
  apply P.well_defined (RingEquiv.opOp _).symm
  exact P.symmetric h

theorem symmetric_iff' (R : Type*) [Ring R] (P : SymmetricRingProperty) : P R ↔ P Rᵐᵒᵖ :=
  symmetric_iff R P

theorem of_left_or_right_imp {R : Type u} [Ring R] {P₁ : RingProperty} {P₂ :
    SymmetricRingProperty} (h : ∀ (S : Type u) [Ring S], P₁.left S → P₂ S) :
    P₁.left R ∨ P₁.right R → P₂ R := by
  grind [symmetric_iff']

theorem imp_left_and_right {R : Type u} [Ring R] {P₁ : RingProperty} {P₂ : SymmetricRingProperty}
    (h : ∀ (S : Type u) [Ring S], P₂ S → P₁.left S) :
      P₂ R → P₁.left R ∧ P₁.right R :=
  fun h' ↦ ⟨h _ h', h _ (symmetric_iff _ _ |>.mp h')⟩

/-- Build a symmetric property from a property forcing commutativity. -/
abbrev ofIsMulCommutative (P : RingProperty)
    (hcomm : ∀ {R : Type u} [Ring R], P.toPred R → IsMulCommutative R) :
    SymmetricRingProperty where
  toRingProperty := P
  symmetric {R} _ h :=
    let := @IsMulCommutative.instCommRing R _ (hcomm h)
    P.well_defined (RingEquiv.toOpposite R) h

/-- Helper to state symmetric ring properties that are specifically for commutative rings. -/
abbrev ofCommRingProperty (pred : ∀ (R : Type u) [CommRing R], Prop)
    (hwelldef : ∀ {R S : Type u} [CommRing R] [CommRing S] (_ : R ≃+* S) (_ : pred R), pred S) :
    SymmetricRingProperty where
  toPred R := ∃ (_ : IsMulCommutative R),
    letI : CommRing R := IsMulCommutative.instCommRing
    pred R
  well_defined {R S} _ _ φ h := by
    obtain ⟨hcomm, h⟩ := h
    let := @IsMulCommutative.instCommRing R _ hcomm
    have hcommS : IsMulCommutative S := φ.toMulEquiv.surjective.isMulCommutative
    let : CommRing S := IsMulCommutative.instCommRing
    exact ⟨hcommS, hwelldef φ h⟩
  symmetric {R} _ h := by
    obtain ⟨hcomm, h⟩ := h
    let := @IsMulCommutative.instCommRing R _ hcomm
    exact ⟨CommMagma.to_isCommutative, hwelldef (RingEquiv.toOpposite R) h⟩

/-- Helper to state symmetric ring properties that are specifically for fields. -/
abbrev ofFieldProperty (pred : ∀ (R : Type u) [Field R], Prop)
    (hwelldef : ∀ {R S : Type u} [Field R] [Field S] (_ : R ≃+* S) (_ : pred R), pred S) :
    SymmetricRingProperty where
  toPred R := ∃ (h : IsField R),
    letI := h.toField
    pred R
  well_defined {R S} _ _ φ h := by
    obtain ⟨hi, h⟩ := h
    have hiS := φ.symm.toMulEquiv.isField hi
    let := hi.toField
    let := hiS.toField
    exact ⟨hiS, hwelldef φ h⟩
  symmetric {R} _ h := by
    obtain ⟨hi, h⟩ := h
    let := hi.toField
    have hiop := (RingEquiv.toOpposite R).symm.toMulEquiv.isField hi
    let := hiop.toField
    exact ⟨hiop, hwelldef (RingEquiv.toOpposite R) h⟩

end SymmetricRingProperty

end DartLean
