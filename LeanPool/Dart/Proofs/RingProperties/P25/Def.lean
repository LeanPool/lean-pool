/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P24.Def

/-! # Database of Ring Theory property 000025 -/

@[expose] public section

universe u

namespace DartLean

namespace P25

open MulOpposite

/-- "lift/rad": idempotents of `R ⧸ J(R)` lift to idempotents of `R`.

Restated here (rather than imported from `P50`) so that this file is self-contained. -/
def LiftRad (R : Type u) [Ring R] : Prop :=
  ∀ x : R, IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) x) →
    ∃ e : R, IsIdempotentElem e ∧
      Ideal.Quotient.mk (Ring.jacobson R) e = Ideal.Quotient.mk (Ring.jacobson R) x

/-- Element-level restatement of `LiftRad`, avoiding the quotient. -/
theorem liftRad_iff {R : Type u} [Ring R] :
    LiftRad R ↔ ∀ x : R, x * x - x ∈ Ring.jacobson R →
      ∃ e : R, e * e = e ∧ e - x ∈ Ring.jacobson R := by
  simp only [LiftRad, IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]

theorem liftRad_op {R : Type u} [Ring R] (h : LiftRad R) : LiftRad Rᵐᵒᵖ := by
  rw [liftRad_iff] at h ⊢
  intro x hx
  have hx' : x.unop * x.unop - x.unop ∈ Ring.jacobson R := by
    rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    have : op (x.unop * x.unop - x.unop) = x * x - x := by simp [op_mul]
    rwa [this]
  obtain ⟨e, he, hem⟩ := h _ hx'
  refine ⟨op e, by rw [← op_mul, he], ?_⟩
  have : op e - x = op (e - x.unop) := by simp
  rw [this, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
  exact hem

private theorem isUnit_ringEquiv' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (a : R) :
    IsUnit (φ a) ↔ IsUnit a :=
  ⟨fun h ↦ by simpa using h.map (φ.symm : S →+* R), fun h ↦ h.map (φ : R →+* S)⟩

private theorem mem_jacobson_congr' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (x : R) :
    φ x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  simp only [mem_jacobson_iff_isUnit]
  constructor
  · intro h y z
    have := h (φ y) (φ z)
    rw [show (1 : S) + φ y * φ x * φ z = φ (1 + y * x * z) by simp] at this
    exact (isUnit_ringEquiv' φ _).mp this
  · intro h y z
    have := h (φ.symm y) (φ.symm z)
    have h2 := (isUnit_ringEquiv' φ (1 + φ.symm y * x * φ.symm z)).mpr this
    simpa using h2

theorem liftRad_map' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (h : LiftRad R) :
    LiftRad S := by
  rw [liftRad_iff] at h ⊢
  intro y hy
  have hy' : φ.symm y * φ.symm y - φ.symm y ∈ Ring.jacobson R := by
    rw [← mem_jacobson_congr' φ]
    simpa using hy
  obtain ⟨e, he, hem⟩ := h _ hy'
  refine ⟨φ e, by rw [← map_mul, he], ?_⟩
  have := (mem_jacobson_congr' φ (e - φ.symm y)).mpr hem
  simpa using this

end P25

open P25 in
/-- DART's `PROP_000025`, "semiperfect": `R` is semilocal and lift/rad.

"Semilocal" is DART's `PROP_000024` (`P24`, `R ⧸ J(R)` Artinian), reused directly.

DART marks `PROP_000025` `symmetric: true`, and both halves are two-sided: `P24.symmetric` for
the semilocal half, and `liftRad_op` (which rests on the left-right symmetry of the Jacobson
radical, `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`) for the lift/rad half. -/
@[dart_property]
def P25 : SymmetricRingProperty where
  toPred R := P24 R ∧ LiftRad R
  well_defined φ h := ⟨P24.well_defined φ h.1, DartLean.P25.liftRad_map' φ h.2⟩
  symmetric h := ⟨P24.symmetric h.1, liftRad_op h.2⟩

section

universe v w

/-- `P25` ("semiperfect") is invariant under `ULift`. -/
theorem P25.ulift_iff : RingPropertyULifts.{v, w} P25 P25 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P24.ulift_iff.mp h1,
      P25.liftRad_map' (ULift.ringEquiv : ULift.{w} R ≃+* R) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P24.ulift_iff.mpr h1,
      P25.liftRad_map' (ULift.ringEquiv : ULift.{w} R ≃+* R).symm h2⟩

end

end DartLean
