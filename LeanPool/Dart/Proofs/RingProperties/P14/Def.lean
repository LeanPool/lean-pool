/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Database of Ring Theory property 000014 -/

@[expose] public section

namespace DartLean

/-- DART's `PROP_000014`, "von Neumann regular": for every `x` there exists `y` with
`x = x * y * x`. -/
@[dart_property]
def P14 : SymmetricRingProperty where
  toPred R := IsVonNeumannRegular R
  well_defined {R S} _ _ φ h z := by
    obtain ⟨y, hy⟩ := h (φ.symm z)
    refine ⟨φ y, ?_⟩
    simpa using congrArg φ hy
  symmetric {R} _ h a := by
    obtain ⟨y, hy⟩ := h a.unop
    refine ⟨MulOpposite.op y, MulOpposite.unop_injective ?_⟩
    simpa [mul_assoc] using hy

section

universe v w

private theorem P14.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsVonNeumannRegular R) : IsVonNeumannRegular S := fun z => by
  obtain ⟨y, hy⟩ := h (φ.symm z)
  refine ⟨φ y, ?_⟩
  simpa using congrArg φ hy

/-- `P14` ("von Neumann regular") is invariant under `ULift`. -/
theorem P14.ulift_iff : RingPropertyULifts.{v, w} P14 P14 := fun {R : Type v} [Ring R] =>
  ⟨P14.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P14.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
