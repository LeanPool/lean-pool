/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000054 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000054, field. -/
@[dart_property]
def P54 : SymmetricRingProperty := .ofIsMulCommutative {
    toPred R := IsField R
    well_defined φ h := MulEquiv.isField h φ.symm.toMulEquiv
  } (fun h ↦ ⟨⟨h.mul_comm⟩⟩)

section

universe v w

/-- `P54` (field) is invariant under `ULift`. -/
theorem P54.ulift_iff : RingPropertyULifts.{v, w} P54 P54 := fun {R : Type v} [Ring R] =>
  ⟨fun h => MulEquiv.isField h ULift.ringEquiv.symm.toMulEquiv,
    fun h => MulEquiv.isField h ULift.ringEquiv.toMulEquiv⟩

end

end DartLean
