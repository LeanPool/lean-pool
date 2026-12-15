/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Database of Ring Theory property 000064 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000064, Noetherian. -/
@[dart_property]
def P64 : RingProperty where
  toPred R := IsNoetherianRing R
  well_defined φ _ := isNoetherianRing_of_ringEquiv _ φ

section

universe v w

/-- `P64` (Noetherian) is invariant under `ULift`. -/
theorem P64.ulift_iff : RingPropertyULifts.{v, w} P64 P64 := fun {R : Type v} [Ring R] =>
  ⟨fun h => @isNoetherianRing_of_ringEquiv _ _ _ _ ULift.ringEquiv h,
    fun h => @isNoetherianRing_of_ringEquiv _ _ _ _ ULift.ringEquiv.symm h⟩

end

end DartLean
