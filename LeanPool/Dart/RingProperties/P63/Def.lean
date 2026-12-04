/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Artinian.Module

/-! # Database of Ring Theory property 000063 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000063, Artinian. -/
@[dart_property]
def P63 : RingProperty where
  toPred R := IsArtinianRing R
  well_defined φ _ := RingEquiv.isArtinianRing φ

section

universe v w

/-- `P63` (Artinian) is invariant under `ULift`. -/
theorem P63.ulift_iff : RingPropertyULifts.{v, w} P63 P63 := fun {R : Type v} [Ring R] =>
  ⟨fun h => @RingEquiv.isArtinianRing _ _ _ _ ULift.ringEquiv h,
    fun h => @RingEquiv.isArtinianRing _ _ _ _ ULift.ringEquiv.symm h⟩

end

end DartLean
