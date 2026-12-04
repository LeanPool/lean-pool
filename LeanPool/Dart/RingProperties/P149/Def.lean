/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Basic.Countable.Defs

/-! # Database of Ring Theory property 000149 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000149, countable. -/
@[dart_property]
def P149 : SymmetricRingProperty where
  toPred R := Countable R
  well_defined φ _ := Countable.of_equiv _ φ.toEquiv
  symmetric _ := Countable.of_equiv _ MulOpposite.opEquiv

section

universe v w

/-- `P149` (countable) is invariant under `ULift`. -/
theorem P149.ulift_iff : RingPropertyULifts.{v, w} P149 P149 := fun {R : Type v} [Ring R] =>
  ULift.ringEquiv.toEquiv.countable_iff

end

end DartLean
