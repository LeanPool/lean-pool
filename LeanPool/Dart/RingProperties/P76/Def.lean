/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000076 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000076, uniserial ring. -/
@[dart_property]
def P76 : RingProperty where
  toPred R := ∀ I J : Ideal R, I ≤ J ∨ J ≤ I
  well_defined φ h I J := by
    let e := φ.idealComapOrderIso
    rcases h (e I) (e J) with hle | hle <;> simp [e.le_iff_le.mp hle]

section

universe v w

/-- The `P76.well_defined` argument, restated heterogeneously (verbatim copy). -/
theorem P76.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I := fun I J => by
  let e := φ.idealComapOrderIso
  rcases h (e I) (e J) with hle | hle <;> simp [e.le_iff_le.mp hle]

/-- `P76` (uniserial ring) is invariant under `ULift`. -/
theorem P76.ulift_iff : RingPropertyULifts.{v, w} P76 P76 := fun {R : Type v} [Ring R] =>
  ⟨P76.transfer ULift.ringEquiv, P76.transfer ULift.ringEquiv.symm⟩

end

end DartLean
