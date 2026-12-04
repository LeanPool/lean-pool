/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000104 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000104, distributive. -/
@[dart_property]
def P104 : RingProperty where
  toPred R := ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)
  well_defined φ h I J K := φ.idealComapOrderIso.injective (by simp [h])

section

universe v w

theorem P104_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P104 : RingProperty).left R) : (P104 : RingProperty).left S := by
  change ∀ I J K : Ideal S, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K
  have h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := h
  exact fun I J K => φ.idealComapOrderIso.injective (by simp [h])

/-- `P104` (ideal-lattice distributivity) is invariant under `ULift`. -/
theorem P104.ulift_iff : RingPropertyULifts.{v, w} P104 P104 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P104_transfer ULift.ringEquiv h, fun h => P104_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
