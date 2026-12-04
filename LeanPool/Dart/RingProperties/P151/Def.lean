/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000151 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000151, periodic. -/
@[dart_property]
def P151 : SymmetricRingProperty where
  toPred R := ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x
  well_defined φ h y := by
    obtain ⟨n, hn, heq⟩ := h (φ.symm y)
    exact ⟨n, hn, by simpa using congrArg φ heq⟩
  symmetric h y := by
    obtain ⟨n, hn, heq⟩ := h y.unop
    exact ⟨n, hn, MulOpposite.unop_injective (by simpa)⟩

section

universe v w

/-- Heterogeneous transfer of `P151`'s predicate along a ring isomorphism. -/
theorem P151.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : ∀ y : S, ∃ n : ℕ, 1 < n ∧ y ^ n = y := fun y => by
  obtain ⟨n, hn, heq⟩ := h (φ.symm y)
  exact ⟨n, hn, by simpa using congrArg φ heq⟩

/-- `P151` is invariant under `ULift`. -/
theorem P151.ulift_iff : RingPropertyULifts.{v, w} P151 P151 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P151.of_ringEquiv ULift.ringEquiv h, fun h => P151.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
