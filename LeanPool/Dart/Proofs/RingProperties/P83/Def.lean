/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000083 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000083` ("co-Hopfian"): DART states it on the right — *for every `x` with right
annihilator zero, `x` is a unit*, i.e. `∀ x, (∀ y, x * y = 0 → y = 0) → IsUnit x`.

Per this repo's left-handed convention we formalize the *left* version: every `x` with zero left
annihilator (`∀ y, y * x = 0 → y = 0`) is a unit. `P83.right` is DART's own right-handed
sentence. -/
-- TODO: Should Mathlib have a co-Hopfian predicate? Should the inner statement be stated using
-- right mul being injective?
@[dart_property]
def P83 : RingProperty where
  toPred R := ∀ x : R, (∀ y : R, y * x = 0 → y = 0) → IsUnit x
  well_defined {R S} _ _ φ h s hs := by
    have hx : ∀ y : R, y * φ.symm s = 0 → y = 0 := by
      intro y hy
      have h1 : φ y * s = 0 := by
        have := congrArg φ hy
        simpa using this
      exact (map_eq_zero_iff φ φ.injective).mp (hs _ h1)
    simpa using (h _ hx).map (φ : R →+* S)

section

universe v w

/-- The `P83.well_defined` argument, restated heterogeneously (verbatim copy). -/
theorem P83.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R, (∀ y : R, y * x = 0 → y = 0) → IsUnit x) :
    ∀ x : S, (∀ y : S, y * x = 0 → y = 0) → IsUnit x := fun s hs => by
  have hx : ∀ y : R, y * φ.symm s = 0 → y = 0 := by
    intro y hy
    have h1 : φ y * s = 0 := by
      have := congrArg φ hy
      simpa using this
    exact (map_eq_zero_iff φ φ.injective).mp (hs _ h1)
  simpa using (h _ hx).map (φ : R →+* S)

/-- `P83` (co-Hopfian) is invariant under `ULift`. -/
theorem P83.ulift_iff : RingPropertyULifts.{v, w} P83 P83 := fun {R : Type v} [Ring R] =>
  ⟨P83.transfer ULift.ringEquiv, P83.transfer ULift.ringEquiv.symm⟩

end

end DartLean
