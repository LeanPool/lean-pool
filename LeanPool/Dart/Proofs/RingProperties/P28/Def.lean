/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.RingProperties.P29.Def

/-! # Database of Ring Theory property 000028 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000028` ("primary"): `R` is semiprimary and `R ⧸ J(R)` is simple. The two
conjuncts are `P20` (semiprimary) and `P29` (top simple), which supply invariance and
left/right symmetry. -/
@[dart_property]
def P28 : SymmetricRingProperty where
  toPred R := IsSemiprimaryRing R ∧ IsSimpleRing (R ⧸ Ring.jacobson R)
  well_defined φ h := ⟨P20.well_defined φ h.1, P29.well_defined φ h.2⟩
  symmetric h := ⟨P20.symmetric h.1, P29.symmetric h.2⟩

section

universe v w

/-- `P28` is invariant under `ULift`. -/
theorem P28.ulift_iff : RingPropertyULifts.{v, w} P28 P28 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P20.ulift_iff.mp h1, P29.ulift_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P20.ulift_iff.mpr h1, P29.ulift_iff.mpr h2⟩

end

end DartLean
