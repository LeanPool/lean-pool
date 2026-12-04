/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.Proofs.RingProperties.P29.Def

/-! # Database of Ring Theory property 000030 -/

@[expose] public section

namespace DartLean

/-- DART's "top simple Artinian" (`PROP_000030`): the quotient `R ⧸ J(R)` by the Jacobson radical
is a simple Artinian ring.

Stated for general (not necessarily commutative) rings, using the two-sided-ideal quotient
`R ⧸ Ring.jacobson R`. This is exactly the conjunction of `P29` ("top simple") and `P24`
("semilocal", i.e. `R ⧸ J(R)` Artinian), so both `well_defined` and `symmetric` are obtained by
invoking those two properties' proofs componentwise.

DART marks `PROP_000030` `symmetric: true`, and this is a `SymmetricRingProperty` with a real
proof — inherited from `P29.symmetric` and `P24.symmetric`, both of which rest on the left-right
symmetry of the Jacobson radical proved as `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff` and in
`DartLean/Slop/Radicals/JacobsonIdempotent.lean` (`ker_op_quotient_mk`). -/
@[dart_property]
def P30 : SymmetricRingProperty where
  toPred R := IsSimpleRing (R ⧸ Ring.jacobson R) ∧ IsArtinianRing (R ⧸ Ring.jacobson R)
  well_defined φ h := ⟨P29.well_defined φ h.1, P24.well_defined φ h.2⟩
  symmetric h := ⟨P29.symmetric h.1, P24.symmetric h.2⟩

section

universe v w

/-- `P30` is invariant under `ULift`. -/
theorem P30.ulift_iff : RingPropertyULifts.{v, w} P30 P30 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P29.ulift_iff.mp h1, P24.ulift_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P29.ulift_iff.mpr h1, P24.ulift_iff.mpr h2⟩

end

end DartLean
