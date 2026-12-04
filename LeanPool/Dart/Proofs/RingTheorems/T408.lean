/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P71.Def
public import LeanPool.Dart.RingProperties.P112.Def

/-! # Database of Ring Theory logic entry 000408 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000408`: Prüfer domain ∧ commutative ↔ commutative ∧ domain ∧ semihereditary
(on the left or right).

DART's side code `4` on `PROP_000071` ("semihereditary") is "on the left or right", formalized
per this repo's convention as `P71.left R ∨ P71.right R`.

This is essentially definitional here: `P112` ("Prüfer domain") is *defined* in this repo as
`IsDomain R ∧ (every f.g. ideal is projective)` wrapped in
`SymmetricRingProperty.ofCommRingProperty`, and `P71` ("semihereditary") is exactly "every f.g.
(left) ideal is projective".  The only real content is the `∨`: for a commutative ring the
right-handed form `P71.right R = P71.left Rᵐᵒᵖ` transfers back to the left-handed one along
`RingEquiv.toOpposite`, which is `RingProperty.left_iff_right_of_isMulCommutative`. -/
@[dart_ring_theorem]
theorem T408 : P112 R ∧ P1 R ↔ P1 R ∧ P8 R ∧ (P71.left R ∨ P71.right R) := by
  dsimp only [P112, P1, P8, SymmetricRingProperty.coe_apply]
  constructor
  · rintro ⟨⟨hcomm, hdom, hproj⟩, -⟩
    exact ⟨hcomm, hdom, Or.inl hproj⟩
  · rintro ⟨hcomm, hdom, hor⟩
    have hproj : P71.left R :=
      hor.elim id fun h ↦ (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr h
    exact ⟨⟨hcomm, hdom, hproj⟩, hcomm⟩

end DartLean
