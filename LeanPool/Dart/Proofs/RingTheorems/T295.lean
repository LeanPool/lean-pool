/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P68.Def
public import LeanPool.Dart.RingProperties.P123.Def

/-! # Database of Ring Theory logic entry 000295 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000295`: *"ring is Bezout domain on the left or right AND ring is commutative
`===>` ring is GCD domain."*

`P68` (Bezout domain) is a plain `RingProperty`, and DART's side code here is 4 ("on the left
or right"), which this repo formalizes as `P68.left R ∨ P68.right R`.  `P1` and `P123` are
`SymmetricRingProperty`s.

**Proof.** Under commutativity the two sides of `P68` coincide
(`RingProperty.left_iff_right_of_isMulCommutative`), so the disjunction collapses to
`IsDomain R ∧ IsBezout R`.  Mathlib's `IsBezout.instIsGCDMonoid` (from
`Mathlib/RingTheory/PrincipalIdealDomain.lean`, "any Bézout domain is a GCD domain") then
supplies `IsGCDMonoid R` from `IsBezout R` and `IsCancelMulZero R`. -/
@[dart_ring_theorem]
theorem T295 : (P68.left R ∨ P68.right R) ∧ P1 R → P123 R := by
  dsimp [P68, P1, P123]
  rintro ⟨h, hcomm⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have h68 : P68.left R :=
    h.elim id fun hr ↦ (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hr
  obtain ⟨hdom, hbez⟩ := h68
  let := hdom
  let := hbez
  exact ⟨hcomm, hdom, inferInstance⟩

end DartLean
