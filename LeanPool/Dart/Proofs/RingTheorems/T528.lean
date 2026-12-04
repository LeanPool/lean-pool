/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T525

/-! # Database of Ring Theory logic entry 000528 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000528` (`variety = 1`): *"ring is uniserial ring on the left and right AND ring is
commutative **<==>** ring is valuation ring."*

**This is `LOG_000525` again.** The only difference between the two DART rules is the side code
attached to `PROP_000076` (uniserial): `1` ("left **and** right") here, `4` ("left **or** right")
in `LOG_000525`. Under the commutativity hypothesis they carry the same information, since
`RingProperty.left_iff_right_of_isMulCommutative` shows `P76.left R ↔ P76.right R` for a
commutative `R` — via `RingEquiv.toOpposite R : R ≃+* Rᵐᵒᵖ` and `P76.well_defined`. So the
conjunction here is stated faithfully (both sides, per side code `1`) but the second conjunct
is free.

The whole proof is therefore the shared core `T525_core` (*commutative + ideals totally ordered
↔ valuation ring*, i.e. Mathlib's `PreValuationRing.iff_ideal_total`) plus that collapse; no
proof content is duplicated between the two files.

**Degenerate parts** (same as `LOG_000525`): the `P1` conjunct is definitional on the right —
`P173` is built with `SymmetricRingProperty.ofCommRingProperty` and so already contains an
`IsMulCommutative R` witness — and the two-sidedness of `P76` is inert. -/
@[dart_ring_theorem]
theorem T528 : (P76.left R ∧ P76.right R) ∧ P1 R ↔ P173 R := by
  constructor
  · rintro ⟨⟨hl, _⟩, hcomm⟩
    exact T525_core.mp ⟨hcomm, hl⟩
  · intro h
    obtain ⟨hcomm, htot⟩ := T525_core.mpr h
    exact ⟨⟨htot, RingProperty.right_of_isMulCommutative hcomm htot⟩, hcomm⟩

end DartLean
