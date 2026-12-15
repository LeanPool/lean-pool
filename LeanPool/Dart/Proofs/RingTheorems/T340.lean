/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P66.Def
public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.RingProperties.P77.Def
public import LeanPool.Dart.Proofs.RingTheorems.T259

/-! # Database of Ring Theory logic entry 000340 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000340`: *"ring is commutative AND ring is principal ideal ring on the left and
right AND ring is semiprimary `===>` ring is serial on the left and right."*

`PROP_000066` (principal ideal ring) carries DART side code `1` ("on the left and right") in the
hypothesis, so it is formalized as `P66.left R ∧ P66.right R`; `PROP_000077` (serial) carries
side code `1` in the conclusion, giving `P77.left R ∧ P77.right R`. `P1` and `P20` (semiprimary)
are both `SymmetricRingProperty`s (side code `0`).

**Chain.** This is DART `LOG_000259`'s hypothesis with `P66.right` thrown in unused: `T259`
(`LOG_000259`, "commutative AND principal ideal ring **on the right** AND semiprimary ===> serial
on the left and right") already proves exactly `P1 R ∧ P66.left R ∧ P20 R →
P77.left R ∧ P77.right R` from the `.left` half alone (commutativity makes the `.right` half of
`P66` redundant, via `RingProperty.left_iff_right_of_isMulCommutative`, so `T259` never actually
needs it). So `T340` is `T259` applied to the `.left` projection of the two-sided PIR
hypothesis, discarding `.right`. -/
@[dart_ring_theorem]
theorem T340 : P1 R ∧ (P66.left R ∧ P66.right R) ∧ P20 R →
    P77.left R ∧ P77.right R :=
  fun ⟨hcomm, ⟨hpirL, _hpirR⟩, hsemi⟩ => T259 ⟨hcomm, hpirL, hsemi⟩

end DartLean
