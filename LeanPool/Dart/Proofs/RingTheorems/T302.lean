/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P56.Def
public import LeanPool.Dart.Proofs.RingProperties.P58.Def

/-! # Database of Ring Theory logic entry 000302 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000302`: "ring is Euclidean field ===> ring is ordered field".

**This rule is definitional under our encoding.** `P56` (Euclidean field) is built by
`SymmetricRingProperty.ofFieldProperty` as `IsField R` together with a `LinearOrder R`, an
`IsStrictOrderedRing R`, *and* the extra condition "every nonnegative element is a square";
`P58` (ordered field) is the very same wrapper with the first three components and no square
condition. So the proof is a projection: drop the last component.

Both properties are `SymmetricRingProperty` (fields are commutative, so `.ofFieldProperty`
supplies the symmetry), so there is no handedness choice to make. DART's rule is accurate as
stated and needs no extra hypothesis — `IsField` already rules out the zero ring. -/
@[dart_ring_theorem]
theorem T302 : P56 R → P58 R := by
  dsimp [P56, P58]
  rintro ⟨hfield, linOrd, hstrict, -⟩
  exact ⟨hfield, linOrd, hstrict⟩

end DartLean
