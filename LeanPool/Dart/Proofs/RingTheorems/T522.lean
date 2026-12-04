/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P171.Def

/-! # Database of Ring Theory logic entry 000522 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000522`: "ring is linearly compact on the left or right AND ring is commutative
`<==>` ring is maximal ring".

**Sides.** `PROP_000170` (linearly compact) carries DART side code `4` ("on the left or right"),
which this repo formalizes as the disjunction `P170.left R ∨ P170.right R`. `P1` (commutative)
    and
`P171` (maximal ring) are symmetric.

The rule is essentially definitional in this formalization: `P171` is *defined* (following DART's
own definition of "maximal ring") as `IsMulCommutative R` together with `P170.left R`, wrapped by
`SymmetricRingProperty.ofCommRingProperty`. The only content is that the left/right disjunction
collapses for a commutative ring: `R ≃+* Rᵐᵒᵖ` via `RingEquiv.toOpposite`, so
`RingProperty.left_iff_right_of_isMulCommutative` turns right linear compactness into left linear
compactness. In the reverse direction the disjunct `P170.left R` is picked. -/
@[dart_ring_theorem]
theorem T522 : (P170.left R ∨ P170.right R) ∧ P1 R ↔ P171 R := by
  dsimp [P170, P171, P1]
  constructor
  · rintro ⟨hlc, hcomm⟩
    refine ⟨hcomm, ?_⟩
    rcases hlc with h | h
    · exact h
    · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P170) hcomm).mpr h
  · rintro ⟨hcomm, h⟩
    exact ⟨Or.inl h, hcomm⟩

end DartLean
