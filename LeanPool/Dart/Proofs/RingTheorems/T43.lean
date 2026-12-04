/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def

/-! # Database of Ring Theory logic entry 000043 -/

@[expose] public section

namespace DartLean


variable {R : Type*} [Ring R]

/-- DART `LOG_000043`: a reduced ring is nonsingular (on both sides).

`P10 R` is `IsReduced R` (a `SymmetricRingProperty`); `P73` is nonsingularity, a plain
`RingProperty`, so the left-handed content is `P73.left R` — the *left* singular ideal
`{x | the left annihilator of x is an essential left ideal}` is zero.  Because `P10` is
symmetric, instantiating this theorem at `Rᵐᵒᵖ` immediately gives `P73.right R` as well, which
is DART's "on the left and right".

The mathematical content is `isLeftNonsingular_of_isReduced` in
    `DartLean/Slop/Annihilators/Singular.lean`
(shared with `T224`, whose reverse direction is the same fact): in a reduced ring `R * x` meets
`ann(x) = {y | y * x = 0}` only in `0`, so essentiality of `ann(x)` forces `R * x = ⊥`, and
`x = 1 * x ∈ R * x`.

The zero ring satisfies both sides. -/
@[dart_ring_theorem]
theorem T43 : P10 R → P73.left R ∧ P73.right R :=
  SymmetricRingProperty.imp_left_and_right (fun _ _ ↦ isLeftNonsingular_of_isReduced)

end DartLean
