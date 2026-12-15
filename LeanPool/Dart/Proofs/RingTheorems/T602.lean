/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T71

/-! # Database of Ring Theory logic entry 000602 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000602`: *"ring is uniserial ring on the right `===>` ring is local."*  No citation.

This is the first conjunct of `LOG_000071` (*right uniserial `<==>` local AND right serial*),
`T71`.

**Sides.** `PROP_000076` carries side `3`, so the hypothesis is `P76.right`; `PROP_000023` is
symmetric.

**`Nontrivial`.** Needed, as in `T71`: the zero ring is trivially right uniserial but not local. -/
@[dart_ring_theorem]
theorem T602 [Nontrivial R] : P76.right R → P23 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P23).mpr ((T71 (R := Rᵐᵒᵖ)).mp h).1

end DartLean
