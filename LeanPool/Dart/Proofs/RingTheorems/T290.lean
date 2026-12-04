/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P55.Def
public import LeanPool.Dart.RingProperties.P57.Def

/-! # Database of Ring Theory logic entry 000290 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000290`: "ring is algebraically closed field ===> ring is quadratically closed
field".

Both `P55` and `P57` are built with `SymmetricRingProperty.ofFieldProperty`, so both bundle the
same `IsField R` witness; that half transports verbatim. The content is that in an
algebraically closed field every element is a square, which is exactly
Mathlib's `IsAlgClosed.exists_eq_mul_self : ∃ z, x = z * z` (a root of `X ^ 2 - C x`) — even the
orientation `x = y * y` matches `P57` verbatim. -/
@[dart_ring_theorem]
theorem T290 : P55 R → P57 R := by
  dsimp [P55, P57]
  rintro ⟨hi, halg⟩
  refine ⟨hi, ?_⟩
  let := hi.toField
  exact fun x ↦ IsAlgClosed.isSquare x

end DartLean
