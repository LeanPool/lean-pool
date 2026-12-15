/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P57.Def
public import LeanPool.Dart.RingProperties.P59.Def

/-! # Database of Ring Theory logic entry 000315 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000315`: "ring is quadratically closed field ===> ring is Pythagorean field".

This is the converse direction of the chain `T290` (`P55 → P57`, algebraically closed ⟹
quadratically closed) continues into.

Both `P57` and `P59` are built with `SymmetricRingProperty.ofFieldProperty`, so both bundle the
same `IsField R` witness and that half transports verbatim. The content is then
immediate, for the following reason.
"Pythagorean" asks that a *sum of two squares* be a square; it is **not** proved here by
manipulating `x * x + y * y` into a square of something built from `x` and `y`. It is proved by
observing that quadratic closedness says *every* element of `R` is a square, and `x * x + y * y`
is in particular an element of `R`. So the sum-of-two-squares shape is entirely inert: the
hypothesis is applied directly to the single element `x * x + y * y`.

The implication is degenerate in the sense that the hypothesis is strictly stronger in an
uninteresting way. -/
@[dart_ring_theorem]
theorem T315 : P57 R → P59 R := by
  dsimp [P57, P59]
  rintro ⟨hi, hsq⟩
  exact ⟨hi, fun x y ↦ hsq (x * x + y * y)⟩

end DartLean
