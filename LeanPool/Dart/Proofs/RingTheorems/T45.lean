/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P13.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def

/-! # Database of Ring Theory logic entry 000045 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000045`: a unit regular ring is von Neumann regular.

`P13` ("unit regular") asks that for every `x` there be a **unit** `u : Rˣ` with `x = x * u * x`;
`P14` ("von Neumann regular") asks only for some element `y : R` with `x = x * y * x`. So the
implication is immediate: forget that the witness is invertible and take `y := ↑u`.

Both DART properties are recorded as `symmetric`, and both are `SymmetricRingProperty` here, so
no sidedness question arises (DART's rule uses side `0` on both `ring_deduced` calls). -/
@[dart_ring_theorem]
theorem T45 : P13 R → P14 R := by
  dsimp [P13, P14]
  intro h x
  obtain ⟨u, hu⟩ := h x
  exact ⟨(u : R), hu⟩

end DartLean
