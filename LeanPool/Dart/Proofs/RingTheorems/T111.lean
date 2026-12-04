/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P84.Def
public import LeanPool.Dart.Proofs.RingProperties.P96.Def

/-! # Database of Ring Theory logic entry 000111 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000111`: "ring is duo on the right ===> ring is quasi-duo on the right".

Both `P84` ("duo": every one-sided ideal is two-sided) and `P96` ("quasi-duo": every *maximal*
one-sided ideal is two-sided) are plain (non-symmetric) `RingProperty`s formalized on the left
per this repo's convention, so the statement is `P84.left R → P96.left R`; the right-handed
instance of DART's rule follows by instantiating this theorem at `Rᵐᵒᵖ`.

The proof is immediate: quasi-duo restricts the duo condition to maximal ideals, and
`Ideal.IsTwoSided.mul_mem_of_left` is exactly the extra absorption `x ∈ I → x * r ∈ I` that
`P96` demands. -/
@[dart_ring_theorem]
theorem T111 : P84.left R → P96.left R := by
  dsimp [P84, P96]
  intro h I _ x hx r
  exact (h I).mul_mem_of_left r hx

end DartLean
