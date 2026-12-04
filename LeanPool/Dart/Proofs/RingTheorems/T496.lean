/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P162.Def
public import LeanPool.Dart.Proofs.RingProperties.P163.Def

/-! # Database of Ring Theory logic entry 000496 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000496`: "ring is involutive ===> ring is anti-automorphic".

`P163` ("involutive") is `Nonempty (StarRing R)` — an anti-automorphism of order 2 exists —
and `P162` ("anti-automorphic") is `Nonempty (R ≃+* Rᵐᵒᵖ)` — some anti-automorphism exists.
Both are `SymmetricRingProperty`s, so the statement needs no sidedness.

The proof is Mathlib's `starRingEquiv : R ≃+* Rᵐᵒᵖ`, which packages the star involution of a
`StarRing` as exactly such an anti-automorphism. -/
@[dart_ring_theorem]
theorem T496 : P163 R → P162 R := by
  dsimp [P162, P163]
  rintro ⟨sr⟩
  let := sr
  exact ⟨starRingEquiv⟩

end DartLean
