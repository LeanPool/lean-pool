/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P17.Def
public import LeanPool.Dart.Proofs.RingProperties.P16.Def

/-! # Database of Ring Theory logic entry 000145 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000145`: "ring is fully prime ===> ring is fully semiprime".

Both properties quantify over the same proper two-sided ideals `I`, asking respectively that
`R ⧸ I` be a prime ring (`P9`) or a semiprime ring (`P11`). Elementwise, prime says
`a R b = 0 → a = 0 ∨ b = 0` and semiprime says `a R a = 0 → a = 0`, so the latter is just the
former specialized to `b = a`. -/
@[dart_ring_theorem]
theorem T145 : P17 R → P16 R := by
  dsimp [P17, P16]
  intro h I hI a ha
  exact (h I hI a a ha).elim id id

end DartLean
