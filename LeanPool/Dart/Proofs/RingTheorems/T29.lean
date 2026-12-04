/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def

/-! # Database of Ring Theory logic entry 000029 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000029`: prime ⟹ semiprime.

Both `P9` (prime) and `P11` (semiprime) are formalized elementwise: `P9 R` says
`∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`, and `P11 R` says
`∀ a, (∀ r, a * r * a = 0) → a = 0`. Semiprimeness is therefore literally the `b := a`
instance of primeness, with the resulting `a = 0 ∨ a = 0` collapsed by `Or.elim`.

Both properties are `SymmetricRingProperty`, so `P9 R`/`P11 R` apply on both sides at once. -/
@[dart_ring_theorem]
theorem T29 : P9 R → P11 R := by
  dsimp [P9, P11]
  intro h a ha
  exact (h a a ha).elim id id

end DartLean
