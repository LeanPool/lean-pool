/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P137.Def
public import LeanPool.Dart.RingProperties.P8.Def

/-! # Database of Ring Theory logic entry 000351 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000351` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is N-1 `===>` ring is domain"*.

Both `PROP_000137` (N-1) and `PROP_000008` (domain) carry side code `0` and are
`SymmetricRingProperty`s, so no sidedness bookkeeping is needed.

The implication is true by definition in this repo: `P137` spells the N-1 condition as
*"`R` is a commutative domain and the integral closure of `R` in `FractionRing R` is a finitely
generated `R`-module"*, following DART's own definition of N-1 (which is only stated for
domains — the notion "integral closure in the quotient field" presupposes a domain). So the
domain half is simply the first conjunct. -/
@[dart_ring_theorem]
theorem T351 : P137 R → P8 R := by
  dsimp only [P137, P8, SymmetricRingProperty.ofCommRingProperty]
  rintro ⟨_, hdom, -⟩
  exact hdom

end DartLean
