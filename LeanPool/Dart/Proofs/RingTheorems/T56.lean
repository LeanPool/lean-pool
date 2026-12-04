/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P69.Def
public import LeanPool.Dart.RingProperties.P8.Def

/-! # Database of Ring Theory logic entry 000056 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000056`: a ring is an Ore domain iff it is an Ore ring and a domain.

`P69` ("Ore domain") is formalized as the conjunction `IsDomain R ∧
Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`, whose two conjuncts are exactly `P8`
("domain") and `P94` ("Ore ring"), so the equivalence is definitional up to reassociating the
conjunction into DART's stated order. -/
@[dart_ring_theorem]
theorem T56 : P69.left R ↔ P94.left R ∧ P8 R := by
  dsimp [P8, P69, P94]
  exact and_comm

end DartLean
