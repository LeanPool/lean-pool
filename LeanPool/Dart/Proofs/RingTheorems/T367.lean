/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P143.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingTheorems.T396
public import LeanPool.Dart.RingTheorems.T397

/-! # Database of Ring Theory logic entry 000367 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000367`: *"ring is complete local `===>` ring is local."*

Both `P143` ("complete local") and `P23` ("local") are `SymmetricRingProperty`s carrying DART
side code `0`, so no sidedness is involved.

**Chain.** `T396` (`LOG_000396`, `P143 → P150`) turns a complete local ring into a Henselian
local ring, and `T397` (`LOG_000397`, `P150 → P23`) forgets the Henselian half to recover
plain locality. Composing the two proves the rule directly. -/
@[dart_ring_theorem]
theorem T367 : P143 R → P23 R := fun h => T397 (T396 h)

end DartLean
