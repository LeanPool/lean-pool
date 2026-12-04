/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T131
public import LeanPool.Dart.Proofs.RingTheorems.T380

/-! # Database of Ring Theory logic entry 000271 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000271`: "ring is semiregular AND ring is strongly connected `===>` ring is local".

`P50` (semiregular), `P37` (strongly connected, "the only idempotents are `0` and `1`") and
`P23` (`IsLocalRing`) are all `SymmetricRingProperty`s (side code `0` on every conjunct), so no
sidedness question arises.

`T131` derives exchange from semiregularity, and `T380` derives locality from exchange
and strong connectedness. The `[Nontrivial R]` hypothesis makes DaRT's convention explicit,
as in `T380`. -/
@[dart_ring_theorem]
theorem T271 [Nontrivial R] : P50 R ∧ P37 R → P23 R := by
  rintro ⟨h50, h37⟩
  exact T380.mp ⟨T131 h50, h37⟩

end DartLean
