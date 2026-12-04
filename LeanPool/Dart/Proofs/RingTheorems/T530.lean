/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P165.Def
public import LeanPool.Dart.Proofs.RingTheorems.T529
public import LeanPool.Dart.Proofs.RingTheorems.T531

/-! # Database of Ring Theory logic entry 000530 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000530`: *"ring is maximal valuation ring `===>` ring is almost maximal valuation
ring."*

Both `P164` ("maximal valuation ring") and `P165` ("almost maximal valuation ring") are
`SymmetricRingProperty`s carrying DART side code `0`, so no sidedness is involved.

**Chain.** `T531` (`LOG_000531`, `P171 ∧ P173 ↔ P164`) unpacks a maximal valuation ring into
"maximal ring" (`P171`, commutative + linearly compact) and "valuation ring" (`P173`). `T529`
(`LOG_000529`, `P171 → P174`) upgrades the maximal-ring half to "almost maximal ring" (`P174`,
every proper quotient is a maximal ring). Recombining `P174` with the untouched `P173` via
`T532` (`LOG_000532`, `P174 ∧ P173 ↔ P165`) yields exactly `P165` (almost maximal valuation
ring). -/
@[dart_ring_theorem]
theorem T530 : P164 R → P165 R := by
  intro h
  obtain ⟨hmax, hval⟩ := T531.mpr h
  exact T532.mp ⟨T529 hmax, hval⟩

end DartLean
