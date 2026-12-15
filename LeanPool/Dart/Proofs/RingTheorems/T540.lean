/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P175.Def

/-! # Database of Ring Theory logic entry 000540 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000540`: *"ring is local `===>` ring is NOT ?-ring."*

Both `P23` (local) and `P175` (DART's "?-ring") are `SymmetricRingProperty`s, so both sides are
applied to `R` directly (DART side code `0` on both).

The rule is true by construction: DART's own definition of a "?-ring" (`PROP_000175`) lists
*"`R` is not local"* as its fourth defining clause, so `P175 R` already contains `¬ IsLocalRing R`
as a conjunct and the implication is a projection. Nothing about the other three clauses
(arithmetical; a unique nonzero minimal prime that is uniserial; `R/P` an h-local domain) is
used. -/
@[dart_ring_theorem]
theorem T540 : P23 R → ¬ P175 R := by
  dsimp [P23, P175]
  intro hloc hc
  obtain ⟨_hcomm, h⟩ := hc
  exact h.2.2 hloc

end DartLean
