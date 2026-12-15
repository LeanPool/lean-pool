/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T379
public import LeanPool.Dart.Proofs.RingTheorems.T387

/-! # Database of Ring Theory logic entry 000386 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000386`: "ring is strongly regular `===>` ring is max ring on the left and right".

`P12` (strongly regular) is a `SymmetricRingProperty`; `P75` (V ring) and `P148` (max ring) are
plain `RingProperty`s carrying DART side code `1` ("on the left and right"), i.e.
`.left R ∧ .right R` per this repo's convention.

**Chain.** `T379` (`LOG_000379`) gives strongly regular `⟹` V ring on the left and right
(`P75.left R ∧ P75.right R`). `T387` (`LOG_000387`) gives (left-handed) V ring `⟹` max ring,
`P75.left → P148.left`; applying it once at `R` and once at `Rᵐᵒᵖ` (where `P75.left Rᵐᵒᵖ` is
definitionally `P75.right R` and likewise for `P148`) supplies both sides of the conclusion. -/
@[dart_ring_theorem]
theorem T386 : P12 R → P148.left R ∧ P148.right R := by
  intro h
  obtain ⟨hl, hr⟩ := T379 h
  exact ⟨T387 hl, T387 (R := Rᵐᵒᵖ) hr⟩

end DartLean
