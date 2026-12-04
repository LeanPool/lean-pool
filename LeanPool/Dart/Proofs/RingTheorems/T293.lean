/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P124.Def
public import LeanPool.Dart.RingProperties.P8.Def

/-! # Database of Ring Theory logic entry 000293 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000293`: "ring is atomic domain ===> ring is domain".

**Definitional, not mathematical.** `P124` (atomic domain) is stated as
`IsDomain R ∧ (every nonzero nonunit is a finite product of irreducibles)` inside the
`.ofCommRingProperty` wrapper, and `P8` is `IsDomain R`, so the proof is the projection onto the
first conjunct (after discarding the commutativity witness `.ofCommRingProperty` bundles). The
rule carries no content under our encoding — it is true because "atomic domain" was formalized
as a conjunction that literally contains "domain", which is also how the informal definition
reads. -/
@[dart_ring_theorem]
theorem T293 : P124 R → P8 R := by
  dsimp [P124, P8]
  rintro ⟨_, hdom, -⟩
  exact hdom

end DartLean
