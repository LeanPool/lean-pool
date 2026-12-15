/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P50.Def
public import LeanPool.Dart.Proofs.RingProperties.P26.Def
public import LeanPool.Dart.Proofs.RingProperties.P31.Def

/-! # Database of Ring Theory logic entry 000132 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000132`: "ring is semiregular `<==>` ring is lift/rad AND ring is top regular".

`P50` ("semiregular") is defined here as `LiftRad R ∧ P14 (R ⧸ J(R))`, i.e. exactly
"idempotents lift modulo the Jacobson radical" together with "`R ⧸ J(R)` is von Neumann
regular". The second conjunct *is* `P31` ("top regular") on the nose. The first conjunct is
`P26` ("lift/rad") up to the trivial reformulation of quantifying over an element `x : R` whose
class is idempotent versus quantifying over an idempotent `e'` of the quotient — the two match
via surjectivity of `Ideal.Quotient.mk`. -/
@[dart_ring_theorem]
theorem T132 : P50 R ↔ P26 R ∧ P31 R := by
  dsimp [P50, P26, P31, P50.LiftRad]
  refine and_congr_left (fun _ ↦ ⟨fun h e' he' ↦ ?_, fun h x hx ↦ ?_⟩)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
    exact h x he'
  · exact h _ hx

end DartLean
