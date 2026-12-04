/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingProperties.P26.Def

/-! # Database of Ring Theory logic entry 000103 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000103`: "ring is semiperfect <==> ring is lift/rad AND ring is semilocal".

`P25` ("semiperfect") is *defined* in this repo as the conjunction of `P24` ("semilocal",
`IsArtinianRing (R ⧸ J(R))`) and its own copy `P25.LiftRad` of the lift/rad condition, so the
content of this rule is that `P25.LiftRad R` (phrased as: every `x : R` whose class is idempotent
has an idempotent lift) agrees with `P26` (phrased as: every idempotent *of the quotient* is hit
by an idempotent of `R`). These are interchangeable because `Ideal.Quotient.mk` is surjective. -/
@[dart_ring_theorem]
theorem T103 : P25 R ↔ P26 R ∧ P24 R := by
  dsimp [P24, P25, P26, P25.LiftRad]
  constructor
  · rintro ⟨hart, hlift⟩
    refine ⟨fun e' he' ↦ ?_, hart⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
    exact hlift x he'
  · rintro ⟨hlift, hart⟩
    exact ⟨hart, fun x hx ↦ hlift _ hx⟩

end DartLean
