/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingProperties.P50.Def

/-! # Database of Ring Theory logic entry 000102 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000102`: "ring is semiperfect ===> ring is semiregular".

`P25` (semiperfect) is `IsArtinianRing (R ⧸ J(R)) ∧ lift/rad`; `P50` (semiregular) is
`lift/rad ∧ (R ⧸ J(R)` von Neumann regular`)`. The lift/rad conjunct is shared verbatim, so the
content is: `R ⧸ J(R)` is semiprimitive (`Ring.jacobson_quotient_jacobson`), hence Artinian makes
it semisimple (`IsArtinianRing.isSemisimpleRing_iff_jacobson`), and semisimple rings are von
Neumann regular. -/
@[dart_ring_theorem]
theorem T102 : P25 R → P50 R := by
  dsimp [P25, P50, P14, P24, P25.LiftRad, P50.LiftRad]
  rintro ⟨hart, hlift⟩
  refine ⟨hlift, ?_⟩
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  exact isVonNeumannRegular_of_isSemisimpleRing _

end DartLean
