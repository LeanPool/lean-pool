/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.Proofs.RingProperties.P31.Def

/-! # Database of Ring Theory logic entry 000100 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000100`: semilocal ⟹ top regular.

`P24 R` ("semilocal") is `IsArtinianRing (R ⧸ J(R))`; `P31 R` ("top regular") is von Neumann
regularity of `R ⧸ J(R)`, i.e. `∀ x : R ⧸ J(R), ∃ y, x = x * y * x`.

The proof is the standard chain: `R ⧸ J(R)` is semiprimitive
(`Ring.jacobson_quotient_jacobson`), so if it is Artinian it is *semisimple*
(`IsArtinianRing.isSemisimpleRing_iff_jacobson`), and a semisimple ring is von Neumann regular
(`isVonNeumannRegular_of_isSemisimpleRing`, in `DartLean/Slop/Regular/VonNeumannRegular.lean`).
    Note that only the quotient is assumed Artinian, so nothing
stronger than DART's "semilocal" is used.

"Top regular" is this repo's `P31`, and the connecting `IsSemisimpleRing → vNr` step lives in
`DartLean/Slop/Regular/VonNeumannRegular.lean`.

Both `P24` and `P31` are `SymmetricRingProperty`, matching `side = 0` on both `ring_deduced`
calls in DART's rule. -/
@[dart_ring_theorem]
theorem T100 : P24 R → P31 R := by
  dsimp [P24, P31]
  intro h
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  exact isVonNeumannRegular_of_isSemisimpleRing _

end DartLean
