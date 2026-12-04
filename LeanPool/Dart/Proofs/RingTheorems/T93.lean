/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P21.Def
public import LeanPool.Dart.RingProperties.P24.Def

/-! # Database of Ring Theory logic entry 000093 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000093`: "ring is semiprimary ↔ ring is nilpotent radical AND ring is semilocal".

* `P20` is `IsSemiprimaryRing R`, i.e. Mathlib's structure
  `IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsNilpotent (Ring.jacobson R)`.
* `P21` is `IsNilpotent (Ring.jacobson R)` — literally the `isNilpotent` field of `P20`.
* `P24` ("semilocal") is `IsArtinianRing (R ⧸ Ring.jacobson R)`.

So this is *not* `Iff.rfl`: the two sides differ in whether the quotient `R ⧸ J(R)` is required
to be **semisimple** (`P20`) or merely **Artinian** (`P24`). The two coincide because the
quotient is semiprimitive:

* (→) a semisimple ring is Artinian — `IsSemisimpleModule R R` plus `Module.Finite R R` gives
  `IsArtinian R R`, i.e. `IsArtinianRing (R ⧸ Ring.jacobson R)`;
* (←) `Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥` (`Ring.jacobson_quotient_jacobson`), and for an
  Artinian ring vanishing Jacobson radical is equivalent to semisimplicity
  (`IsArtinianRing.isSemisimpleRing_iff_jacobson`).

Nothing here assumes commutativity, and `P24` is deliberately DART's classical "R/J(R)
Artinian" reading of semilocal
rather than Mathlib's commutative-only `Finite (MaximalSpectrum R)`. -/
@[dart_ring_theorem]
theorem T93 : P20 R ↔ P21 R ∧ P24 R := by
  dsimp [P20, P21, P24]
  refine ⟨fun h ↦ ⟨h.isNilpotent, ?_⟩, fun ⟨hnil, hart⟩ ↦ ?_⟩
  · have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := h.isSemisimpleRing
    infer_instance
  · have : IsArtinianRing (R ⧸ Ring.jacobson R) := hart
    exact
      { isSemisimpleRing :=
          IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
        isNilpotent := hnil }

end DartLean
