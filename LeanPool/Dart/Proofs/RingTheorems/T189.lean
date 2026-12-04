/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.RingProperties.P24.Def

/-! # Database of Ring Theory logic entry 000189 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- If `J(R) = ⊥` then `R ⧸ J(R)` is isomorphic to `R` itself.

Prefixed `T189` per this repo's convention for helper declarations in `Slop/RingTheorems`. -/
theorem T189_quotientJacobsonEquiv (h : Ring.jacobson R = ⊥) :
    Nonempty ((R ⧸ Ring.jacobson R) ≃+* R) :=
  ⟨(Ideal.quotEquivOfEq h).trans (RingEquiv.quotientBot R)⟩

/-- DART `LOG_000189`: *"ring is semisimple `<==>` ring is semilocal AND ring is
semiprimitive."*

* `P5 R` is `IsSemisimpleRing R`.
* `P24 R` ("semilocal") is `IsArtinianRing (R ⧸ Ring.jacobson R)`.
* `P6 R` ("semiprimitive") is `Ring.jacobson R = ⊥`.

All three are `SymmetricRingProperty`, matching `side = 0` on all three `ring_deduced` calls in
DART's raw rule, so no left/right variant question arises.

The proof is the classical characterization of semisimplicity, in both directions:

* (→) `IsSemisimpleRing.jacobson_eq_bot` gives `J(R) = ⊥` directly, which is `P6`. For `P24`,
  a semisimple ring is Artinian (`IsSemisimpleRing → IsArtinianRing` instance, via
  `IsSemisimpleModule R R` + `Module.Finite R R`), and `R ⧸ J(R) ≃+* R ⧸ ⊥ ≃+* R`
  (`T189_quotientJacobsonEquiv`) transports that to the quotient.
* (←) `J(R) = ⊥` makes the same isomorphism available in reverse, so `IsArtinianRing (R ⧸ J(R))`
  gives `IsArtinianRing R`; then `IsArtinianRing.isSemisimpleRing_iff_jacobson` upgrades
  `J(R) = ⊥` to `IsSemisimpleRing R`.

Note the "semilocal" half of the right-hand side is genuinely doing work only through
`R ⧸ J(R) ≅ R`: with `P6` in hand, "semilocal" is exactly "`R` is Artinian", and the rule is
the standard "semisimple ↔ Artinian + Jacobson radical zero". This is the same Wedderburn-side
lemma `T93`/`T100` and `P24`'s own `symmetric` proof lean on.

"Semiprimitive" is formalized in this repo as `P6` (`J(R) = ⊥`),
which makes the connecting statement phraseable and the proof short. -/
@[dart_ring_theorem]
theorem T189 : P5 R ↔ P24 R ∧ P6 R := by
  dsimp [P5, P24, P6]
  constructor
  · intro h
    have hjac : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
    obtain ⟨e⟩ := T189_quotientJacobsonEquiv hjac
    exact ⟨e.symm.isArtinianRing, hjac⟩
  · rintro ⟨hart, hjac⟩
    obtain ⟨e⟩ := T189_quotientJacobsonEquiv hjac
    have : IsArtinianRing R := e.isArtinianRing
    exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hjac

end DartLean
