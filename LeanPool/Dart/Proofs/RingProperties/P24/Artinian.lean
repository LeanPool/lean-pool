/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.RingProperties.P63.Def

/-! # An Artinian ring is semilocal

`P24` ("semilocal", `PROP_000024`) is *defined* as `IsArtinianRing (R ⧸ Ring.jacobson R)`, so the
step from `P63` ("Artinian", `PROP_000063`) is not the classical "Artinian rings have only
finitely many maximal ideals" argument at all — it is simply **"a quotient of an Artinian ring is
Artinian"**, which Mathlib already has in the strongest form
(`Function.Surjective.isArtinianRing`).  No commutativity, no chain-condition bookkeeping, no
prime-avoidance.

This is the noncommutative statement, and it needs only *one* side: `IsArtinianRing R` is the DCC
on **left** ideals, and `Ideal.Quotient.mk` is a surjective ring hom, so `R ⧸ J(R)` is left
Artinian; `P24` is a `SymmetricRingProperty`, so that single hypothesis already delivers both of
DART's recorded sides.

DART itself derives this fact through two of its own rules rather than directly: `LOG_000008`
(`T8 : P63.left R ∨ P63.right R → P20 R`, Artinian ⟹ semiprimary) followed by `LOG_000093`
(`T93 : P20 R ↔ P21 R ∧ P24 R`).  There is no DART rule stating "Artinian ⟹ semilocal"
directly; the composite route needs `J(R)` nilpotent as an intermediate, which the direct proof
below does not.
-/

@[expose] public section

universe u

namespace DartLean



/-- `P24 R` unfolds to "`R ⧸ J(R)` is Artinian" — the bridge between DART's property bundle and
the Mathlib predicate. -/
theorem p₂₄_iff_isArtinianRing_quotient_jacobson (R : Type u) [Ring R] :
    P24 R ↔ IsArtinianRing (R ⧸ Ring.jacobson R) := Iff.rfl

/-- **A (left) Artinian ring is semilocal**: `R ⧸ J(R)` is a quotient of `R`, and quotients inherit
the descending chain condition. -/
theorem p₂₄_of_isArtinianRing (R : Type u) [Ring R] [IsArtinianRing R] : P24 R :=
  Ideal.Quotient.mk_surjective.isArtinianRing

/-- `PROP_000063` (on either side) implies `PROP_000024`.  Stated on `RingProperty.left`/`.right`
so it can be applied straight to a ring's recorded `P63` fact; `P24` is symmetric, so one
conclusion covers both of DART's sides. -/
theorem p₂₄_of_p₆₃ {R : Type u} [Ring R] : P63.left R ∨ P63.right R → P24 R :=
  SymmetricRingProperty.of_left_or_right_imp
    (fun S _ h ↦ haveI : IsArtinianRing S := h; p₂₄_of_isArtinianRing S)

end DartLean
