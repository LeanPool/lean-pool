/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P4.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P30.Def

/-! # Database of Ring Theory logic entry 000207 -/

@[expose] public section

namespace DartLean

namespace T207Aux

variable (R : Type*) [Ring R]

/-- In a simple ring the Jacobson radical is `⊥`.

`Ring.jacobson R` is a two-sided ideal (Mathlib instance `(Ring.jacobson R).IsTwoSided`), so in a
simple ring it is either `⊥` or `⊤`; and it is never `⊤`, since `Ring.jacobson_lt_top` holds for
any nontrivial ring — and `IsSimpleRing R` supplies `Nontrivial R`. -/
theorem jacobson_eq_bot_of_isSimpleRing [IsSimpleRing R] : Ring.jacobson R = ⊥ := by
  obtain ⟨_, hI⟩ := isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing R›
  rcases hI (Ring.jacobson R) inferInstance with h | h
  · exact h
  · exact absurd h (Ring.jacobson_lt_top R).ne

/-- When the Jacobson radical vanishes, `R ⧸ J(R)` is (canonically) isomorphic to `R`. -/
def quotientJacobsonEquiv (h : Ring.jacobson R = ⊥) : R ⧸ Ring.jacobson R ≃+* R :=
  (Ideal.quotEquivOfEq h).trans (RingEquiv.quotientBot R)

end T207Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000207`: *"ring is simple Artinian `<==>` ring is semiprimitive AND ring is top
simple Artinian."*

Raw rule: `app = "ring"`, `active = true`, `variety = 1` (equivalence),
`hyps = ring_deduced("has", 0, 4)`,
`concs = ring_deduced("has", 0, 6) AND ring_deduced("has", 0, 30)`. All three side codes are `0`
because `PROP_000004` / `PROP_000006` / `PROP_000030` are `symmetric: true` in DART and are
`SymmetricRingProperty`s here, so no left/right variant is involved.

Unfolded in this repo the statement is

* `P4 R` = `IsSimpleRing R ∧ IsArtinianRing R` ("simple Artinian");
* `P6 R` = `Ring.jacobson R = ⊥` ("semiprimitive");
* `P30 R` = `IsSimpleRing (R ⧸ J(R)) ∧ IsArtinianRing (R ⧸ J(R))` ("top simple Artinian"),

i.e. exactly `P4 R ↔ P6 R ∧ P4 (R ⧸ J(R))`. The proof is assembled here rather than cited.

The mathematical content is small and entirely one-directional in flavour: both directions turn
on the fact that `J(R) = ⊥` makes `R ⧸ J(R) ≃+* R`, at which point "top simple Artinian" and
"simple Artinian" are literally the same statement transported along a ring isomorphism.

* `→` : a simple ring has `J(R) = ⊥` (`T207Aux.jacobson_eq_bot_of_isSimpleRing`: the Jacobson
  radical is a two-sided ideal, hence `⊥` or `⊤` by simplicity, and it is proper by
  `Ring.jacobson_lt_top`, which needs the `Nontrivial R` that `IsSimpleRing R` carries). That is
  `P6 R`, and then `R ⧸ J(R) ≃+* R` transports `IsSimpleRing`/`IsArtinianRing` to give `P30 R`.
* `←` : `P6 R` gives the same isomorphism, and transporting `P30 R` backwards along it yields
  `P4 R`.

Note that Artinian-ness is inert here: this is `LOG_000206` ("simple ↔ semiprimitive ∧ top
simple") with the `IsArtinianRing` conjunct carried along by the very same isomorphism. No
Wedderburn–Artin input is needed.

The zero ring satisfies neither side, since `IsSimpleRing` demands a nontrivial
two-sided-ideal lattice on the left and `IsSimpleRing (R ⧸ J(R))` does the same on the right. -/
@[dart_ring_theorem]
theorem T207 : P4 R ↔ P6 R ∧ P30 R := by
  dsimp [P4, P6, P30]
  constructor
  · rintro ⟨hs, ha⟩
    have _ : IsSimpleRing R := hs
    have _ : IsArtinianRing R := ha
    have hj : Ring.jacobson R = ⊥ := T207Aux.jacobson_eq_bot_of_isSimpleRing R
    exact ⟨hj, IsSimpleRing.of_ringEquiv (T207Aux.quotientJacobsonEquiv R hj).symm hs,
      RingEquiv.isArtinianRing (T207Aux.quotientJacobsonEquiv R hj).symm⟩
  · rintro ⟨hj, hs, ha⟩
    have _ : IsArtinianRing (R ⧸ Ring.jacobson R) := ha
    exact ⟨IsSimpleRing.of_ringEquiv (T207Aux.quotientJacobsonEquiv R hj) hs,
      RingEquiv.isArtinianRing (T207Aux.quotientJacobsonEquiv R hj)⟩

end DartLean
