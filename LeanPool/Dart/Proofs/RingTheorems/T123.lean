/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.AraLemma1
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingProperties.P27.Def

/-! # Database of Ring Theory logic entry 000123 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- **Strongly π-regular specialization of Ara's Theorem 2**:
*every regular nilpotent element of every corner `fRf` of a strongly
π-regular ring is unit-regular in that corner.*

Proved in `DartLean/Slop/Regular/AraLemma1.lean`, by Ara's Lemma 1 — the ladder of left-ideal
decompositions built by repeated use of the exchange property — run elementwise inside `R`; see
`AraStableRange.NilpotentRegularCornerUnitRegular` for the exact reading of the statement.

Two remarks on the shape of this input.

* It is sharp: `AraStableRange.exists_unit_of_regular_sq_zero` proves it in **every** ring for
  the elements with `A² = 0`, and by Ara–O'Meara [*The nilpotent regular element problem*,
  arXiv:1509.08862] it is **false** in a general ring for higher nilpotency index — so the
  hypothesis `h` (through the exchange property) is genuinely consumed, and no elementwise
  identity can prove it.
* It is a genuine *weakening* of the goal, not a hypothesis-dropping restatement: if `R` has
  stable range 1 then so does every corner `fRf`
  (`CamilloKhurana.exists_isUnit_corner_of_isStableRange1`), and a regular element of a ring
  with stable range 1 is unit-regular (`AraStableRange.exists_unit_of_isStableRange1_elem`). -/
private theorem T123_nilpotent_regular_corner
    (h : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) :
    AraStableRange.NilpotentRegularCornerUnitRegular R :=
  AraLemma1.nilpotentRegularCornerUnitRegular h

/-- **Ara's theorem**: a strongly π-regular ring has (left) stable range 1.

Stated here in the raw elementwise form of `P45`/`P27`, stripped of the `RingProperty`
wrappers: from `∀ x, ∃ n > 0, ∃ y, xⁿ = xⁿ⁺¹ y` (strong π-regularity) and `x * a + b = 1`
(i.e. `Ra + Rb = R` with a witness) produce `y` with `a + y * b` a unit.

This is P. Ara, *Strongly π-regular rings have stable range one*, Proc. Amer. Math. Soc.
**124** (1996), 3293–3298, and the formalization follows the route of his Theorem 4:

* Camillo–Yu [Trans. AMS **347** (1995), Lemma 2 + Theorem 3] reduce stable range 1 to the
  unit-regularity of the regular elements — `AraStableRange.isStableRange1_of_idempotent` and
  `AraStableRange.isStableRange1_of_forall_regular_unitRegular`.  The exchange property that
  Camillo–Yu's Lemma 2 needs is *derived* here, in Nicholson's elementwise criterion (4)
  (`AraStableRange.exists_left_witnesses`), from Azumaya's commuting idempotent.
* Ara's Theorem 3 (Fitting) reduces that to the regular nilpotent elements of the corners —
  `AraStableRange.exists_unit_of_regular`.

The specialization of Ara's Theorem 2 to corners of strongly π-regular rings is
`AraLemma1.nilpotentRegularCornerUnitRegular`, used here as `T123_nilpotent_regular_corner`. -/
private theorem T123_ara (h : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y)
    (a b x : R) (hx : x * a + b = 1) : ∃ y : R, IsUnit (a + y * b) :=
  AraStableRange.isStableRange1_of_nilpotentRegularCorner h
    (T123_nilpotent_regular_corner h) a b x hx

/-- DART `LOG_000123`: *"ring is strongly π-regular ===> ring is stable range 1."*

`P45 R` is `∀ x, ∃ n > 0, ∃ y, xⁿ = xⁿ⁺¹ y` (the chain `xR ⊇ x²R ⊇ ⋯` of principal
ideals stabilizes); `P27 R` is `∀ a b x, x * a + b = 1 → ∃ y, IsUnit (a + y * b)`.

The mathematical content is Ara's theorem (1996). The implication is strictly stronger than
`LOG_000122`
("strongly π-regular ⟹ clean"), since clean rings need not have stable range 1. Both DART
`ring_deduced` calls carry `side = 0`, matching this repo's left-handed convention, and the
`symmetric = true` flag is consistent (Dischinger for `P45`, Vaserstein for `P27`, both already
proved in this repo).

The proof is `T123_ara`; its hard input, Ara's Theorem 2, is
`AraLemma1.nilpotentRegularCornerUnitRegular`. -/
@[dart_ring_theorem]
theorem T123 : P45 R → P27 R := by
  dsimp [P45, P27]
  intro h a b x hx
  exact T123_ara h a b x hx

end DartLean
