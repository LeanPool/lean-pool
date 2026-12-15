/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.RingProperties.P173.Def

/-! # Database of Ring Theory logic entry 000525 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The shared mathematical core of DART's `LOG_000525` and `LOG_000528`:
*commutative + ideals totally ordered ↔ valuation ring*. Both DART rules are this statement
with a different (but, by `RingProperty.left_iff_right_of_isMulCommutative`, equivalent)
packaging of the sidedness of `P76`.

The commutativity conjunct is **inert**: `P173` is built with
`SymmetricRingProperty.ofCommRingProperty`, so it already bundles an `IsMulCommutative R`
witness, and the `P1` on the left is literally that witness passed through. The only real
content is Mathlib's `PreValuationRing.iff_ideal_total` — for a commutative ring,
`∀ a b, ∃ c, a * c = b ∨ b * c = a` is equivalent to `∀ I J : Ideal R, I ≤ J ∨ J ≤ I`
(one direction is `Ideal.span_singleton_le_span_singleton`, the other `le_total` for the
divisibility preorder). -/
theorem T525_core : P1 R ∧ P76.left R ↔ P173 R := by
  dsimp [P1, P76, P173]
  constructor
  · rintro ⟨hcomm, htot⟩
    refine ⟨hcomm, ?_⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact PreValuationRing.iff_ideal_total.mpr ⟨fun I J ↦ htot I J⟩
  · rintro ⟨hcomm, hval⟩
    refine ⟨hcomm, ?_⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact fun I J ↦ (PreValuationRing.iff_ideal_total.mp hval).total I J

/-- DART `LOG_000525` (`variety = 1`): *"ring is commutative AND ring is uniserial ring on the
left or right **<==>** ring is valuation ring."*

**Sidedness.** DART tags `PROP_000076` (uniserial) with side code `4` ("on the left or right"),
so the hypothesis is a genuine *disjunction* `P76.left R ∨ P76.right R` (compare `T112`). Under
the accompanying commutativity hypothesis the disjunction is vacuous —
`RingProperty.left_iff_right_of_isMulCommutative` shows the two disjuncts are equivalent for a
commutative ring — so this rule and `LOG_000528` (which uses the side-`1` conjunction) are the
    same statement; see
`DartLean/Slop/RingTheorems/T528.lean`, which is derived from the shared core
`T525_core` here.

**Degenerate parts.** Two of them:
* the `P1` (commutative) conjunct is *definitionally* present on the right as well, because
  `P173` is defined via `SymmetricRingProperty.ofCommRingProperty` and therefore carries its own
  `IsMulCommutative R` witness; the `←` direction just projects it out;
* the "left or right" side condition is never exercised, per the previous paragraph.

**Real content.** What remains is genuine (though short): `PreValuationRing.iff_ideal_total`.
Note that `P173` uses Mathlib's `PreValuationRing`, which unlike `ValuationRing` does not require
`IsDomain`. -/
@[dart_ring_theorem]
theorem T525 : P1 R ∧ (P76.left R ∨ P76.right R) ↔ P173 R := by
  constructor
  · rintro ⟨hcomm, h | h⟩
    · exact T525_core.mp ⟨hcomm, h⟩
    · exact T525_core.mp ⟨hcomm, (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr h⟩
  · intro h
    obtain ⟨hcomm, htot⟩ := T525_core.mpr h
    exact ⟨hcomm, Or.inl htot⟩

end DartLean
