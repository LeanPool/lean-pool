/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P32.Def
public import LeanPool.Dart.RingProperties.P40.Def

import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000180 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- Helper for `T180`: in a semicommutative ring, an idempotent `e` satisfies `e * x * e = e * x`
and `e * x * e = x * e` for every `x`.

`e` idempotent gives `e * (1 - e) = 0` and `(1 - e) * e = 0`, and semicommutativity inserts an
arbitrary `x` into each: `e * x * (1 - e) = 0` and `(1 - e) * x * e = 0`. Expanding the two
identities gives the two claims.

Named with the `T180` prefix so it cannot clash with the independently proved helpers of sibling
`LOG_*` theorem files that also unfold `P32`. -/
theorem T180_mul_self_of_semicommutative (h : P32 R) {e : R} (he : e * e = e) (x : R) :
    e * x * e = e * x ∧ e * x * e = x * e := by
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have k1 : e * x * (1 - e) = 0 := h e (1 - e) h1 x
  have k2 : (1 - e) * x * e = 0 := h (1 - e) e h2 x
  constructor
  · have h3 : e * x - e * x * e = 0 := by rw [← k1]; noncomm_ring
    exact (sub_eq_zero.mp h3).symm
  · have h3 : x * e - e * x * e = 0 := by rw [← k2]; noncomm_ring
    exact (sub_eq_zero.mp h3).symm

/-- DART `LOG_000180` (variety 0): *"ring is semicommutative ===> ring is Abelian."*

`P32` (semicommutative / SI / zero-insertive) is `∀ a b, a * b = 0 → ∀ x, a * x * b = 0`;
`P40` ("Abelian" in the noncommutative-ring-theory sense) is `∀ e, IsIdempotentElem e →
∀ x, e * x = x * e`, i.e. every idempotent is central. Both are `SymmetricRingProperty`s, so
the statement is spelled `P32 R → P40 R` with no `.left`/`.right` decoration, matching DART's
`[symmetric]` marking of the rule.

Proof: for an idempotent `e`, both `e * (1 - e) = 0` and `(1 - e) * e = 0`. Semicommutativity
inserts an arbitrary `x` between the factors of each, yielding `e * x * e = e * x` from the
first and `e * x * e = x * e` from the second; chaining them gives `e * x = x * e`.

Only the `a = e`, `b = 1 - e` (and swapped) instances of semicommutativity are used. -/
@[dart_ring_theorem]
theorem T180 : P32 R → P40 R := by
  dsimp [P32, P40]
  intro h e he x
  obtain ⟨h1, h2⟩ := T180_mul_self_of_semicommutative h he.eq x
  rw [← h1, h2]

end DartLean
