/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.RingProperties.P59.Def

/-! # Database of Ring Theory logic entry 000333 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000333`: "ring is Pythagorean field ===> ring is field".

**This rule is vacuous under our encoding.** `P59` (Pythagorean field) is stated with
`SymmetricRingProperty.ofFieldProperty`, which already bundles an `IsField R` witness alongside
the sum-of-squares condition `∀ x y, ∃ z, x * x + y * y = z * z`; and `P54` is exactly
`IsField R`. So the theorem is the first projection of `P59`'s existential — the
sum-of-squares content is never used.

That is faithful to DART, where "Pythagorean field" is `commutative_only` and a *field*
property by definition, so the implication is a definitional containment there too rather than
a mathematical fact. It is recorded here because DART's rule table lists it, not because it
carries information: the sum-of-squares condition alone (over a bare `Ring R`) would *not*
imply `IsField R`, so nothing weaker is provable. -/
@[dart_ring_theorem]
theorem T333 : P59 R → P54 R := by
  dsimp [P59, P54]
  rintro ⟨hi, -⟩
  exact hi

end DartLean
