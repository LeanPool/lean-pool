/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P56.Def
public import LeanPool.Dart.RingProperties.P59.Def

/-! # Database of Ring Theory logic entry 000300 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000300`: "ring is Euclidean field ===> ring is Pythagorean field".

`P56` (Euclidean field) is `IsField R` plus an order (`LinearOrder R`, `IsStrictOrderedRing R`)
in which *every nonnegative element is a square*. `P59` (Pythagorean field) is `IsField R` plus
"a sum of two squares is a square". Both are `.ofFieldProperty` wrappers, so the `IsField R`
witness is simply passed through and the content is the second component.

Proof idea: `x * x + y * y` is a sum of two squares, hence `0 ≤ x * x + y * y` in any strictly
ordered ring (`mul_self_nonneg` twice, then `add_nonneg`); the Euclidean hypothesis applied to
that single element produces `z` with `x * x + y * y = z * z`. As in `T315` (quadratically
closed ⟹ Pythagorean), the two-squares shape is inert — the hypothesis is applied to the sum
as one element — but unlike `T315` the order *is* used, to see that the sum is nonnegative.

Handedness: both properties are `SymmetricRingProperty` (via `.ofFieldProperty`, and fields are
commutative), so no left/right choice arises.

The rule is not definitional, but it is close: the ordered structure of `P56` is used only
to certify nonnegativity of the sum. -/
@[dart_ring_theorem]
theorem T300 : P56 R → P59 R := by
  dsimp [P56, P59]
  rintro ⟨hfield, linOrd, hstrict, hsq⟩
  refine ⟨hfield, fun x y ↦ ?_⟩
  let := linOrd
  have := hstrict
  exact hsq (x * x + y * y) (add_nonneg (mul_self_nonneg x) (mul_self_nonneg y))

end DartLean
