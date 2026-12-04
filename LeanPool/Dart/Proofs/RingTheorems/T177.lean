/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P35.Def
public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import LeanPool.Dart.Proofs.RingTheorems.T195

/-! # Database of Ring Theory logic entry 000177 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- A reversible ring is *semicommutative* (`SI`): `a * b = 0` forces `a * r * b = 0` for every
`r`. Indeed `a * b = 0` gives `b * a = 0`, hence `b * (a * r) = 0`, hence — reversing once more
— `(a * r) * b = 0`.

This is the first step of the classical proof that a reversible ring is 2-primal; the second
step (semicommutative ⟹ 2-primal) is `T195`. -/
theorem semicommutative_of_reversible (hrev : ∀ a b : R, a * b = 0 → b * a = 0)
    (a b r : R) (hab : a * b = 0) : a * r * b = 0 := by
  have h1 : b * a = 0 := hrev a b hab
  have h2 : b * (a * r) = 0 := by rw [← mul_assoc, h1, zero_mul]
  exact hrev b (a * r) h2

/-- DART `LOG_000177`: *reversible ⟹ 2-primal*.

Both `P35` (reversible: `a * b = 0 → b * a = 0`) and `P34` (2-primal, formalized in this repo
as "every minimal prime two-sided ideal is completely prime") are `SymmetricRingProperty`s, so
neither takes a `.left`/`.right` suffix.

The implication is the classical chain reversible ⟹ semicommutative ⟹ 2-primal: the first
step is `semicommutative_of_reversible` above, the second is `T195` (whose proof carries the
m-system / minimal-prime machinery for two-sided ideals, built in `T147`). -/
@[dart_ring_theorem]
theorem T177 : P35 R → P34 R := by
  intro hrev
  refine T195 ?_
  dsimp [P35] at hrev
  dsimp [P32]
  exact fun a b hab r ↦ semicommutative_of_reversible hrev a b r hab

end DartLean
