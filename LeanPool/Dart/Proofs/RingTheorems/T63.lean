/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P37.Def

/-! # Database of Ring Theory logic entry 000063 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000063`: "ring is domain ===> ring is strongly connected".

In a domain the only idempotents are `0` and `1`: from `e * e = e` we get
`e * (e - 1) = 0`, and a domain has no zero divisors. -/
@[dart_ring_theorem]
theorem T63 : P8 R → P37 R := by
  dsimp [P8, P37]
  intro hd e he
  have := hd
  have h : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end DartLean
