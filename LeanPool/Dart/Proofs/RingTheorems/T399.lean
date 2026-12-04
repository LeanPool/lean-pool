/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P151.Def
public import LeanPool.Dart.RingProperties.P152.Def

/-! # Database of Ring Theory logic entry 000399 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000399`: "ring is Boolean ===> ring is periodic".

`P152` (Boolean) says every element is idempotent, `a * a = a`; `P151` (periodic) says every
element satisfies `x ^ n = x` for some `n > 1`. Taking `n := 2` for every `x` turns the first
into the second directly, so the proof is just `pow_two` plus the idempotency hypothesis.

No commutativity is used, even though Boolean rings are automatically commutative. -/
@[dart_ring_theorem]
theorem T399 : P152 R → P151 R := by
  dsimp [P152, P151]
  intro h x
  exact ⟨2, Nat.one_lt_two, by rw [pow_two]; exact h x⟩

end DartLean
