/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P46.Def

/-! # Database of Ring Theory logic entry 000034 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000034`: von Neumann regular ⟹ π-regular.

`P14 R` (von Neumann regular) says `∀ x, ∃ y, x = x * y * x`, and `P46 R` (π-regular) says
`∀ a, ∃ x n, 0 < n ∧ a ^ n * x * a ^ n = a ^ n`. π-regularity is literally the statement that
*some* positive power of each element is von Neumann regular, so von Neumann regularity is the
`n = 1` special case: given `a`, take the regularity witness `y` for `a` itself and `n = 1`,
and `a ^ 1 * y * a ^ 1 = a * y * a = a = a ^ 1`.

With this repo's own elementwise `P14` and `P46` the implication is a one-line instantiation.

Both properties are `SymmetricRingProperty`, so there is no sidedness caveat (DART's rule uses
`side = 0` on both `ring_deduced` calls).

One nearby accuracy note, already recorded in `P46/Def.lean` rather than here: DART's text
for `PROP_000046` omits the positivity constraint on `n`, which would make every ring
π-regular via `n = 0`. `P46` adds the standard `0 < n`; this theorem is proved against that
(stronger, non-degenerate) reading, so it is not weakened by the fix. -/
@[dart_ring_theorem]
theorem T34 : P14 R → P46 R := by
  dsimp [P14, P46]
  intro h a
  obtain ⟨y, hy⟩ := h a
  exact ⟨y, 1, Nat.one_pos, by simpa using hy.symm⟩

end DartLean
