/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P58.Def
public import LeanPool.Dart.RingProperties.P60.Def

/-! # Database of Ring Theory logic entry 000310 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000310`: "ring is ordered field ===> ring is characteristic 0 field".

Both properties are built with `.ofFieldProperty`, so both sides carry the same `IsField R`
witness and it is simply passed through; the mathematical content is entirely in the second
component. `P58` supplies a `LinearOrder R` together with `IsStrictOrderedRing R`, and Mathlib's
`IsStrictOrderedRing.toCharZero` (the usual `0 < 1 < 1 + 1 < ⋯` argument, so no `n • 1` can
vanish) turns exactly that into `CharZero R`.

Note the field structure is *not* needed for the characteristic-zero conclusion — any strictly
ordered ring is already of characteristic zero — so under our encoding the "field" half of the
hypothesis only serves to match `P60`'s own field wrapper. -/
@[dart_ring_theorem]
theorem T310 : P58 R → P60 R := by
  dsimp [P58, P60]
  rintro ⟨hfield, linOrd, hstrict⟩
  let := linOrd
  have := hstrict
  exact ⟨hfield, IsStrictOrderedRing.toCharZero⟩

end DartLean
