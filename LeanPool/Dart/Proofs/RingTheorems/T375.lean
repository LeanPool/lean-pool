/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P119.Def

/-! # Database of Ring Theory logic entry 000375 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000375`: "ring is analytically normal ===> ring is local".

`P119` ("analytically normal") is defined — following DART's own wording, see
`DartLean/Slop/RingProperties/P119/Def.lean` — as *a local ring whose `m`-adic completion is a
normal ring*, so localness is literally the first component of the predicate and the implication
is a projection (exactly as for `T466`, analytically unramified ⟹ local).

Both properties are `SymmetricRingProperty`s, so no sidedness is involved, and no hypothesis
beyond DART's is needed. -/
@[dart_ring_theorem]
theorem T375 : P119 R → P23 R := by
  dsimp [P119, P23]
  rintro ⟨hcomm, hloc, -⟩
  exact hloc

end DartLean
