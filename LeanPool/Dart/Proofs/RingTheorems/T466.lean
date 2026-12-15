/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P120.Def

/-! # Database of Ring Theory logic entry 000466 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000466`: "ring is analytically unramified ===> ring is local".

`P120` ("analytically unramified") is defined (following DART's own wording) as *a local ring
whose `m`-adic completion is reduced*, so localness is literally part of the predicate and the
implication is a projection.  Both properties are `SymmetricRingProperty`s, so no sidedness is
involved.
-/
@[dart_ring_theorem]
theorem T466 : P120 R → P23 R := by
  dsimp [P120, P23]
  rintro ⟨hcomm, hloc, -⟩
  exact hloc

end DartLean
