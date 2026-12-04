/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P150.Def

/-! # Database of Ring Theory logic entry 000397 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T397 : P150 R → P23 R := by
  dsimp [P150, P23]
  rintro ⟨hcomm, hhens⟩
  exact hhens.toIsLocalRing

end DartLean
