/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P115.Def
public import LeanPool.Dart.RingProperties.P23.Def

/-! # Database of Ring Theory logic entry 000282 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T282 : P115 R → P23 R := by
  dsimp [P115, P23]
  rintro ⟨hcomm, hreg⟩
  exact hreg.toIsLocalRing

end DartLean
