/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P43.Def
public import LeanPool.Dart.RingProperties.P149.Def

/-! # Database of Ring Theory logic entry 000393 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T393 : P43 R → P149 R := by
  dsimp [P43, P149]
  intro h
  infer_instance

end DartLean
