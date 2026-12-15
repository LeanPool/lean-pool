/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P64.Def

public import Mathlib.RingTheory.HopkinsLevitzki

/-! # Database of Ring Theory logic entry 000009 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Artinian ⟹ Noetherian: Hopkins–Levitzki, `Mathlib.RingTheory.HopkinsLevitzki`. -/
@[dart_ring_theorem]
theorem T9 : P63.left R → P64.left R := by
  dsimp [P63, P64]
  intro h
  infer_instance

end DartLean
