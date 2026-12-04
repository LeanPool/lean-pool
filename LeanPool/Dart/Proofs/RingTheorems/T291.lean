/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P43.Def
public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.RingProperties.P61.Def

/-! # Database of Ring Theory logic entry 000291 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T291 : P54 R ∧ P43 R → P61 R := by
  dsimp [P43, P54, P61]
  rintro ⟨hfield, hfin⟩
  refine ⟨hfield, ?_⟩
  let : Field R := hfield.toField
  have := hfin
  infer_instance

end DartLean
