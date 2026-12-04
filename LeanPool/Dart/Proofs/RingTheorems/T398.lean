/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P55.Def
public import LeanPool.Dart.RingProperties.P61.Def

/-! # Database of Ring Theory logic entry 000398 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T398 : P55 R → P61 R := by
  dsimp [P55, P61]
  rintro ⟨hfield, halg⟩
  refine ⟨hfield, ?_⟩
  let : Field R := hfield.toField
  have := halg
  infer_instance

end DartLean
