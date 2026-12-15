/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.RingProperties.P115.Def

/-! # Database of Ring Theory logic entry 000304 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T304 : P54 R → P115 R := by
  dsimp [P54, P115]
  intro hfield
  let : Field R := hfield.toField
  have hcomm : IsMulCommutative R := ⟨⟨hfield.mul_comm⟩⟩
  refine ⟨hcomm, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  infer_instance

end DartLean
