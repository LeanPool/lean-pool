/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P94.Def

/-! # Database of Ring Theory logic entry 000002 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T2 : P1 R → P94.left R ∧ P94.right R := by
  dsimp [P1, P94]
  intro h
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨?h, RingProperty.right_of_isMulCommutative h ?h⟩
  exact ⟨inferInstance⟩

end DartLean
