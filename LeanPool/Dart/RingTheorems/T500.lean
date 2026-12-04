/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.RingProperties.P160.Def

/-! # Database of Ring Theory logic entry 000500 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T500 : P160 R → P65.left R ∧ P65.right R := by
  dsimp [P160, P65]
  rintro ⟨hcomm, hdom, hdvr⟩
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨hdom, hdvr.toIsPrincipalIdealRing⟩

end DartLean
