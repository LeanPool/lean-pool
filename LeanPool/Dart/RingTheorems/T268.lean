/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P111.Def

/-! # Database of Ring Theory logic entry 000268 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T268 : P111 R ∧ P1 R → P64.left R ∧ P64.right R := by
  dsimp [P1, P111, P64]
  rintro ⟨⟨hcomm, hD⟩, -⟩
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact hD.toIsDedekindRing.toIsNoetherian

end DartLean
