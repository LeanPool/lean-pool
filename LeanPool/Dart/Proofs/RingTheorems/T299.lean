/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.RingProperties.P113.Def

/-! # Database of Ring Theory logic entry 000299 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T299 : P113 R ∧ P1 R → P65.left R ∧ P65.right R := by
  dsimp [P1, P113, P65]
  rintro ⟨⟨hcomm, h, -⟩, -⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : EuclideanDomain R := h.toEuclideanDomain
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨inferInstance, EuclideanDomain.instIsPrincipalIdealRing⟩

end DartLean
