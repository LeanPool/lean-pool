/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P111.Def
public import LeanPool.Dart.RingProperties.P65.Def
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # Database of Ring Theory logic entry 000467 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T467 : P111 R ∧ P23 R → P65.left R ∧ P65.right R := by
  dsimp [P23, P111, P65]
  rintro ⟨⟨hcomm, hD⟩, hloc⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨hD.toIsDomain, IsDedekindDomain.isPrincipalIdealRing R⟩

end DartLean
