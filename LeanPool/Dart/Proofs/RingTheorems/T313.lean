/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.RingProperties.P111.Def

/-! # Database of Ring Theory logic entry 000313 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T313 : P1 R ∧ (P65.left R ∨ P65.right R) → P111 R := by
  rintro ⟨hc, hdomOr⟩
  dsimp [P1] at hc
  have hdomL : P65.left R :=
    hdomOr.elim id fun h => (RingProperty.left_iff_right_of_isMulCommutative hc).mpr h
  dsimp [P65] at hdomL
  obtain ⟨hdom, hpir⟩ := hdomL
  dsimp [P111]
  refine ⟨hc, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have := hdom
  have := hpir
  exact IsPrincipalIdealRing.isDedekindDomain R

end DartLean
