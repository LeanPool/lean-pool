/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.RingProperties.P68.Def
public import LeanPool.Dart.RingProperties.P114.Def

import Mathlib.RingTheory.Bezout

/-! # Database of Ring Theory logic entry 000312 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T312 : P1 R ∧ P65.left R ↔ (P68.left R ∧ P68.right R) ∧ P1 R ∧ P114 R := by
  dsimp [P1, P65, P68, P114]
  constructor
  · rintro ⟨hc, hdom, hpir⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hbez : IsBezout R := IsBezout.of_isPrincipalIdealRing R
    have hufm : UniqueFactorizationMonoid R := (IsBezout.tfae.out 2 3).mp hpir
    have h68 : P68.left R := ⟨hdom, hbez⟩
    exact ⟨⟨h68, RingProperty.right_of_isMulCommutative hc h68⟩, hc, hc, hdom, hufm⟩
  · rintro ⟨⟨⟨hdom, hbez⟩, -⟩, hc, hc', hdom', hufm⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hpir : IsPrincipalIdealRing R := (IsBezout.tfae.out 2 3).mpr hufm
    exact ⟨hc, hdom, hpir⟩

end DartLean
