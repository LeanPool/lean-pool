/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P43.Def
public import LeanPool.Dart.RingProperties.P54.Def

import Mathlib.RingTheory.LittleWedderburn

/-! # Database of Ring Theory logic entry 000260 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T260 : P8 R ∧ P43 R ↔ P54 R ∧ P43 R := by
  dsimp [P8, P43, P54]
  constructor
  · rintro ⟨hdom, hfin⟩
    have := hdom
    have := hfin
    exact ⟨Finite.isDomain_to_isField R, hfin⟩
  · rintro ⟨hfield, hfin⟩
    let : Field R := hfield.toField
    exact ⟨inferInstance, hfin⟩

end DartLean
