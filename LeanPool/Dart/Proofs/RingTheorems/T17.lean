/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P65.Def

/-! # Database of Ring Theory logic entry 000017 -/

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]


/-- DART's `LOG_000017`: a division ring is a left and right principal ideal domain.

`IsDivisionRing.toDivisionRing` gives a `DivisionRing R` structure on the ambient ring, and both
halves are then Mathlib instances: `DivisionRing.isDomain`, and `IsPrincipalIdealRing` via
`IsSimpleModule R R` → `IsSemisimpleRing R` → `IsPrincipalIdealRing R`. -/
@[dart_ring_theorem]
theorem T17 : P2 R → P65.left R ∧ P65.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P2, P65]
  intro h
  let _ := h.toDivisionRing
  exact ⟨inferInstance, inferInstance⟩

end DartLean
