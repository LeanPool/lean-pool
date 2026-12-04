/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.RingProperties.P70.Def

import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Database of Ring Theory logic entry 000020 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000020`: "ring is semisimple ⟹ ring is hereditary on the left and right".

`P5` (semisimple) is a `SymmetricRingProperty`, so the left-handed statement proved here also
gives the right-handed conclusion `P70.right R` by instantiating at `R := Rᵐᵒᵖ`
(`P5 Rᵐᵒᵖ` follows from `P5 R` by `SymmetricRingProperty.symmetric`). -/
@[dart_ring_theorem]
theorem T20 : P5 R → P70.left R ∧ P70.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P5, P70]
  intro h I
  exact Module.projective_of_isSemisimpleRing R I

end DartLean
