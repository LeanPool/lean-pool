/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P66.Def
public import LeanPool.Dart.RingProperties.P67.Def

/-! # Database of Ring Theory logic entry 000049 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T49 : P66.left R ↔ P64.left R ∧ P67.left R := by
  dsimp [P64, P66, P67]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have := h
    exact ⟨PrincipalIdealRing.isNoetherianRing, IsBezout.of_isPrincipalIdealRing R⟩
  · have := h1
    have := h2
    exact IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout

end DartLean
