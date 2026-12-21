/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Geometry.MixedCoordinateTransfer

/-! # Translating equivalent representatives on a nilmanifold -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open RationalFilteredNilmanifold NilpotentLieBCHGroup

theorem RationalFilteredNilmanifold.observable_frozen_right_eq
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (u : D.Space → ℂ)
    (a b r r' : D.RealGroup)
    (h : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk r') :
    u (QuotientGroup.mk (a * b * r)) = u (QuotientGroup.mk (a * b * r')) :=
  congrArg (fun x : D.Space => u ((a * b) • x)) h

end Erdos3

end

end OAI
