/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight

/-! # Basis Family Log Height -/

@[expose] public section
namespace OAI

section

namespace Erdos3

/-- Every coordinate of every vector `v i` in the basis `b` has rational log height at most
`p`. -/
def BasisFamilyLogHeight {ι κ V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis ι ℚ V) (v : κ → V) (p : ℝ) : Prop :=
  ∀ i j, rationalLogHeight (b.repr (v i) j) ≤ p

end Erdos3

end

end OAI
