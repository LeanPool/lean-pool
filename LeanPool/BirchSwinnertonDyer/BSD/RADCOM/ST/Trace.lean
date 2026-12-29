/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Rotation

/-!
# Frobenius trace law for crossing rotations
-/

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- The rotation system realizes the indicated traces. -/
def Rotation.Trace {B : EvalBase} {G : QGroup} (R : Rotation B G) (a : Nat.Primes → ℤ) : Prop :=
  ∀ p : B.good, ∀ ω, 2 * Real.sqrt p.val.val * (R.h p ω : ℍ).re = a p

end OAI.NumberTheory.BSD.RADCOM
