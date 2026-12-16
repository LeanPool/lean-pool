/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.HeightExclusion
public import LeanPool.BealConjecture.Klein.Physical
public import LeanPool.BealConjecture.Klein.Geometry
public import LeanPool.BealConjecture.Klein.Initial
public import LeanPool.BealConjecture.Klein.Sieve
public import LeanPool.BealConjecture.Klein.Conclude
public import LeanPool.BealConjecture.Klein.Verify

/-!
# (3,4,7) after the height bound

-/

@[expose] public section

namespace OAI.NumberTheory.Beal.Klein

/-- No primitive solution to U⁴ + V³ = Z⁷ in nonzero signed integers
with height ≤ 2²⁴⁰. -/
theorem finite347 : HeightExclusion := by
  intro u v z eqn hu hv hz gcd ub vb zb
  exact Elimination.conclude Sieve.boxGoal (Initial.candidateGoal Sieve.siftGoal)
    Elimination.verified ⟨u, v, z, eqn, hu, hv, hz, gcd, ub, vb, zb⟩

end OAI.NumberTheory.Beal.Klein
