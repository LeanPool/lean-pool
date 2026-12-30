/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Endgame
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Modularity

/-! # Modularity of elliptic curves over the rational numbers -/

public section

namespace OAI.NumberTheory.RankCircuits.LT

/-- Every elliptic curve over `ℚ` is modular: a weight-two cusp form matches all its local
polynomials, including those at the primes of bad reduction. -/
theorem modularity : XL.Modularity :=
  fun E _ => XL.EC.modular E

end OAI.NumberTheory.RankCircuits.LT
