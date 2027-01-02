/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.EllipticRank.Statement
import LeanPool.BirchSwinnertonDyer.EllipticRank.UpperOfArithmetic
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Main
import LeanPool.EllipticCurveModularity.RankCircuits.LT.Coda

/-! # Results on ranks of elliptic curves -/

namespace OAI.NumberTheory.EllipticRank

public theorem upper : Upper :=
  upper_of_arithmetic OAI.NumberTheory.RankCircuits.LT.modularity.completion arithmetic

end OAI.NumberTheory.EllipticRank
