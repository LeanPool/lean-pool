/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Flux.Solver
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Fields
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Second

/-! # Main XTR statement -/

namespace OAI.NumberTheory.RankCircuits.XTR

public theorem solver : OAI.NumberTheory.EllipticRank.Flux.Solver :=
  fun n h => (h.fields n).output

end OAI.NumberTheory.RankCircuits.XTR
