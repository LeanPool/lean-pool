/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.EllipticRank.Statement
public import LeanPool.EllipticCurveModularity.RankCircuits.Arithmetic
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.HW.Radial

/-! # Upper bound on elliptic rank from arithmetic input -/

namespace OAI.NumberTheory.EllipticRank

open OAI.NumberTheory.RankCircuits

/-- To prove the Upper statement it suffices to obtain the OAI.NumberTheory.RankCircuits
arithmetic conclusions including the existence statement (without assumptions). -/
public theorem upper_of_arithmetic (hex : CompletionExistence) (har : Arithmetic) : Upper := by
  intro E hE
  constructor
  · obtain ⟨L, _, hL⟩ := hex E hE
    exact ⟨L, hL.1, fun _ h => OAI.NumberTheory.RankCircuits.HW.IsLFunction.unique h hL.1⟩
  intro L hL
  obtain ⟨hb, _, hr⟩ := har E hE
  exact ⟨fun _ hs => hr.nonzero (OAI.NumberTheory.RankCircuits.HW.IsLFunction.continued hL)
      (by linarith), hb L hL⟩

end OAI.NumberTheory.EllipticRank
