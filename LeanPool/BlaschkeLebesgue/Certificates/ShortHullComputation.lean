/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullSecantComputation
public import LeanPool.BlaschkeLebesgue.Certificates.CompletionBudget

/-! Comparisons for a radius interval in the adaptive clipped-hull certificate. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.CompletionBudget

open ClippedHull FixedPoint

/-- Combine the domain, secant and target volume checks on a squared-radius tile. -/
def radiusCheck (i levels : ℕ) : Bool :=
  let z := radiusSquaredCut i levels
  let z' := radiusSquaredCut (i+1) levels
  let E := secantBudget i levels
  let A := 16 * (3/8-z')
  let response : ℚ := 8/23 * (3*(153/100000) + (-601/100000 + 2*(317/20000))*A)
  decide (radiusSquaredLow ≤ z ∧ 1/4 < z ∧ z ≤ z' ∧ z' ≤ 3/8 ∧ 0 < E ∧ E ≤ 2/25) &&
    (rationalInterval 64 z z).sqrtCheck && (rationalInterval 64 z' z').sqrtCheck &&
    match secantEvaluation 64 8 i levels with
    | none => false
    | some (s,m) => s.positiveCheck && decide (response - 24/23 * average A < dyadic 64 m.lo)

end BlaschkeLebesgue.Certificates.CompletionBudget
