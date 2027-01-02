/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Numerical envelope environment -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

/-- The housing environment with dimension `q^200` and exponential parameters determined by `q` and
`L`. -/
def envelope (q : ℕ) (L : ℝ) : Housing.Env where
  d := q ^ 200
  s := Real.exp (- (q : ℝ)^40)
  zmin := Real.exp L
  M := Real.exp (L^20)
  eps := Real.exp (-L^30)

end OAI.NumberTheory.EllipticRank.Geo
