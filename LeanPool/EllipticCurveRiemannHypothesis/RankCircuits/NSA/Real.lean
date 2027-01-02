/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Cast
public import Mathlib.Analysis.Real.Sqrt

/-! # Basic real functions; see also Analytic.lean -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-- `ℝˢ` is notation for `fixed Real`, the internal type of hyperreal numbers. -/
scoped notation "ℝˢ" => fixed Real

/-- The square root on hyperreals, the internal extension `★(Real.sqrt x)` of `Real.sqrt`. -/
@[internal] def hsqrt (x : ℝˢ) : ℝˢ := ★(Real.sqrt x)

/-- The hyperinteger floor of a hyperreal, the internal extension of `⌊x⌋`. -/
@[internal] def hfloor (x : ℝˢ) : ℤˢ := ★(⌊x⌋)
/-- The hyperinteger ceiling of a hyperreal, the internal extension of `⌈x⌉`. -/
@[internal] def hceil (x : ℝˢ) : ℤˢ := ★(⌈x⌉)
/-- The hypernatural floor of a hyperreal, the internal extension of `⌊x⌋₊`. -/
@[internal] def hnfloor (x : ℝˢ) : ℕˢ := ★(⌊x⌋₊)
/-- The hypernatural ceiling of a hyperreal, the internal extension of `⌈x⌉₊`. -/
@[internal] def hnceil (x : ℝˢ) : ℕˢ := ★(⌈x⌉₊)

end OAI.NumberTheory.RankCircuits.NSA
