/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Cast
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

scoped notation "ℝˢ" => fixed Real

/-! Basic real functions; see also Analytic.lean -/

@[internal] def hsqrt (x : ℝˢ) : ℝˢ := ★(Real.sqrt x)

@[internal] def hfloor (x : ℝˢ) : ℤˢ := ★(⌊x⌋)
@[internal] def hceil (x : ℝˢ) : ℤˢ := ★(⌈x⌉)
@[internal] def hnfloor (x : ℝˢ) : ℕˢ := ★(⌊x⌋₊)
@[internal] def hnceil (x : ℝˢ) : ℕˢ := ★(⌈x⌉₊)

end OAI.NumberTheory.RankCircuits.NSA
