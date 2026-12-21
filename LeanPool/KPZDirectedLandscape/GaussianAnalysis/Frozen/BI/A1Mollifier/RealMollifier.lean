/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Real mollifier -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace GaussianAnalysis

structure RealMollifier where
  toFun : ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ toFun
  even : Function.Even toFun
  nonneg : ∀ x, 0 ≤ toFun x
  support_subset : tsupport toFun ⊆ Icc (-radius) radius
  integrable : Integrable toFun
  integral_eq_one : ∫ x, toFun x = 1

end GaussianAnalysis

end
