/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Cylinder -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.GaussianSobolev

/-- A smooth cylindrical test specified by finitely many Hilbert-space directions. -/
structure Cylinder (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The number of coordinates read by the cylindrical test. -/
  dimension : ℕ
  /-- The Hilbert-space directions read by the cylindrical test. -/
  directions : Fin dimension → H
  /-- The smooth compactly supported test on the finite coordinate vector. -/
  test : (Fin dimension → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ test
  compact : HasCompactSupport test

end GaussianAnalysis.GaussianSobolev

end
