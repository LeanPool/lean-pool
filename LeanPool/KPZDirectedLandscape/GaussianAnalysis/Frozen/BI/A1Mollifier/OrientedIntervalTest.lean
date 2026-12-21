/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedIntervalMemLp

/-! # Oriented interval test -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis

/-- The oriented interval viewed as an `L²` test function. -/
def orientedIntervalTest (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (orientedInterval_memLp y).toLp (orientedInterval y)

end GaussianAnalysis

end
