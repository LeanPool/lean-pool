/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.TestsMemLp

/-! # Interval test -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

/-- The mollified oriented interval as an element of real `L²`. -/
def intervalTest (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (φ.tests_memLp ε y).2.toLp (φ.intervalFunction ε y)

end GaussianAnalysis.RealMollifier

end
