/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.TestsMemLp

/-! # Slope test -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

/-- The `L²` test obtained by translating the scaled mollifier to `y`. -/
def slopeTest (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (φ.tests_memLp ε y).1.toLp (fun v => φ.rescale ε (y - v))

end GaussianAnalysis.RealMollifier

end
