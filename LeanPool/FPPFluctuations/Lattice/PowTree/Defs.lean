/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The tangent and error scale used in the binary-tree estimate of `power.tex`. -/

public section

namespace FPPLattice

open CurvatureVariance

/-- The linear tangent price in the chart of slope `t`. -/
@[expose] noncomputable def powTangent (μ : PtNorm 1) (t : ℝ) (x : Pt 1) : ℝ :=
  x.fst * slopeCost μ t + deriv (slopeCost μ) t * (x.snd 0 - t * x.fst)

/-- The larger tangent excess and the sum of the two fluctuation envelopes. -/
@[expose] noncomputable def powErrorScale (μ : PtNorm 1) (n : ℕ) (t w : ℝ) : ℝ :=
  n * max (slopeCost μ (t - w / (2 * n)) - slopeCost μ t +
            deriv (slopeCost μ) t * (w / (2 * n)))
          (slopeCost μ (t + w / (2 * n)) - slopeCost μ t -
            deriv (slopeCost μ) t * (w / (2 * n))) +
    envelopeB μ (1 / 10) 1 n (t - w / (2 * n)) + envelopeB μ (1 / 10) 1 n (t + w / (2 * n))

end FPPLattice
