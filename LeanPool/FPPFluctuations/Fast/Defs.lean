/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs

/-! # Fast-ball events (Lemma `fast`, growth.tex l.449–453) -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open scoped ENNReal


namespace FPPFluctuations.Fast

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- `G` is a fast-ball event at `z` (Lemma `fast`, l.449–453): it is determined by the noise in
`B(z, r)` and, for every extension of that noise (almost surely, which is what the replacement
couplings consume), `T(x,y) ≤ (1−κ)|x−y| + δr` for `|x−z|, |y−z| ≤ r+2`. -/
def IsFastEvent (X : Setting.{u} 1) (κ δ r : ℝ) (z : Pt 1) (G : Set X.Ω) : Prop :=
  MeasurableSet[X.info (Metric.closedBall z r)] G ∧
    ∀ᵐ ω ∂X.P, ω ∈ G → ∀ x ∈ Metric.closedBall z (r + 2), ∀ y ∈ Metric.closedBall z (r + 2),
      X.passTime ω x y ≤ (1 - κ) * dist x y + δ * r

end FPPFluctuations.Fast
