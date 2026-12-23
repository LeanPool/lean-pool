/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-! # Sosilem: Ball Energy -/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `sosilem#ball-energy`: a finite signed measure on the open ball
`Bᵣ = euclidBall x₀ r` is an energy measure if a single constant `c` bounds
`|∫ φ dκ|` by `c ‖φ‖_{W^{1,p}(Bᵣ)}` for every compactly supported smooth test in `Bᵣ`. -/
def IsBallEnergyMeasure {n : ℕ} (x₀ : Fin n → ℝ) (r : ℝ) (_hr : 0 < r)
    (p : ℝ) [Fact (1 ≤ p)]
    (κ : SignedMeasure ↥(euclidBall x₀ r : Set (Fin n → ℝ))) : Prop :=
  IsEnergyMeasure Problem.dirichlet (euclidBall x₀ r)
    (Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)) p κ

end PLaplace.Paper

end
