/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import LeanPool.SolaUnique.Paper.Conditional.Prelim.Diff
public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Ratio

/-!
# Differentiation of measures (`lem:diff`)

The statement `lem:diff`, proved from `PLaplace.Paper.lem_diff_of_inputs` and the
library results `PLaplace.Radon.ratio_zero_of_singular` and
`PLaplace.Radon.exists_density_ratio_of_le`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:diff`: (d1) the singular ratio tends to `0`, and (d2) under
`ϖ ≤ c m` there is a Borel density `0 ≤ f ≤ c` with `ϖ = f m` and the ratio tends to `f`,
`m`-a.e. on `Q`. -/
theorem lem_diff {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (m ϖ : Measure Q)
    [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ϖ] :
    (ϖ ⟂ₘ m → ∀ᵐ x ∂m,
      Tendsto (Radon.closedBallRatio Q m ϖ x) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) ∧
    ∀ c : NNReal, ϖ ≤ c • m →
      ∃ f : Q → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ (c : ℝ)) ∧
        m.withDensity (fun x => ENNReal.ofReal (f x)) = ϖ ∧
        ∀ᵐ x ∂m, Tendsto (Radon.closedBallRatio Q m ϖ x) (comap Subtype.val (𝓝[>] (0 : ℝ)))
          (𝓝 (f x)) := by
  exact lem_diff_of_inputs PLaplace.Radon.ratio_zero_of_singular
    PLaplace.Radon.exists_density_ratio_of_le Q m ϖ

end PLaplace.Paper

end
