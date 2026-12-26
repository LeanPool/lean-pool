/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Differentiation of measures, conditional on height differentiation (`lem:diff`)

The conditional version `lem_diff_of_inputs` of `lem:diff`: for locally finite measures `m`, `ϖ` on
an open set `Q ⊆ ℝⁿ`, (d1) if `ϖ ⟂ m`, the closed-ball ratio `ϖ(B̄_ρ(x) ∩ Q) / m(B̄_ρ(x) ∩ Q)` tends
to `0` for `m`-a.e. `x`; (d2) if `ϖ ≤ c m`, then `ϖ = f m` with a measurable `0 ≤ f ≤ c` and the
ratio tends to `f(x)` for `m`-a.e. `x`. The ratio is the `PLaplace.Radon.closedBallRatio`, along the
radii `ρ ↓ 0` that are good (`PLaplace.Radon.GoodClosedBallRadius`).

Premises, both library statements (module
`PLaplace.Library.Measure.BallDifferentiation.Ratio`, not imported here):
* `h_singular`: `PLaplace.Radon.ratio_zero_of_singular`; it gives the first conjunct (d1).
* `h_dominated`: `PLaplace.Radon.exists_density_ratio_of_le`; it gives the second conjunct (d2).

The unconditional theorem `PLaplace.Paper.lem_diff` instantiates the premises with the two height
differentiation theorems.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- Conditional version of `lem:diff`: the statement, from the two library statements
on the differentiation of Radon measures taken as premises. -/
theorem lem_diff_of_inputs
    (h_singular : ∀ {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (m ν : Measure Q) [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν]
      (_hs : ν ⟂ₘ m),
      ∀ᵐ x ∂m, Tendsto (Radon.closedBallRatio Q m ν x) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
        (𝓝 0))
    (h_dominated : ∀ {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (m ν : Measure Q) [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν]
      (C : NNReal) (_hle : ν ≤ C • m),
      ∃ f : Q → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ (C : ℝ)) ∧
        m.withDensity (fun x => ENNReal.ofReal (f x)) = ν ∧
        ∀ᵐ x ∂m, Tendsto (Radon.closedBallRatio Q m ν x) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
          (𝓝 (f x)))
    {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (m ϖ : Measure Q)
    [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ϖ] :
    (ϖ ⟂ₘ m → ∀ᵐ x ∂m,
      Tendsto (Radon.closedBallRatio Q m ϖ x) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) ∧
    ∀ c : NNReal, ϖ ≤ c • m →
      ∃ f : Q → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ (c : ℝ)) ∧
        m.withDensity (fun x => ENNReal.ofReal (f x)) = ϖ ∧
        ∀ᵐ x ∂m, Tendsto (Radon.closedBallRatio Q m ϖ x) (comap Subtype.val (𝓝[>] (0 : ℝ)))
          (𝓝 (f x)) := by
  exact ⟨fun hs => h_singular Q m ϖ hs, fun c hc => h_dominated Q m ϖ c hc⟩

end PLaplace.Paper

end
