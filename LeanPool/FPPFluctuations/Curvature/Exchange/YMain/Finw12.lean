/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Main
import LeanPool.FPPFluctuations.Curvature.Marks.VMain.Finish
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Finw12

/-! Unconditional matchChange exists of useful. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **y:main** (pl:4698–4704; constant order pl:4917–4923 and the choices of pl:5000–5004, map-G2
risk 7). Constants: the test constants of l:sec (`c₁, u_*` from l:one, then `ε < ε₀`, `C_ε`,
`λ ≤ λ₀`, as for G1a's deterministic exports), then `h₀, B₀` (after the test thresholds,
  AUD-P4c P9), the polylog `o(1) = C_pl (log n)^{B_pl}`, then `Z`,
the center bound `D₁` (l:center, chosen by the consumer), `D₀, D`; `ξ ↦ b`; `ξ' ↦` dyadic
`h = 2^{-j}`, `j ≥ j₀` ("we may further decrease `h`"); `η ↦ p_*, C_T, k₀`; then `k, t, r`; `S_*`
(deterministic given `r, t` and the fixed parameters); then the problem, the sites, and the change
(`IsMatchChange`). -/
theorem matchChange_exists_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ B₀ : ℝ, 0 < B₀ → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ → ∃ D₀ D : ℝ, D₁ ≤ D₀ ∧ D₀ + 2 ≤ D ∧ 2 * D₁ + 2 < D ∧
    ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ b : ℝ, 0 < b ∧ b < 1 / 4 ∧
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ 1 → ∃ j₀ : ℕ, 4 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
    ∀ η : ℝ, 0 < η → ∃ (pstar : ℝ) (CT : ℝ≥0∞) (k₀ : ℕ), 0 < pstar ∧ CT ≠ ⊤ ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k, ∃ Sstar : ℝ,
    ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k),
      ∃ (Test : Set PairSample)
        (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Set (PairSample × Fresh)),
        IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b
          ((2 : ℝ)⁻¹ ^ j) η pstar CT Sstar r o ō Test T E := by
  exact matchChange_exists_of_useful_of_inputs
    channel_main matchConclusionAt_of_frame
    F hU P hP μ hμ

end FPPCurvature
