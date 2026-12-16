/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Approaching
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Bounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.LayeredValue
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.PricedCost
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Separation
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CX-SEP. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **Adapter identity, walks** (dynamic-programming identity between G1b's adapter and G1a, first
needed
here; AUD-P3 P32, G1bR open item 5): the priced cost of G1b's adapter for problem `J` of `pr`
(`problemInitPrice`, `problemFinalPrice`) of a full walk is G1a's full value of class `problemCls
  J`.
Proof: `arrival … 0` is `problemInitPrice`, the final price is `contFromEnd … 0`, and the reduced
  cost is the
kernel cost by `kernelPrice_eq_tangentLine` (CG-DEFS) at `|t| ≤ 5/4`. -/
theorem pricedCost_eq_fullValue (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (ht : |t| ≤ 5 / 4) (L : ℕ)
    (pr : LayerProblem) (J : Fin 2) (ω : Config 1) (W : FullWalk L pr.m) :
    pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω W.walk =
      fullValue μ t L pr (problemCls J) ω W := by
  exact @pricedCost_eq_fullValue_of_inputs
    @kernelPrice_eq_tangentLine
    F _ hU P _ hP μ hμ t ht L pr J ω W

/-- **Adapter identity, values** (the dynamic-programming identity `U* = M_J`; first needed here,
AUD-P3 P32,
G1bR open item 5): G1b's layered value of the adapter for problem `J` of `pr` is G1a's level
  minimum of class
`problemCls J`, provided the group of class `problemCls J` is nonempty (AUD-P4c P1: with an empty
  group the
walk side is `⊤` while `levelMin` can be `⊤ + ⊥ = ⊥`). Proof: `pricedCost_eq_fullValue`,
  and `levelMin = ⨅ W, fullValue W` by induction on the
layers (`arrival`/`contFromEnd` are the infima over layered walks cut at the transition vertices on
  the cuts
`i L`, `layeredTime` being the infimum over layered walks of one layer; the coercion `ℝ≥0∞ →
  EReal` is
monotone and preserves infima, `⊤` for no walk). `1 ≤ L` makes the cuts distinct. -/
theorem layeredValue_eq_levelMin (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (ht : |t| ≤ 5 / 4) (L : ℕ) (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Fin 2) (hJ : (pr.grp (problemCls J)).Nonempty) (ω : Config 1) :
    layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω =
      levelMin μ t L pr (problemCls J) ω := by
  exact @layeredValue_eq_levelMin_of_inputs
    @kernelPrice_eq_tangentLine
    F _ hU P _ hP μ hμ t ht L hL pr J hJ ω

/-- **y:bounds** (pl:4706–4716): on one original sample satisfying the hypotheses of y:sec, the
witness functions of approaching walks satisfy `|y_J| + |x_J|/Q_r + |z_J|/Q_r ≤ C₁` at every cut
in `|u| ≤ 3`, with `C₁` depending only on `Z`, `D₁` and the law (chosen before the polylogarithmic
  error
coefficients `Cpl, Bpl`, which are absorbed by `k₀`; AUD-P4c P19). -/
theorem witness_bounds_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤
    1 → ∀ r ∈ markRadii h₀ k,
    ∀ pr : LayerProblem, respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ (D₀ ξ ξ' b : ℝ) (ω : RSample) (π : Cls → FullWalk (k ^ 19) pr.m),
      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
      IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) ω π →
      ∀ (J : Cls) (c : ℤ), |((c - o.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)| ≤ 3 * r →
        |witY μ t (k ^ 19) (respShift μ k t) pr o r π J c| +
            |witX μ t (k ^ 19) pr o ω π J c| / scaleR μ r t +
            |witZ μ t (k ^ 19) pr o ω π J c| / scaleR μ r t ≤ C₁ := by
  exact @witness_bounds_of_useful_of_inputs
    @compact_and_short_of_shellZ_le
    @scaleR_growth
    @kernelPrice_eq_tangentLine
    F _ hU P _ hP μ hμ

/-- **y:sep** (pl:4718–4725): at `u = −2` and `u = −1/2` the witnesses are separated,
`y_B − y_A ≥ δ₁ > 0`, with `δ₁` depending on `Z, D₁, D₀, ξ` and the law, for problems whose
class-`A` starts lie below the class-`B` starts (AUD-P4c P2: the source uses the initial order). -/
theorem witness_sep_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∀ D₀ ξ : ℝ, D₁ ≤ D₀ → 0 < ξ → ξ ≤ 1 →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
    ∀ pr : LayerProblem, respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ (ξ' b : ℝ) (ω : RSample) (π : Cls → FullWalk (k ^ 19) pr.m),
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y') →
      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
      IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) ω π →
      ∀ u : ℝ, (u = -2 ∨ u = -1 / 2) →
        δ₁ ≤ witY μ t (k ^ 19) (respShift μ k t) pr o r π .B (scaledCut (k ^ 19) r o u) -
          witY μ t (k ^ 19) (respShift μ k t) pr o r π .A (scaledCut (k ^ 19) r o u) := by
  exact @witness_sep_of_useful_of_inputs
    @compact_and_short_of_shellZ_le
    @scaleR_growth
    @kernelPrice_eq_tangentLine
    F _ hU P _ hP μ hμ

/-- The approaching walks of `SampleInput` (G1b's encounter with `R* = 0`) yield approaching full
walks (`IsApproachWitness`). -/
theorem exists_isApproachWitness_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ (pr : LayerProblem) (o : Site)
      (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (ω : RSample),
      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
      ∃ π : Cls → FullWalk (k ^ 19) pr.m,
        IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
          (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
          (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) ω π := by
  exact @exists_isApproachWitness_of_useful_of_inputs
    @kernelPrice_eq_tangentLine
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
