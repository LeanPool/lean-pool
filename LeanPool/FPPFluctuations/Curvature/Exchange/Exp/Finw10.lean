/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.Count.Availability
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.Exp.Moment
import LeanPool.FPPFluctuations.Curvature.Exchange.Exp.Typical
import LeanPool.FPPFluctuations.Curvature.Exchange.Exp.Weight
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Main
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.EventMeasurable
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.IntervalMeasurable
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.SiteMeasurable
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable

/-! The exchange moment and its measurability results from the landed inputs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- **Lemma x:exp** (pl:5107–5131) before the use of x:typical: there is `w₀ > 1` such that for
every
`w ∈ (1, w₀]` and every decreasing list in `𝒟` with ratios at least `2^B`,
`𝔪(w^T) ≤ 2 𝔪(1) + 2 w^J 𝔪(𝒰ᶜ)` (charge transfer x:charge and absorption). The hole size `h` is
dyadic (AUD-P4d P5; x:preserve's exterior section needs `⌊h s / L⌋ L = h s`). -/
theorem exchange_moment_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∀ c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ, 0 < c₁ → 0 < uStar → 0 < ε → 0 < Cε →
    0 < lam → 1 ≤ Z → 0 < Cpl → 0 < Bpl → 1 ≤ D₁ → D₁ ≤ D₀ → D₀ + 2 ≤ D → 0 < ξ → 0 < ξ' →
    0 < b → b < 1 / 4 → 0 < h → h < 1 / 16 → (∃ j : ℕ, h = (2 : ℝ)⁻¹ ^ j) →
    ∀ η pstar : ℝ, 0 < η → 0 < pstar → ∀ CT : ℝ≥0∞, CT ≠ ⊤ → ∀ B : ℕ, (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h →
    ∃ w₀ : ℝ, 1 < w₀ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
    LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
      ∀ (J : ℕ) (R : ℕ → ℕ), (∀ j < J, R j ∈ markRadii h₀ k) → (∀ j, j + 1 < J → 2 ^ B * R (j + 1) ≤
      R j) →
      ∀ w : ℝ, 1 < w → w ≤ w₀ →
        exchangeMass F μ t k h₀ B₀ pr (fun o ō z => ENNReal.ofReal w ^ availBeforeSuccess J (fun j
        => exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō (R j)) (fun j =>
        exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō (R j) (T o ō (R
        j))) z) ≤
          2 * exchangeMass F μ t k h₀ B₀ pr (fun _ _ _ => 1) +
            2 * ENNReal.ofReal w ^ J * exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k
            h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o
            ō))ᶜ.indicator 1) := by
  exact exchange_moment_of_useful_of_inputs change_preserve_of_useful
    measurable_siteX measurable_siteY xDefs_admissible_countable measurableSet_intervalTest
    measurableSet_exchangeDecision measurableSet_exchangeOpportunity F hU P hP μ hμ h₀ hh₀ hh₀' B₀
    hB₀

/-- Measurability of the weight `Λ_o` of sample `e` (AUD-P4c P10): `Λ_o = X_o^abs + Y_o`
(`measurable_siteX`, second component, and `measurable_siteY`). -/
theorem measurable_pairWeight (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (e : Bool) (o : Site) :
    Measurable (pairWeight μ t k h₀ B₀ pr e o) := by
  exact measurable_pairWeight_of_inputs measurable_siteX measurable_siteY μ t k h₀ B₀ pr e o

/-- Measurability of the typical set `𝒰` (AUD-P4c P10) when the tests of y:main are events
(`IsMatchChange` supplies `MeasurableSet (Test r)`). -/
theorem measurableSet_typicalSet (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ)
    (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ)
    (B : ℕ) (pstar : ℝ) (o ō : Site) (Test : ℕ → Set PairSample) {CT : ℝ≥0∞}
    (T : (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (hTest : ∀ r ∈ markRadii h₀ k, MeasurableSet (Test r)) :
    MeasurableSet (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar
    o ō
      Test T) := by
  exact measurableSet_typicalSet_of_inputs xDefs_admissible_countable measurableSet_intervalTest
    F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō Test T hTest

end FPPCurvature
