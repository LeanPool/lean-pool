/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Estimate
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Product
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Typical

/-! Unconditional exports for CE-VARIATION. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- k:variation / k:var (pl:2714–2735): cuts `a = cut 0 < … < cut m = a + s`, first visits
`z_j`, heights `h_j = ⌊Y(z_j) / W_l⌋`, `l = ⌊s/m⌋`; crossings may be restricted to the edge set `G`
(the event then depends only on the weights of `G`). -/
theorem crossing_variation_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B₀ c C : ℝ, 0 < B₀ ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ s m : ℕ, m₀ ≤ m → 2 ≤ s / m → ∀ (a : ℤ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
      (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
        ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
      ∀ (h : ℝ) (G : Set (Edge 1)),
      let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
          IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
          x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
          B₀ * m < ∑ j ∈ Finset.range m,
            (|((⌊lineOffset t h (π.getVert (firstHitIndex π (cut (j + 1)))) /
                  scaleW μ (s / m : ℕ) t⌋ -
                ⌊lineOffset t h (π.getVert (firstHitIndex π (cut j))) /
                  scaleW μ (s / m : ℕ) t⌋ : ℤ) : ℝ)| +
             max 0 (-(segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
                tangentLine μ t (deriv (slopeCost μ) t)
                  (π.getVert (firstHitIndex π (cut (j + 1))) -
                    π.getVert (firstHitIndex π (cut j))))) / scaleR μ (s / m : ℕ) t)}
      (∀ ω ω' : Config 1, (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧
      P E ≤ ENNReal.ofReal (C * Real.exp (-(c * m))) := by
  exact @crossing_variation_of_useful_of_inputs
    @allwalk_reducedCost_lower_of_useful
    @lintegral_iSup_disjoint_prod_le
    @scaleR_growth
    F _ hU P _ hP μ hμ

/-- k:typ (pl:2737–2742): at least half of the pieces are typical. -/
theorem crossing_typical_pieces_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ s m : ℕ, m₀ ≤ m → 2 ≤ s / m → ∀ (a : ℤ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
      (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
        ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
      ∀ (h : ℝ) (G : Set (Edge 1)),
      let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
          IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
          x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
          2 * ((Finset.range m).filter fun j =>
            |lineOffset t 0 (π.getVert (firstHitIndex π (cut (j + 1))) -
                π.getVert (firstHitIndex π (cut j)))| ≤ B * scaleW μ (s / m : ℕ) t ∧
            -(B * scaleR μ (s / m : ℕ) t) ≤
              segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
                tangentLine μ t (deriv (slopeCost μ) t)
                  (π.getVert (firstHitIndex π (cut (j + 1))) -
                    π.getVert (firstHitIndex π (cut j)))).card < m}
      (∀ ω ω' : Config 1, (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧
      P E ≤ ENNReal.ofReal (C * Real.exp (-(c * m))) := by
  exact @crossing_typical_pieces_of_useful_of_inputs
    @allwalk_reducedCost_lower_of_useful
    @lintegral_iSup_disjoint_prod_le
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
