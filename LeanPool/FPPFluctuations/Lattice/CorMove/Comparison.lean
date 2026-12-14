/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorMove.Interval
import LeanPool.FPPFluctuations.Lattice.Exploration.ChartCoupling
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The unconditional ordered-interval comparison for the corridor shift. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem exists_coupling_corBest_le_add_corShiftCharge
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N i₀ i₁ σ : ℤ)
    (hk : |k| ≤ 1) (hN : 2 ≤ N) (hI : i₀ ≤ i₁) (hσ : |σ| = 1)
    (G H f : ℤ → ℝ)
    (hG : ∀ x y : ℤ, |G x - G y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
    (hH : ∀ x y : ℤ, |H x - H y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
    (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
    (horder : StrictMonoOn (fun x => G x - H x) (Icc i₀ i₁)) :
    let S := Finset.Icc i₀ i₁
    ∀ᵐ c ∂(volume : Measure ℝ), ∃ Q : Measure (Config 1 × Config 1),
      Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
      ∀ᵐ ω ∂Q, ∀ (a : Bool) (i : S) (j : ℤ)
        (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
        p.IsPath → corWalkIn (corStripEdges k 0 N) p →
        (((if a then G i else H i + c) + (walkCost ω.1 p : ℝ) + f j : ℝ) : EReal) =
          corBest k N (↑S) (↑S) G H f c ω.1 →
        corBest k N univ univ G H f c ω.2 ≤
          corBest k N (↑S) (↑S) G H f c ω.1 +
          (corShiftCharge k N S S G H f c ω.1 : EReal) +
          ((if a then G (i + σ) - G i + f (j + σ) - f j else 0 : ℝ) : EReal) := by
  exact exists_coupling_corBest_le_add_corShiftCharge_of_inputs
    exists_cor_shift_donor_coupling F hexp hzero P hP μ hμ κ hκ k N i₀ i₁ σ
    hk hN hI hσ G H f hG hH hf horder

end FPPLattice
