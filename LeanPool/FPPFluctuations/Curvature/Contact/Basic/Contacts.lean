/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorContact.Preliminary
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Probability
import LeanPool.FPPFluctuations.Lattice.CorErase
import LeanPool.FPPFluctuations.Lattice.CorMove.Comparison

/-! Corridor contact estimates under hypothesis (U). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `c:band` (pl:380–383). -/
theorem ae_corContact_band_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (hST : corOrderedOffers S T G H (corVertical μ k - κ))
    (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) :
    ∀ᵐ ω ∂P, ∃ u v : ℝ,
      corBest k N (↑S) ∅ G H f 0 ω = (u : EReal) ∧
      corBest k N ∅ (↑T) G H f 0 ω = (v : EReal) ∧
      ∀ (h c : ℝ) (p : Vertex 1), 0 ≤ h → corContact k N S T G H f h c ω p →
        |u - v - c| ≤ 3 * h := by
  exact ae_corContact_band F hU.exp_moment hU.assumptionW.2 P hP μ hμ κ hκ k N hk hN
    S T G H f hST hf

/-- `c:apriori` (pl:393–396). -/
theorem corContactMass_le_poly_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (hST : corOrderedOffers S T G H (corVertical μ k - κ))
    (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 1 ≤ h →
      corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * (1 + h) ^ 3) := by
  exact corContactMass_le_poly F hU.exp_moment hU.assumptionW.2 P hP μ hμ κ hκ k N hk hN
    S T G H f hST hf

/-- `c:coarse` (pl:434–441): the local tests fail with exponentially small probability. -/
theorem corCoarse_measure_compl_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C c C₀ : ℝ) (K r₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ 2 ≤ K ∧ 1 ≤ r₀ ∧
      ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N → ∀ p : Vertex 1, corInStrip k 0 N p →
      ∀ r : ℕ, r₀ ≤ r →
        MeasurableSet {ω | corCoarse μ k N ε C₀ K ω p r} ∧
        P {ω | ¬corCoarse μ k N ε C₀ K ω p r} ≤ ENNReal.ofReal (C * Real.exp (-(c * r))) := by
  exact corCoarse_measure_compl_le F hU.exp_moment hU.assumptionW.2 P hP μ hμ ε hε

/-- `c:erase`, `c:erasebd` (pl:443–448). -/
theorem cor_lintegral_erase_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
      ∀ K₀ K : ℕ, 2 ≤ K₀ → 1 ≤ K →
      ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ 1 ≤ r₀ ∧
        ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ (j : ℕ) (h : ℝ), let r := 2 ^ j
          r₀ ≤ r → 1 ≤ h → h ≤ r →
          ∀ (A : Vertex 1 → Set (Config 1)) (δ : ℝ≥0∞),
            (∀ p, MeasurableSet (A p)) →
            (∀ p, ∀ ω ω' : Config 1,
              (∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ω' e) →
              (ω ∈ A p ↔ ω' ∈ A p)) →
            (∀ p, P (A p) ≤ δ) →
            (∫⁻ c : ℝ, ∑' p : Vertex 1,
              P {ω | corContact k N S T G H f h c ω p ∧
                corRegularAbove μ k N ε C₀ K₀ ω p (2 * r) ∧ ω ∈ A p}) ≤
              ENNReal.ofReal C * δ *
                ((r : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * r)) := by
  exact cor_lintegral_erase_le F hU.exp_moment hU.assumptionW.2 P hP μ hμ κ hκ

/-- `c:shift`, `c:cost` (pl:471–478), interval case. -/
theorem exists_coupling_corBest_le_add_corShiftCharge_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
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
  exact exists_coupling_corBest_le_add_corShiftCharge F hU.exp_moment hU.assumptionW.2
    P hP μ hμ κ hκ k N i₀ i₁ σ hk hN hI hσ G H f hG hH hf horder

end FPPCurvature
