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
import LeanPool.FPPFluctuations.Lattice.CorMove
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The ordered-interval comparison from the chart-wide donor coupling. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem exists_coupling_corBest_le_add_corShiftCharge_of_inputs
    (h_exists_cor_shift_donor_coupling : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
        [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (k N σ : ℤ) (_hk : |k| ≤ 1) (_hN : 2 ≤ N) (_hσ : |σ| = 1)
      (S T : Finset ℤ) (G H : ℤ → ℝ) (c : ℝ),
      ∃ Q : Measure (Config 1 × Config 1),
        Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
        ∀ᵐ ω ∂Q,
          (∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
            corArrival k N (↑S) G 0 ω.1 x ≠ corArrival k N (↑T) H c ω.1 y) →
          ∀ e ∈ corStripEdges k 0 N, ∃ e' ∈ corStripEdges k 0 N,
            let dst := fun d => corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω.1 d) d
            dst e' = dst e ∧ ω.2 (dst e) = ω.1 e')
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
  let S := Finset.Icc i₀ i₁
  have hST : corOrderedOffers S S G H (corVertical μ k - κ) := by
    refine Or.inl ⟨i₀, i₁, hI, rfl, rfl, hG, hH, ?_⟩
    rwa [Finset.coe_Icc]
  have hcomparison := exists_coupling_corBest_le_add_corShiftCharge_of_shift_coupling
    F hexp hzero P hP μ hμ κ hκ k N σ hk hN hσ S S G H f hST hf
    (h_exists_cor_shift_donor_coupling F hexp hzero P hP k N σ hk hN hσ S S G H)
  dsimp only
  filter_upwards [hcomparison] with c hc
  obtain ⟨Q, hfst, hsnd, hroute⟩ := hc
  refine ⟨Q, hfst, hsnd, ?_⟩
  filter_upwards [hroute] with ω hr
  intro a i j p hp hstrip hmin
  have hi : if a then (i : ℤ) ∈ S else (i : ℤ) ∈ S := by
    cases a <;> exact i.property
  refine le_trans ?_ (hr a i j p hi hp hstrip hmin)
  unfold corBest
  refine iInf_mono fun x => add_le_add_left ?_ _
  unfold corArrivalMin corArrival
  refine min_le_min ?_ ?_
  · refine le_iInf fun s => ?_
    exact iInf_le _ (⟨s, mem_univ _⟩ : (univ : Set ℤ))
  · refine le_iInf fun s => ?_
    exact iInf_le _ (⟨s, mem_univ _⟩ : (univ : Set ℤ))

end FPPLattice
