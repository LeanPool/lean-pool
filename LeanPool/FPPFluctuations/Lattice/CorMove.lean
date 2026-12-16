/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorMove.Defs
public import LeanPool.FPPFluctuations.Lattice.CorMove.NoTies
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorMove.Transfer
import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import Mathlib.MeasureTheory.Measure.Prod
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The two-family shift comparison conditional on the predictable donor coupling. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem exists_coupling_corBest_le_add_corShiftCharge_of_shift_coupling
    (F : Measure ℝ≥0)
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (κ : ℝ) (_hκ : 0 < κ) (k N σ : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N) (hσ : |σ| = 1)
    (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (hST : corOrderedOffers S T G H (corVertical μ k - κ))
    (_hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|)
    (hcopy : ∀ c : ℝ, ∃ Q : Measure (Config 1 × Config 1),
      Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
      ∀ᵐ ω ∂Q,
        (∀ x y : Vertex 1, corInStrip k 0 N x → corInStrip k 0 N y →
          corArrival k N (↑S) G 0 ω.1 x ≠ corArrival k N (↑T) H c ω.1 y) →
        ∀ e ∈ corStripEdges k 0 N, ∃ e' ∈ corStripEdges k 0 N,
          let dst := fun d => corShiftDest k σ (corFirstFamilyEdge k N S T G H c ω.1 d) d
          dst e' = dst e ∧ ω.2 (dst e) = ω.1 e') :
    ∀ᵐ c ∂(volume : Measure ℝ), ∃ Q : Measure (Config 1 × Config 1),
      Measure.map Prod.fst Q = P ∧ Measure.map Prod.snd Q = P ∧
      ∀ᵐ ω ∂Q, ∀ (a : Bool) (i j : ℤ)
        (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j)),
        (if a then i ∈ S else i ∈ T) → p.IsPath → corWalkIn (corStripEdges k 0 N) p →
        (((if a then G i else H i + c) + (walkCost ω.1 p : ℝ) + f j : ℝ) : EReal) =
          corBest k N (↑S) (↑T) G H f c ω.1 →
        corBest k N ((fun i : ℤ => i + σ) '' (↑S : Set ℤ)) (↑T) G H f c ω.2 ≤
          corBest k N (↑S) (↑T) G H f c ω.1 +
          (corShiftCharge k N S T G H f c ω.1 : EReal) +
          ((if a then G (i + σ) - G i + f (j + σ) - f j else 0 : ℝ) : EReal) := by
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  filter_upwards [ae_ae_cor_no_cross_ties P k N hk hN S T hS hT G H] with c hc
  obtain ⟨Q, hfst, hsnd, hdonor⟩ := hcopy c
  refine ⟨Q, hfst, hsnd, ?_⟩
  rw [← hfst] at hc
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc, hdonor] with ω ht hd
  exact cor_move_pathwise hk hN hσ S T G H f c ω.1 ω.2
    (fun x hx => ht x x hx hx) (hd ht)

end FPPLattice
