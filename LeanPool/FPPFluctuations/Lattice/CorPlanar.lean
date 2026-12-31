/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorPlanar.Oblique
import LeanPool.FPPFluctuations.Lattice.CorPlanar.Costs
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.Contact.Planar
import LeanPool.FPPFluctuations.Lattice.Crude.Balls
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Data.EReal.Operations
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The two-contact distance bound in the three corridor charts (corridors.tex, lines 358–373). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem cor_planar_zero_arrival (N : ℤ) (I : Finset ℤ) (G : ℤ → ℝ)
    (c : ℝ) (ω : Config 1) (x : Vertex 1) :
    corArrival 0 N (↑I) G c ω x = famArrival N ω I (fun i => G i + c) x := by
  simp only [corArrival, famArrival, corTime_zero_chart, corVtx, zero_mul, sub_zero]
  exact le_antisymm (le_iInf₂ fun i hi => iInf_le _ (⟨i, hi⟩ : (↑I : Set ℤ)))
    (le_iInf fun i => iInf₂_le (i : ℤ) i.property)

private theorem ae_corContact_dist_le_zero_chart (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (N : ℤ) (hN : 2 ≤ N)
    (S T : Finset ℤ) (G H f : ℤ → ℝ) (hST : corOrderedOffers S T G H (corVertical μ 0 - κ))
    (hf : ∀ i j : ℤ, |f i - f j| ≤ (corVertical μ 0 - κ) * |(i : ℝ) - j|) :
    ∀ᵐ ω ∂P, ∀ (h c : ℝ) (p q : Vertex 1), 1 ≤ h →
      corContact 0 N S T G H f h c ω p → corContact 0 N S T G H f h c ω q →
      (corTime 0 0 N ω p q : EReal) ≤
        ((|(corArrivalMin 0 N (↑S) (↑T) G H c ω p).toReal -
          (corArrivalMin 0 N (↑S) (↑T) G H c ω q).toReal| + 10 * h : ℝ) : EReal) := by
  let K : StripCompetition := ⟨N, S, T, G, H, f⟩
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  have hn : (0 : ℤ) + 2 ≤ N := by simpa only [zero_add] using hN
  have hf' : ∀ i j : ℤ, |f i - f j| ≤ (μ.val (pt2 0 1) - κ) * |(i : ℝ) - j| := by
    simpa only [cor_contact_zero_vertical] using hf
  filter_upwards [ae_corContact_zero_chart_iff F hexp hzero P hP μ hμ κ hκ K hN hS hT hf,
    ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hW.2 P hP,
    ae_exists_termCost_eq_of_vertical_gap F hexp hzero P hP μ hμ κ hκ,
    ae_finite_stripBall F hexp hzero P hP] with ω hbridge hgeo hterm hball h c p q hh hp hq
  have hh₀ : 0 ≤ h := by linarith only [hh]
  have hpc := (hbridge h c hh₀ p).mp hp
  have hqc := (hbridge h c hh₀ q).mp hq
  have hV (x : Vertex 1) (hx : InStrip 0 K.N x) : ∃ j : ℤ,
      K.V ω x = (stripTime 0 K.N ω x (vtx K.N j) : EReal) + (K.F j : EReal) := by
    obtain ⟨j, γ, hγ, _, he⟩ := hterm N hN f hf' x hx
    refine ⟨j, le_antisymm (iInf_le _ j) ?_⟩
    change (stripTime 0 N ω x (vtx N j) : EReal) + (f j : EReal) ≤ termCost N ω f x
    rw [he, EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real]
    exact add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ _ _
      hγ)) _
  have hd : stripTime 0 N ω p q ≤ ENNReal.ofReal (|(K.D ω c p).toReal - (K.D ω c q).toReal| + 10 *
    h) := by
    rcases hST with ⟨_, _, _, _, hEq, _, _, hMono⟩ | ⟨i, j, hij, hi, hj⟩
    · exact K.stripTime_le_of_isContact_of_strictMono hN hEq.symm hS hMono ω
        (hgeo 0 N hn) hV (hball 0 N) hh hpc hqc
    · exact K.stripTime_le_of_isContact_of_lt hN hij hi hj ω
        (hgeo 0 N hn) hV (hball 0 N) hh hpc hqc
  have hD (x : Vertex 1) : corArrivalMin 0 N (↑S) (↑T) G H c ω x = K.D ω c x := by
    simp only [corArrivalMin, cor_planar_zero_arrival, add_zero, K, StripCompetition.D,
      StripCompetition.A₁, StripCompetition.A₂]
  rw [hD, hD, corTime_zero_chart, ← max_eq_left (show 0 ≤
      |(K.D ω c p).toReal - (K.D ω c q).toReal| + 10 * h from
        add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hh₀)),
    ← EReal.coe_ennreal_ofReal]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hd

theorem ae_corTime_le_arrival_diff_add_of_contact (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (hST : corOrderedOffers S T G H (corVertical μ k - κ))
    (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) :
    ∀ᵐ ω ∂P, ∀ (h c : ℝ) (p q : Vertex 1), 1 ≤ h →
      corContact k N S T G H f h c ω p → corContact k N S T G H f h c ω q →
      ∃ a b : ℝ,
        corArrivalMin k N (↑S) (↑T) G H c ω p = (a : EReal) ∧
        corArrivalMin k N (↑S) (↑T) G H c ω q = (b : EReal) ∧
        (corTime k 0 N ω p q : EReal) ≤ ((|a - b| + 10 * h : ℝ) : EReal) := by
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  have hd : ∀ᵐ ω ∂P, ∀ (h c : ℝ) (p q : Vertex 1), 1 ≤ h →
      corContact k N S T G H f h c ω p → corContact k N S T G H f h c ω q →
      (corTime k 0 N ω p q : EReal) ≤
        ((|(corArrivalMin k N (↑S) (↑T) G H c ω p).toReal -
          (corArrivalMin k N (↑S) (↑T) G H c ω q).toReal| + 10 * h : ℝ) : EReal) := by
    by_cases hz : k = 0
    · subst k
      exact ae_corContact_dist_le_zero_chart F hexp hzero P hP μ hμ κ hκ N hN S T G H f hST hf
    have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
    filter_upwards [ae_cor_cost_ball_finite_and_timeIn_attained F hW.2 P hP,
      ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN f hf]
      with ω hω hV h c p q hh hp hq
    have hgeo (x y : Vertex 1) (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
        ∃ γ : (latticeGraph 1).Walk x y, corWalkIn (corStripEdges k 0 N) γ ∧
          (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω x y := by
      obtain ⟨γ, _, hγ, hc⟩ := hω.2 (corStripEdges k 0 N) x y
        (corTime_lt_top hk (by simpa only [zero_add] using hN) ω hx hy)
      exact ⟨γ, hγ, hc⟩
    refine corContact_dist_le_of_minima hk hN ω hgeo hω.1 hST ?_ (by linarith only [hh]) hp hq
    intro x hx
    obtain ⟨j, γ, _, hγ, hc⟩ := hV x hx
    exact ⟨j, γ, hγ, hc⟩
  filter_upwards [hd] with ω hω h c p q hh hp hq
  exact ⟨_, _, (corContact_arrivalMin_coe hk hN ω hS hT hp.1).symm,
    (corContact_arrivalMin_coe hk hN ω hS hT hq.1).symm, hω h c p q hh hp hq⟩

end FPPLattice
