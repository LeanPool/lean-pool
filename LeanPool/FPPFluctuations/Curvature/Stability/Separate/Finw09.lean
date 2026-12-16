/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Box.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Main

/-! Unconditional exports for CF-SEPARATE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

theorem separate_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (j₁ j₂ : ℝ) (hj₁ : 1 / 4 < j₁) (hj : j₁ < j₂)
    (hj₂ : j₂ < 3 / 4) (d₁ : ℝ) (hd₁ : 0 < d₁) (C : ℝ) (hC : 0 < C) :
    ∃ L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
    ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, 0 ≤ lam → lam ≤ H ^ (-(L : ℝ)) →
    ∀ (a : ℤ) (h : ℝ) (Ed : Set (Edge 1)), midHalfEdges a n ⊆ Ed →
    ∀ (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop),
    (∀ x y, Measurable (f x y)) → (∀ x y, MeasurableSet {ω | ok x y ω}) →
    (∀ x y (ω ω' : Config 1), (∀ e ∉ midHalfEdges a n, ω e = ω' e) →
      f x y ω = f x y ω' ∧ (ok x y ω ↔ ok x y ω')) →
    let adm : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop :=
      fun ω x y π => (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧ (a : ℝ) + 3 * n / 4 ≤ y.1 ∧
        y.1 ≤ a + n ∧ ok x y ω ∧ ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → ℝ :=
      fun ω x y π => f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    (∀ᵐ ω ∂P, ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), adm ω x y π ∧
      ∀ (x' y' : Vertex 1) (π' : (latticeGraph 1).Walk x' y'), adm ω x' y' π' →
        val ω x y π ≤ val ω x' y' π') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      ({ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C) ω ≤
      ENNReal.ofReal (H ^ (-d₁)) := by
  exact @separate_of_useful_of_inputs
    @compare_of_useful
    @boxEvent_prob_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ j₁ j₂ hj₁ hj hj₂ d₁ hd₁ C hC

end FPPCurvature
