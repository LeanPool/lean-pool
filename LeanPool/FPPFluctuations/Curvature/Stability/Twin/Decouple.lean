/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Stability.Decouple.Main
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! Decoupling preserves the deterministic confinement requirement (pl:2946–2957). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- A pair of crossings satisfying the geometric restrictions, with one weight field per walk. -/
@[expose] def twinIndependentEvent (μ : PtNorm 1) (t h : ℝ) (a : ℤ)
    (n : ℕ) (m γ : ℝ) : Set (Config 1 × Config 1) :=
  {z | ∃ (x y x' y' : Vertex 1) (π : (latticeGraph 1).Walk x y) (π' : (latticeGraph 1).Walk x' y'),
    IsStripWalk a (a + n) π ∧ IsStripWalk a (a + n) π' ∧
    x.1 = a ∧ y.1 = a + n ∧ x'.1 = a ∧ y'.1 = a + n ∧
    |lineOffset t h x| ≤ m ^ γ * scaleW μ n t ∧ |lineOffset t h y| ≤ m ^ γ * scaleW μ n t ∧
    |lineOffset t h x'| ≤ m ^ γ * scaleW μ n t ∧ |lineOffset t h y'| ≤ m ^ γ * scaleW μ n t ∧
    reducedCost μ t (deriv (slopeCost μ) t) z.1 π ≤ m ^ γ * scaleR μ n t ∧
    reducedCost μ t (deriv (slopeCost μ) t) z.2 π' ≤ m ^ γ * scaleR μ n t ∧
    ∀ v ∈ π.support ++ π'.support, ∀ w ∈ π.support ++ π'.support, v.1 = w.1 →
      |((v.2 0 - w.2 0 : ℤ) : ℝ)| ≤ scaleW μ n t / m ^ 2}

private abbrev TwinWalk := Σ x y : Vertex 1, (latticeGraph 1).Walk x y

private def twinPairGeometry (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (m γ : ℝ)
    (p : TwinWalk × TwinWalk) : Prop :=
  IsStripWalk a (a + n) p.1.2.2 ∧ IsStripWalk a (a + n) p.2.2.2 ∧
    p.1.1.1 = a ∧ p.1.2.1.1 = a + n ∧ p.2.1.1 = a ∧ p.2.2.1.1 = a + n ∧
    |lineOffset t h p.1.1| ≤ m ^ γ * scaleW μ n t ∧
    |lineOffset t h p.1.2.1| ≤ m ^ γ * scaleW μ n t ∧
    |lineOffset t h p.2.1| ≤ m ^ γ * scaleW μ n t ∧
    |lineOffset t h p.2.2.1| ≤ m ^ γ * scaleW μ n t ∧
    (∀ e ∈ p.1.2.2.edges, e ∉ p.2.2.2.edges) ∧
    ∀ v ∈ p.1.2.2.support ++ p.2.2.2.support, ∀ w ∈ p.1.2.2.support ++ p.2.2.2.support,
      v.1 = w.1 → |((v.2 0 - w.2 0 : ℤ) : ℝ)| ≤ scaleW μ n t / m ^ 2

/-- The probability in a single field is bounded by the probability in two independent fields. -/
theorem twinEvent_le_independent (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (m γ : ℝ) :
    P (twinEvent μ t h a n m γ) ≤ (P.prod P) (twinIndependentEvent μ t h a n m γ) := by
  let ι := {p : TwinWalk × TwinWalk // twinPairGeometry μ t h a n m γ p}
  let threshold (p : TwinWalk) :=
    m ^ γ * scaleR μ n t + tangentLine μ t (deriv (slopeCost μ) t) (p.2.1 - p.1)
  have hc (p : TwinWalk) (ω : Config 1) :
      (walkCost ω p.2.2 : ℝ) ∈ Iic (threshold p) ↔
        reducedCost μ t (deriv (slopeCost μ) t) ω p.2.2 ≤ m ^ γ * scaleR μ n t :=
    sub_le_iff_le_add.symm
  have hd (k : ι) : ∀ e ∈ k.val.1.2.2.edges, e ∉ k.val.2.2.2.edges :=
    k.property.2.2.2.2.2.2.2.2.2.2.1
  refine (measure_mono ?_).trans ((measure_exists_pair_le_prod F P hP
    (ι := ι) (fun k => k.val.1.1) (fun k => k.val.1.2.1)
    (fun k => k.val.2.1) (fun k => k.val.2.2.1)
    (fun k => k.val.1.2.2) (fun k => k.val.2.2.2) hd
    (fun k => Iic (threshold k.val.1)) (fun k => Iic (threshold k.val.2))
    (fun _ _ _ huv hv => huv.trans hv) (fun _ _ _ huv hv => huv.trans hv)).trans
      (measure_mono ?_))
  · rintro ω ⟨x, y, x', y', p, q, hp, hq, hx, hy, hx', hy', h₁, h₂, h₃, h₄, hpq, hqp, hdis, hclose⟩
    let k : ι := ⟨(⟨x, y, p⟩, ⟨x', y', q⟩),
      hp, hq, hx, hy, hx', hy', h₁, h₂, h₃, h₄, hdis, hclose⟩
    exact ⟨k, (hc k.val.1 ω).2 hpq, (hc k.val.2 ω).2 hqp⟩
  · rintro z ⟨k, h₁, h₂⟩
    rcases k with ⟨⟨⟨x, y, p⟩, ⟨x', y', q⟩⟩,
      hp, hq, hx, hy, hx', hy', hw₁, hw₂, hw₃, hw₄, _, hclose⟩
    exact ⟨x, y, x', y', p, q, hp, hq, hx, hy, hx', hy', hw₁, hw₂, hw₃, hw₄,
      (hc ⟨x, y, p⟩ z.1).1 h₁, (hc ⟨x', y', q⟩ z.2).1 h₂, hclose⟩

end FPPCurvature
