/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Visited heights of strip walks with small slack (pl:2882–2884). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

/-- The middle-column heights visited by walks with slack at most `lam * scaleR μ n t`
for their own endpoint pair. -/
@[expose] def visitSet (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D lam : ℝ) (ω : Config 1) : Set ℤ
:=
  {y | ∃ (x z : Vertex 1) (π : (latticeGraph 1).Walk x z), IsStripWalk a (a + n) π ∧
    x.1 = a ∧ z.1 = a + n ∧ |lineOffset t h x| ≤ D * scaleW μ n t ∧
    |lineOffset t h z| ≤ D * scaleW μ n t ∧
    (∀ π' : (latticeGraph 1).Walk x z, IsStripWalk a (a + n) π' →
      (walkCost ω π : ℝ) ≤ walkCost ω π' + lam * scaleR μ n t) ∧
    vtx (a + (n / 2 : ℕ)) y ∈ π.support}

/-- Hitting any fixed height is a measurable event. -/
theorem measurableSet_mem_visitSet (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    (D lam : ℝ) (y : ℤ) : MeasurableSet {ω | y ∈ visitSet μ t h a n D lam ω} := by
  change MeasurableSet {ω | ∃ (x z : Vertex 1) (p : (latticeGraph 1).Walk x z),
    IsStripWalk a (a + n) p ∧ x.1 = a ∧ z.1 = a + n ∧
      |lineOffset t h x| ≤ D * scaleW μ n t ∧ |lineOffset t h z| ≤ D * scaleW μ n t ∧
      (∀ q : (latticeGraph 1).Walk x z, IsStripWalk a (a + n) q →
        (walkCost ω p : ℝ) ≤ walkCost ω q + lam * scaleR μ n t) ∧
      vtx (a + (n / 2 : ℕ)) y ∈ p.support}
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun (x : Vertex 1) => MeasurableSet.iUnion fun (z : Vertex 1) =>
    MeasurableSet.iUnion fun (p : (latticeGraph 1).Walk x z) => ?_
  simp only [ofPred_and, ofPred_forall]
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.iInter fun q => ?_).inter
    (MeasurableSet.const _))))))
  by_cases hq : IsStripWalk a (a + n) q
  · refine MeasurableSet.iInter fun _ => ?_
    exact
      measurableSet_le (Infra.FPP.measurable_walkCost_real p)
        ((Infra.FPP.measurable_walkCost_real q).add_const (lam * scaleR μ n t))
  · simp [hq]

/-- A cover with a bounded number of integer left endpoints is a measurable event. -/
theorem measurableSet_visitSet_net (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    (D lam l : ℝ) (K : ℕ) : MeasurableSet {ω | ∃ cs : Finset ℤ, cs.card ≤ K ∧
      ∀ y ∈ visitSet μ t h a n D lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ l} := by
  simp only [ofPred_exists, ofPred_and, ofPred_forall]
  refine MeasurableSet.iUnion fun cs => (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun y => ?_)
  by_cases hcover : ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ l
  · simpa only [hcover, implies_true] using (MeasurableSet.const (α := Config 1) True)
  · rw [show {ω : Config 1 | y ∈ visitSet μ t h a n D lam ω →
        ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ l} =
        {ω | y ∈ visitSet μ t h a n D lam ω}ᶜ by ext ω; exact ⟨fun h hy =>
          hcover (h hy), fun h hy => (h hy).elim⟩]
    exact (measurableSet_mem_visitSet μ t h a n D lam y).compl

end FPPCurvature
