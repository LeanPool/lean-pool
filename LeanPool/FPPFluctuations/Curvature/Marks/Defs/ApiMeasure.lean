/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Measurability of the strength events and the channel tests. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory Set

private theorem mark_measurable_reducedCost (μ : PtNorm 1) (t : ℝ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) :
    Measurable fun ω => reducedCost μ t (deriv (slopeCost μ) t) ω p :=
  (measurable_walkCost p).coe_nnreal_real.sub_const _

private theorem mark_measurableSet_forall {ι : Type*} [Countable ι] {P : ι → Config 1 → Prop}
    (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∀ i, P i ω} := by
  have heq : {ω | ∀ i, P i ω} = ⋂ i, {ω | P i ω} := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.iInter h

private theorem mark_measurableSet_exists {ι : Type*} [Countable ι] {P : ι → Config 1 → Prop}
    (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∃ i, P i ω} := by
  have heq : {ω | ∃ i, P i ω} = ⋃ i, {ω | P i ω} := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.iUnion h

private theorem mark_measurableSet_and {P Q : Config 1 → Prop}
    (hP : MeasurableSet {ω | P ω}) (hQ : MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | P ω ∧ Q ω} :=
  hP.inter hQ

private theorem mark_measurableSet_static_and (p : Prop) {P : Config 1 → Prop}
    (hP : MeasurableSet {ω | P ω}) : MeasurableSet {ω | p ∧ P ω} := by
  by_cases hp : p
  · simpa only [hp, true_and] using hP
  · simp [hp]

private theorem mark_measurableSet_imp (p : Prop) {P : Config 1 → Prop}
    (hP : p → MeasurableSet {ω | P ω}) : MeasurableSet {ω | p → P ω} := by
  by_cases hp : p
  · simpa only [hp, true_implies] using hP hp
  · simp [hp]

theorem measurableSet_strengthEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ)
    (g : ℤ) (w R h : ℝ) : MeasurableSet (strengthEvent μ t L i₀ y₀ ℓ K j g w R h) := by
  unfold strengthEvent
  apply mark_measurableSet_exists
  intro p
  apply mark_measurableSet_static_and
  apply mark_measurableSet_static_and
  exact measurableSet_le (mark_measurable_reducedCost μ t p) measurable_const

theorem measurableSet_boxLow (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g : ℤ)
    (w R B : ℝ) : MeasurableSet {ω | BoxLow μ t L i₀ y₀ ℓ K j g w R B ω} := by
  unfold BoxLow
  apply mark_measurableSet_forall
  intro z
  apply mark_measurableSet_imp
  intro _
  apply mark_measurableSet_forall
  intro z'
  apply mark_measurableSet_imp
  intro _
  apply mark_measurableSet_forall
  intro p
  apply mark_measurableSet_imp
  intro _
  exact measurableSet_le measurable_const (mark_measurable_reducedCost μ t p)

theorem measurableSet_channelOldTests (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ)
    (K : ℕ) (D c₁ PK w R Qs : ℝ) (Qm : ℕ → ℝ) (W : ℝ) :
    MeasurableSet {ω | ChannelOldTests μ t L i₀ ℓ y₀ K D c₁ PK w R Qs Qm W ω} := by
  have hconnections (u v : Vertex 1) (j : ℕ) (g : ℤ) :
      MeasurableSet {ω | ∃ p : (latticeGraph 1).Walk u v,
        IsLayeredWalk L (shortCut i₀ ℓ K j) (shortCut i₀ ℓ K (j + 1)) p ∧
        (∀ x ∈ p.support, |chanOffset t L i₀ y₀ x - g * ⌊w⌋| ≤ PK * w) ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ PK * Qs} := by
    apply mark_measurableSet_exists
    intro p
    apply mark_measurableSet_static_and
    apply mark_measurableSet_static_and
    exact measurableSet_le (mark_measurable_reducedCost μ t p) measurable_const
  unfold ChannelOldTests
  apply mark_measurableSet_and
  · apply mark_measurableSet_forall
    intro j
    apply mark_measurableSet_imp
    intro _
    apply mark_measurableSet_forall
    intro g
    apply mark_measurableSet_imp
    intro _
    apply mark_measurableSet_forall
    intro z
    apply mark_measurableSet_imp
    intro _
    apply mark_measurableSet_and
    · apply mark_measurableSet_forall
      intro a
      apply mark_measurableSet_imp
      intro _
      exact hconnections _ _ j g
    · apply mark_measurableSet_forall
      intro b
      apply mark_measurableSet_imp
      intro _
      exact hconnections _ _ j g
  · apply mark_measurableSet_forall
    intro m
    apply mark_measurableSet_forall
    intro j₀
    apply mark_measurableSet_imp
    intro _
    apply mark_measurableSet_imp
    intro _
    apply mark_measurableSet_forall
    intro u
    apply mark_measurableSet_forall
    intro v
    apply mark_measurableSet_forall
    intro p
    apply mark_measurableSet_imp
    intro _
    apply mark_measurableSet_imp
    intro _
    exact measurableSet_le measurable_const (mark_measurable_reducedCost μ t p)

end FPPCurvature
