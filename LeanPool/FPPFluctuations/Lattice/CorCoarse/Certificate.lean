/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import Mathlib.Data.EReal.Basic
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Local coarse certificates and their dependence on the enlarged box
(corridors.tex, lines 311–315). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Lower-cost tests for restricted paths between points of the local sheared box. -/
noncomputable def corLowerTest (μ : PtNorm 1) (ω : Config 1)
    (A B : Set (Edge 1)) (k : ℤ) (p : Vertex 1) (r s : ℕ) (u : ℝ) : Prop :=
  (∀ x ∈ corBox k p r, ∀ y ∈ corBox k p r,
    ((μ.val (point (y - x)) - u : ℝ) : EReal) ≤
      (corTimeIn B ω x y : EReal)) ∧
  ∀ x ∈ corBox k p r, ∀ y : Vertex 1, corRadius k (y - p) = s →
    (∀ z ∈ corBox k p r, ∀ w ∈ corBox k p r,
      (μ.val (point (w - z)) : EReal) ≤ (corTimeIn A ω x y : EReal))

/-- Coarse regularity certificate using the strip edges inside the enlarged box. -/
noncomputable def corCoarse (μ : PtNorm 1) (k N : ℤ) (ε C : ℝ) (K : ℕ)
    (ω : Config 1) (p : Vertex 1) (r : ℕ) : Prop :=
  let B := corStripEdges k 0 N ∩ corInternalEdges (corBox k p (K * r))
  corLowerTest μ ω B B k p r (K * r) (ε * r) ∧
    ∀ x ∈ corBox k p r, ∀ y ∈ corBox k p r,
      corInStrip k 0 N x → corInStrip k 0 N y →
        corTimeIn B ω x y ≤ ENNReal.ofReal (C * r)

/-- The coarse certificate holds at every dyadic scale at least `r`. -/
noncomputable def corRegularAbove (μ : PtNorm 1) (k N : ℤ) (ε C : ℝ) (K : ℕ)
    (ω : Config 1) (p : Vertex 1) (r : ℕ) : Prop :=
  ∀ j : ℕ, r ≤ 2 ^ j → corCoarse μ k N ε C K ω p (2 ^ j)

theorem corLowerTest_congr {μ : PtNorm 1} {ω ξ : Config 1}
    {A B : Set (Edge 1)} {k : ℤ} {p : Vertex 1} {r s : ℕ} {u : ℝ}
    (hA : ∀ e ∈ A, ω e = ξ e) (hB : ∀ e ∈ B, ω e = ξ e) :
    corLowerTest μ ω A B k p r s u ↔ corLowerTest μ ξ A B k p r s u := by
  simp only [corLowerTest, corTimeIn_congr hA, corTimeIn_congr hB]

theorem corCoarse_congr {μ : PtNorm 1} {k N : ℤ} {ε C : ℝ} {K : ℕ}
    {ω ξ : Config 1} {p : Vertex 1} {r : ℕ}
    (h : ∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ξ e) :
    corCoarse μ k N ε C K ω p r ↔ corCoarse μ k N ε C K ξ p r := by
  have hB (e : Edge 1) (he : e ∈ corStripEdges k 0 N ∩
      corInternalEdges (corBox k p (K * r))) : ω e = ξ e := h e he.2
  simp only [corCoarse, corLowerTest_congr hB hB, corTimeIn_congr hB]

private theorem corCoarse_measurable_forall {ι : Type*} [Countable ι]
    {f : ι → Config 1 → Prop} (h : ∀ i, MeasurableSet {ω | f i ω}) :
    MeasurableSet {ω | ∀ i, f i ω} := by
  rw [show {ω | ∀ i, f i ω} = ⋂ i, {ω | f i ω} by ext ω; simp]
  exact MeasurableSet.iInter h

private theorem corCoarse_measurable_imp {a : Prop} {f : Config 1 → Prop}
    (h : MeasurableSet {ω | f ω}) : MeasurableSet {ω | a → f ω} := by
  by_cases ha : a
  · simpa only [ha, true_implies] using h
  · simp [ha]

theorem measurableSet_corLowerTest (μ : PtNorm 1) (A B : Set (Edge 1))
    (k : ℤ) (p : Vertex 1) (r s : ℕ) (u : ℝ) :
    MeasurableSet {ω | corLowerTest μ ω A B k p r s u} := by
  simp only [corLowerTest, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · refine corCoarse_measurable_forall fun x => corCoarse_measurable_imp
      (corCoarse_measurable_forall fun y => corCoarse_measurable_imp ?_)
    exact measurableSet_le measurable_const
      (measurable_coe_ennreal_ereal.comp (measurable_corTimeIn B x y))
  · refine corCoarse_measurable_forall fun x => corCoarse_measurable_imp
      (corCoarse_measurable_forall fun y => corCoarse_measurable_imp
        (corCoarse_measurable_forall fun z => corCoarse_measurable_imp
          (corCoarse_measurable_forall fun w => corCoarse_measurable_imp ?_)))
    exact measurableSet_le measurable_const
      (measurable_coe_ennreal_ereal.comp (measurable_corTimeIn A x y))

theorem measurableSet_corCoarse (μ : PtNorm 1) (k N : ℤ) (ε C : ℝ) (K : ℕ)
    (p : Vertex 1) (r : ℕ) : MeasurableSet {ω | corCoarse μ k N ε C K ω p r} := by
  simp only [corCoarse, Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_corLowerTest ..) ?_
  refine corCoarse_measurable_forall fun x => corCoarse_measurable_imp
    (corCoarse_measurable_forall fun y => corCoarse_measurable_imp
      (corCoarse_measurable_imp (corCoarse_measurable_imp ?_)))
  exact measurableSet_le (measurable_corTimeIn _ x y) measurable_const

theorem measurableSet_corRegularAbove (μ : PtNorm 1) (k N : ℤ) (ε C : ℝ) (K : ℕ)
    (p : Vertex 1) (r : ℕ) : MeasurableSet {ω | corRegularAbove μ k N ε C K ω p r} :=
  corCoarse_measurable_forall fun _ =>
    corCoarse_measurable_imp (measurableSet_corCoarse ..)

end FPPLattice
