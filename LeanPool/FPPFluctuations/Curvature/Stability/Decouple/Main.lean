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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Stability.Decouple.Finite
import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import Mathlib.MeasureTheory.Measure.Continuity

/-! The countable decoupling comparison for edge-disjoint pairs of walks (pl:2948–2954). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

namespace FPPCurvature

/-- Giving the two walks in each edge-disjoint pair independent fields can only increase
the probability that some pair meets both cost thresholds (pl:2948–2951). -/
theorem measure_exists_pair_le_prod (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {ι : Type} [Countable ι] (x₁ y₁ x₂ y₂ : ι → Vertex 1)
    (π₁ : (k : ι) → (latticeGraph 1).Walk (x₁ k) (y₁ k))
    (π₂ : (k : ι) → (latticeGraph 1).Walk (x₂ k) (y₂ k))
    (hdisj : ∀ k, ∀ e ∈ (π₁ k).edges, e ∉ (π₂ k).edges)
    (I₁ I₂ : ι → Set ℝ) (hI₁ : ∀ k, ∀ u v : ℝ, u ≤ v → v ∈ I₁ k → u ∈ I₁ k)
    (hI₂ : ∀ k, ∀ u v : ℝ, u ≤ v → v ∈ I₂ k → u ∈ I₂ k) :
    P {ω | ∃ k, (walkCost ω (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost ω (π₂ k) : ℝ) ∈ I₂ k} ≤
      (P.prod P) {z | ∃ k, (walkCost z.1 (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost z.2 (π₂ k) : ℝ) ∈ I₂ k} :=
      by
  classical
  let C (s : Finset ι) : Set (Config 1) :=
    {ω | ∃ k : s, (walkCost ω (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost ω (π₂ k) : ℝ) ∈ I₂ k}
  have hC : (⋃ s, C s) =
      {ω | ∃ k, (walkCost ω (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost ω (π₂ k) : ℝ) ∈ I₂ k} := by
    ext ω
    rw [mem_iUnion]
    change (∃ (s : Finset ι) (k : s), _) ↔ ∃ k : ι, _
    exact ⟨fun ⟨_, k, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨{k}, ⟨k, Finset.mem_singleton_self _⟩, hk⟩⟩
  have hd : Directed (· ⊆ ·) C := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro ω ⟨k, hk⟩
      exact ⟨⟨k, Finset.mem_union_left _ k.property⟩, hk⟩
    · rintro ω ⟨k, hk⟩
      exact ⟨⟨k, Finset.mem_union_right _ k.property⟩, hk⟩
  rw [← hC, hd.measure_iUnion]
  refine iSup_le fun s => ?_
  have hfinite :=
    decouple_measure_exists_pair_le_prod_finite F P hP
      (ι := s) (fun k => x₁ k) (fun k => y₁ k) (fun k => x₂ k) (fun k => y₂ k)
      (fun k => π₁ k) (fun k => π₂ k) (fun k => hdisj k)
      (fun k => I₁ k) (fun k => I₂ k) (fun k a b h => hI₁ k b a h) (fun k a b h => hI₂ k b a h)
  exact hfinite.trans (measure_mono fun _ ⟨k, hk⟩ => ⟨k, hk⟩)

end FPPCurvature
