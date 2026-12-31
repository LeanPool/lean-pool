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
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-! Refilling a fixed set of edges preserves the independent product law. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corRefill_apply_mem {A : Set (Edge 1)} (ω ξ : Config 1) {e : Edge 1}
    (he : e ∈ A) : corRefill A ω ξ e = ξ e := by
  simp only [corRefill, ite_eq_left he]

theorem corRefill_apply_notMem {A : Set (Edge 1)} (ω ξ : Config 1) {e : Edge 1}
    (he : e ∉ A) : corRefill A ω ξ e = ω e := by
  simp only [corRefill, ite_eq_right he]

theorem measurable_corRefill (A : Set (Edge 1)) :
    Measurable (fun ω : Config 1 × Config 1 => corRefill A ω.1 ω.2) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ A
  · simpa only [corRefill, ite_eq_left h, Function.comp_def] using (measurable_pi_apply e).comp
      (measurable_snd : Measurable fun ω : Config 1 × Config 1 => ω.2)
  · simpa only [corRefill, ite_eq_right h, Function.comp_def] using (measurable_pi_apply e).comp
      (measurable_fst : Measurable fun ω : Config 1 × Config 1 => ω.1)

private theorem corRefill_preimage_pi (A : Set (Edge 1)) (s : Finset (Edge 1))
    (t : Edge 1 → Set ℝ≥0) [DecidablePred (· ∈ A)] :
    (fun ω : Config 1 × Config 1 => corRefill A ω.1 ω.2) ⁻¹' Set.pi ↑s t =
      Set.pi ↑(s.filter (· ∉ A)) t ×ˢ Set.pi ↑(s.filter (· ∈ A)) t := by
  let left := s.filter (· ∉ A)
  let right := s.filter (· ∈ A)
  ext ω
  change (∀ e ∈ s, corRefill A ω.1 ω.2 e ∈ t e) ↔
    (∀ e ∈ left, ω.1 e ∈ t e) ∧ (∀ e ∈ right, ω.2 e ∈ t e)
  constructor
  · intro h
    constructor
    · intro e he
      obtain ⟨hes, hA⟩ := Finset.mem_filter.mp he
      simpa only [corRefill, ite_eq_right hA] using h e hes
    · intro e he
      obtain ⟨hes, hA⟩ := Finset.mem_filter.mp he
      simpa only [corRefill, ite_eq_left hA] using h e hes
  · rintro ⟨hl, hr⟩ e he
    by_cases hA : e ∈ A
    · simpa only [corRefill, ite_eq_left hA] using hr e (Finset.mem_filter.mpr ⟨he, hA⟩)
    · simpa only [corRefill, ite_eq_right hA] using hl e (Finset.mem_filter.mpr ⟨he, hA⟩)

theorem corRefill_map_prod (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (A : Set (Edge 1)) :
    Measurable (fun ω : Config 1 × Config 1 => corRefill A ω.1 ω.2) ∧
      (P.prod P).map (fun ω : Config 1 × Config 1 => corRefill A ω.1 ω.2) = P := by
  classical
  refine ⟨measurable_corRefill A, ?_⟩
  rw [IsIIDWeights.eq_infinitePi hP]
  apply Measure.eq_infinitePi
  intro s t ht
  let left := s.filter (· ∉ A)
  let right := s.filter (· ∈ A)
  rw [Measure.map_apply (measurable_corRefill A)
    (MeasurableSet.pi s.countable_toSet ht), corRefill_preimage_pi, Measure.prod_prod]
  rw [Measure.infinitePi_pi (fun _ : Edge 1 => F) (s := left)
      (fun e he => ht e (Finset.mem_filter.mp he).1),
    Measure.infinitePi_pi (fun _ : Edge 1 => F) (s := right)
      (fun e he => ht e (Finset.mem_filter.mp he).1)]
  dsimp only [left, right]
  rw [mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ A) (fun e => F (t e))

end FPPLattice
