/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Balanced
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Main

/-! Unconditional exports for CF-COMPARE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The comparison estimate with the box hypothesis on all short strips. -/
theorem compare_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ B : ℝ, 0 < γ ∧ 0 ≤ B ∧ ∀ L₀ pstar : ℝ, 0 < pstar → ∀ l₀ : ℕ,
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
    ∀ Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop, B + 3 < L₀ →
    (∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a' : ℤ) (h' : ℝ),
      ENNReal.ofReal pstar ≤ P (boxEvent μ t h' Adm B L₀ l a' l')) →
    ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ, C₀ * m ≤ s → ∀ R : ℝ, 1 ≤ R → R ≤ (m : ℝ) ^ γ →
    ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ scaleR μ s t / (20 * Real.sqrt m) →
    ∀ (a : ℤ) (h : ℝ) {ι : Type} [Countable ι] (src tgt : ι → Vertex 1)
      (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k)) (avail : ι → Config 1 → Prop)
      (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ),
    (∀ k, MeasurableSet {ω | avail k ω}) → (∀ k, Measurable (val k)) → Measurable U →
    Measurable Z →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      (avail k ω ↔ avail k ω')) →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      ω ≤ ω' → val k ω ≤ val k ω') →
    (∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) →
      ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
      (∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * R * scaleW μ s t)) →
      ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
        ∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          ω' ≤ ω → val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q') →
    (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω) →
    (∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      Z ω = Z ω') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (bandBox t h a s (2 * R * scaleW μ s t))
      {ω | |U ω - Z ω| ≤ d₀ ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d₀ ∧
        ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
          (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
          IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t} ω ≤
      ENNReal.ofReal (C * (m : ℝ) ^ (-γ)) := by
  exact @compare_of_useful_of_inputs
    @scaleW_ratio_of_useful
    @crossing_typical_pieces_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

/-- a:compare + a:count (pl:2814–2850) with the restriction remark (pl:2849–2850), cut-aligned
(o:cylinder pl:4117): the partition `a = cut 0 < … < cut m = a + s` into parts of lengths in
`[s/(2m), 2s/m]` is part of the input; the box-probability premise ranges only over the boxes of
Lemma a:box on the parts `[cut j, cut (j+1)]` that are retained (their `L₀ W_l`-neighbourhood lies
  in
the box `𝓡`, `l = ⌊s/m⌋`); substitution is required only for portions between two consecutive
partition columns. -/
theorem compare_partition_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ B : ℝ, 0 < γ ∧ 0 ≤ B ∧ ∀ L₀ pstar : ℝ, 0 < pstar →
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
    ∀ Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop, B + 3 < L₀ →
    ∀ m : ℕ, m₀ ≤ m → ∀ s : ℕ, C₀ * m ≤ s → ∀ R : ℝ, 1 ≤ R → R ≤ (m : ℝ) ^ γ →
    ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ scaleR μ s t / (20 * Real.sqrt m) →
    ∀ (a : ℤ) (h : ℝ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
    (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
      ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
    (∀ j < m, ∀ h' : ℝ, |h' - h| + L₀ * scaleW μ (s / m : ℕ) t ≤ 2 * R * scaleW μ s t →
      ENNReal.ofReal pstar ≤
        P (boxEvent μ t h' Adm B L₀ (s / m) (cut j) (cut (j + 1) - cut j).toNat)) →
    ∀ {ι : Type} [Countable ι] (src tgt : ι → Vertex 1)
      (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k)) (avail : ι → Config 1 → Prop)
      (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ),
    (∀ k, MeasurableSet {ω | avail k ω}) → (∀ k, Measurable (val k)) → Measurable U →
    Measurable Z →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      (avail k ω ↔ avail k ω')) →
    (∀ k (ω ω' : Config 1), (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      ω ≤ ω' → val k ω ≤ val k ω') →
    (∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) →
      (∃ j < m, x.1 = cut j ∧ y.1 = cut (j + 1)) →
      ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
      (∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s (2 * R * scaleW μ s t)) →
      ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
        ∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
          ω' ≤ ω → val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q') →
    (∀ᵐ ω ∂P, (∀ k, avail k ω → U ω ≤ val k ω) ∧ ∃ k, avail k ω ∧ val k ω = U ω) →
    (∀ ω ω' : Config 1, (∀ e ∉ bandBox t h a s (2 * R * scaleW μ s t), ω e = ω' e) →
      Z ω = Z ω') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (bandBox t h a s (2 * R * scaleW μ s t))
      {ω | |U ω - Z ω| ≤ d₀ ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d₀ ∧
        ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
          (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
          IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t} ω ≤
      ENNReal.ofReal (C * (m : ℝ) ^ (-γ)) := by
  exact @compare_partition_of_useful_of_inputs
    @scaleW_ratio_of_useful
    @crossing_typical_pieces_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
