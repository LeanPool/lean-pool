/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Law
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform long-path bounds from the proved Kesten estimate -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Percolation

/-- Moving the starting vertex to the origin preserves the path cost in the shifted weights. -/
theorem exists_origin_path_of_path (ω : Config) {x y : ℤ × ℤ} (γ : grid.Walk x y) :
    ∃ z : ℤ × ℤ, ∃ π : grid.Walk 0 z,
      (π.IsPath ↔ γ.IsPath) ∧ π.length = γ.length ∧
      walkCost (ω ∘ Bridge.edgeShift x) π = walkCost ω γ := by
  let π₁ := Bridge.walkEquivOfIso (Bridge.shiftIso (-x)) x y γ
  let π := π₁.copy (add_neg_cancel x) rfl
  refine ⟨y + -x, π, ?_, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isPath_copy _ _ _).trans (Bridge.isPath_walkEquivOfIso _ _)
  · exact (SimpleGraph.Walk.length_copy _ _ _).trans (Bridge.length_walkEquivOfIso _ _)
  · apply (Bridge.walkCost_copy (ω ∘ Bridge.edgeShift x) π₁ _ _).trans
    apply Bridge.dartWeightSum_map
    intro e
    change ω (Bridge.edgeShift x (Bridge.edgeShift (-x) e)) = ω e
    rw [← Equiv.Perm.mul_apply, ← Bridge.edgeShift_add, add_neg_cancel,
      Bridge.edgeShift_zero]
    rfl

/-- The fixed-length threshold estimate holds at every deterministic starting vertex. -/
theorem measure_path_cost_lt_at_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {a c : ℝ}
    (h : ∀ (P : Measure Config) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ n : ℕ, 1 ≤ n →
        P {ω | ∃ y : ℤ × ℤ, ∃ γ : grid.Walk 0 y,
          γ.IsPath ∧ n ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * n} ≤
          ENNReal.ofReal (Real.exp (-(c * n))))
    (P : Measure Config) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (x : ℤ × ℤ) (n : ℕ) (hn : 1 ≤ n) :
    P {ω | ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
      γ.IsPath ∧ n ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * n} ≤
      ENNReal.ofReal (Real.exp (-(c * n))) := by
  let T := compEquiv ℝ≥0 (Bridge.edgeShift x)
  have hsub : {ω : Config | ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
      γ.IsPath ∧ n ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * n} ⊆
      T ⁻¹' {ω : Config | ∃ y : ℤ × ℤ, ∃ γ : grid.Walk 0 y,
        γ.IsPath ∧ n ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * n} := by
    rintro ω ⟨y, γ, hγ, hlen, hcost⟩
    obtain ⟨z, π, hp, hl, hc⟩ := exists_origin_path_of_path ω γ
    refine ⟨z, π, hp.mpr hγ, hl.symm ▸ hlen, ?_⟩
    rw [show T ω = ω ∘ Bridge.edgeShift x from Bridge.compEquiv_edgeShift_apply x ω, hc]
    exact hcost
  calc P _ ≤ P (T ⁻¹' _) := measure_mono hsub
    _ ≤ (P.map T) _ := Measure.le_map_apply T.measurable.aemeasurable _
    _ = P _ := by rw [(Bridge.measurePreserving_edgeShift x hP).map_eq]
    _ ≤ _ := h P hP n hn

/-- Summing an exponential tail over all larger integer lengths. -/
theorem tsum_exp_tail (c : ℝ) (hc : 0 < c) (m : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(c * ((m + k : ℕ) : ℝ))))) =
      ENNReal.ofReal ((1 - Real.exp (-c))⁻¹ * Real.exp (-c * m)) := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hfactor : ∀ k : ℕ, Real.exp (-(c * (m + k : ℕ))) =
      Real.exp (-c * m) * Real.exp (-c) ^ k := by
    intro k
    have he : -(c * ((m : ℝ) + k)) = -c * m + k * (-c) := by ring
    rw [Nat.cast_add, he, Real.exp_add, Real.exp_natCast_mul]
  simp_rw [hfactor, ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_pow (Real.exp_nonneg _)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    show (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-c)) =
      ENNReal.ofReal (1 - Real.exp (-c)) from by
        rw [ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one],
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

/-- One event controls all self-avoiding path lengths and finite starting sets. -/
theorem measure_longPaths_cost_lt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1)) :
    ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ (P : Measure Config) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ (V : Finset (ℤ × ℤ)) (m : ℕ), 1 ≤ m →
          P {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
            γ.IsPath ∧ m ≤ γ.length ∧
            (walkCost ω γ : ℝ) < a * γ.length} ≤
              ENNReal.ofReal (C * V.card * Real.exp (-c * m)) := by
  obtain ⟨a, c, ha, hc, h⟩ := Bridge.measure_exists_isPath_walkCost_lt_le F h0
  let C := (1 - Real.exp (-c))⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
  refine ⟨a, c, C, ha, hc, hC, fun P _ hP V m hm => ?_⟩
  let E (x : ℤ × ℤ) (k : ℕ) : Set Config :=
    {ω | ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
      γ.IsPath ∧ m + k ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * ((m + k : ℕ) : ℝ)}
  have hsub : {ω : Config | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
      γ.IsPath ∧ m ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * γ.length} ⊆
      ⋃ x ∈ V, ⋃ k : ℕ, E x k := by
    rintro ω ⟨x, hx, y, γ, hγ, hlen, hcost⟩
    refine mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hx, mem_iUnion.2 ⟨γ.length - m, ?_⟩⟩⟩
    exact ⟨y, γ, hγ, by omega, by simpa only [Nat.add_sub_of_le hlen] using hcost⟩
  calc P _ ≤ P (⋃ x ∈ V, ⋃ k : ℕ, E x k) := measure_mono hsub
    _ ≤ ∑ x ∈ V, P (⋃ k : ℕ, E x k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ V, ENNReal.ofReal (C * Real.exp (-c * m)) := by
      apply Finset.sum_le_sum
      intro x _
      refine (measure_iUnion_le _).trans ?_
      calc (∑' k : ℕ, P (E x k))
          ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(c * ((m + k : ℕ) : ℝ)))) :=
            tsum_le_tsum fun k => measure_path_cost_lt_at_le F h P hP x (m + k) (by omega)
        _ = _ := tsum_exp_tail c hc m
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

end AhlbergHoffman.Strict.Percolation
