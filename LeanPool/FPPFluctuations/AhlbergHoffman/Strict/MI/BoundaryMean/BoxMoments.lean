/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BoundaryMean.CoordinateCosts
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Second moments of the coordinate sums

The horizontal estimate needs no independence; the centered column estimate uses finite-range
dependence.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BoundaryMean

variable {P : Measure Config} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem integral_sq_sum_le {ι : Type*} (S : Finset ι) {X : ι → Config → ℝ}
    (hX : ∀ i ∈ S, MemLp (X i) 2 P) {K : ℝ}
    (hXK : ∀ i ∈ S, ∫ ω, X i ω ^ 2 ∂P ≤ K) :
    ∫ ω, (∑ i ∈ S, X i ω) ^ 2 ∂P ≤ (S.card : ℝ) ^ 2 * K := by
  have hi := (memLp_finsetSum S hX).integrable_sq
  have hj : Integrable (fun ω => (S.card : ℝ) * ∑ i ∈ S, X i ω ^ 2) P :=
    (integrable_finsetSum S (fun i hi => (hX i hi).integrable_sq)).const_mul _
  calc ∫ ω, (∑ i ∈ S, X i ω) ^ 2 ∂P
      ≤ ∫ ω, (S.card : ℝ) * ∑ i ∈ S, X i ω ^ 2 ∂P :=
        integral_mono hi hj (fun ω => sq_sum_le_card_mul_sum_sq)
    _ = (S.card : ℝ) * ∑ i ∈ S, ∫ ω, X i ω ^ 2 ∂P := by
      rw [integral_const_mul, integral_finsetSum S (fun i hi => (hX i hi).integrable_sq)]
    _ ≤ (S.card : ℝ) * ∑ _i ∈ S, K :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hXK) (Nat.cast_nonneg _)
    _ = (S.card : ℝ) ^ 2 * K := by rw [Finset.sum_const, nsmul_eq_mul]; ring

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem memLp_horizontalCost (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (N : ℕ) :
    MemLp (horizontalCost N) 2 P :=
  memLp_finsetSum _ fun _ _ => memLp_hCost hP hMoment _

theorem memLp_columnCost (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (N : ℕ) (i : ℤ) :
    MemLp (columnCost N i) 2 P :=
  memLp_finsetSum _ fun _ _ => memLp_vCost hP hMoment _

theorem integral_sq_horizontalCost_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (N : ℕ) :
    ∫ ω, horizontalCost N ω ^ 2 ∂P ≤ 4 * (N : ℝ) ^ 2 * (localSecondMoment P).toReal := by
  have h := integral_sq_sum_le (Finset.Ico (-(N : ℤ)) N)
    (fun j _ => memLp_hCost hP hMoment (j, 0))
    (fun j _ => integral_sq_hCost_le hP hMoment (j, 0))
  have hcard : (Finset.Ico (-(N : ℤ)) N).card = 2 * N := by rw [Int.card_Ico]; omega
  simpa only [horizontalCost, hcard, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc] using h

theorem variance_columnCost_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (N : ℕ) (i : ℤ) :
    variance (columnCost N i) P ≤ 14 * N * (localSecondMoment P).toReal := by
  have heq : columnCost N i = fun ω => ∑ k ∈ Finset.range (2 * N),
      (Shape.vCost ω (i, -(N : ℤ) + (k : ℤ)) : ℝ) := funext (columnCost_eq_range N i)
  rw [heq]
  convert variance_column_le hP hMoment i (-(N : ℤ)) (2 * N) using 1
  push_cast
  ring

theorem integral_local_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (y : ℤ × ℤ) :
    ∫ ω, (Shape.vCost ω y : ℝ) ∂P ≤ 1 + (localSecondMoment P).toReal := by
  have hm := memLp_vCost hP hMoment y
  have hi : Integrable (fun ω => 1 + (Shape.vCost ω y : ℝ) ^ 2) P :=
    (integrable_const 1).add hm.integrable_sq
  have hbound : ∫ ω, (Shape.vCost ω y : ℝ) ∂P ≤
      ∫ ω, 1 + (Shape.vCost ω y : ℝ) ^ 2 ∂P := by
    apply integral_mono (hm.integrable (by norm_num)) hi
    intro ω
    nlinarith only [sq_nonneg ((Shape.vCost ω y : ℝ) - 1)]
  rw [integral_add (integrable_const 1) hm.integrable_sq, integral_const,
    probReal_univ, one_smul] at hbound
  exact hbound.trans (add_le_add le_rfl (integral_sq_vCost_le hP hMoment y))

theorem integral_columnCost_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (N : ℕ) (i : ℤ) :
    ∫ ω, columnCost N i ω ∂P ≤ 2 * N * (1 + (localSecondMoment P).toReal) := by
  unfold columnCost
  rw [integral_finsetSum _ (fun j _ =>
    (memLp_vCost hP hMoment (i, j)).integrable (by norm_num))]
  have hcard : (Finset.Ico (-(N : ℤ)) N).card = 2 * N := by rw [Int.card_Ico]; omega
  calc ∑ j ∈ Finset.Ico (-(N : ℤ)) N, ∫ ω, (Shape.vCost ω (i, j) : ℝ) ∂P
      ≤ ∑ _j ∈ Finset.Ico (-(N : ℤ)) N, (1 + (localSecondMoment P).toReal) :=
        Finset.sum_le_sum fun j _ => integral_local_le hP hMoment (i, j)
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

end AhlbergHoffman.Strict.BoundaryMean
