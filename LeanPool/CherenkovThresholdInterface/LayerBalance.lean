/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module
public import LeanPool.CherenkovThresholdInterface.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite-layer transmission balance

A scalar equilibrium balances the supply from the sharp medium against
attenuation in finitely many layers. The per-layer residuals are independently
bounded. Their total budget gives all possible optical thresholds, including
both endpoints. The equilibrium is a candidate constitutive model.
-/

namespace LeanPool.CherenkovThresholdInterface

open scoped BigOperators

public section

/-- Supply from the sharp medium equals layer attenuation minus residual forcing. -/
@[expose] def layerBalance {ι : Type*} (layers : Finset ι) (width residual : ι → Rat)
    (H e indexExcess : Rat) : Prop :=
  H * (e - indexExcess) =
    ∑ i ∈ layers, (width i * indexExcess - residual i)

/-- The layer equilibrium eliminates all layer variables except total width and residual. -/
theorem layer_balance_iff {ι : Type*} {layers : Finset ι} {width residual : ι → Rat}
    {H e indexExcess : Rat} (denominator : H + ∑ i ∈ layers, width i ≠ 0) :
    layerBalance layers width residual H e indexExcess ↔
      indexExcess = (H * e + ∑ i ∈ layers, residual i) / (H + ∑ i ∈ layers, width i) := by
  rw [layerBalance, Finset.sum_sub_distrib, ← Finset.sum_mul, eq_div_iff denominator]
  constructor <;> intro balance <;> linarith only [balance]

/-- With zero residual the layer balance derives the candidate softened excess. -/
theorem layer_balance_zero {ι : Type*} {layers : Finset ι} {width : ι → Rat}
    {H e indexExcess : Rat} (hH : 0 < H) (hwidth : ∀ i ∈ layers, 0 ≤ width i) :
    layerBalance layers width (fun _ => 0) H e indexExcess ↔
      indexExcess = excess H (∑ i ∈ layers, width i) e := by
  have total_nonneg : 0 ≤ ∑ i ∈ layers, width i := Finset.sum_nonneg hwidth
  rw [layer_balance_iff (by positivity), Finset.sum_const_zero, add_zero, excess_eq, mul_comm H e]

private theorem residual_range {ι : Type*} (layers : Finset ι) (budget : ι → Rat)
    (hbudget : ∀ i ∈ layers, 0 ≤ budget i) (total : Rat) :
    (∃ r : ι → Rat, (∀ i ∈ layers, -budget i ≤ r i ∧ r i ≤ budget i) ∧
      ∑ i ∈ layers, r i = total) ↔
      -(∑ i ∈ layers, budget i) ≤ total ∧ total ≤ ∑ i ∈ layers, budget i := by
  constructor
  · rintro ⟨r, bounds, rfl⟩
    refine ⟨?_, Finset.sum_le_sum (fun i hi => (bounds i hi).2)⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i hi => (bounds i hi).1)
  · intro bounds
    let B := ∑ i ∈ layers, budget i
    change -B ≤ total ∧ total ≤ B at bounds
    have B_nonneg : 0 ≤ B := Finset.sum_nonneg hbudget
    rcases eq_or_lt_of_le B_nonneg with zero | positive
    · have total_zero : total = 0 := by linarith only [zero, bounds.1, bounds.2]
      exact ⟨fun _ => 0, fun i hi => ⟨neg_nonpos.mpr (hbudget i hi), hbudget i hi⟩,
        by simp [total_zero]⟩
    · let fraction := total / B
      have lower : -1 ≤ fraction := (le_div_iff₀ positive).mpr (by linarith only [bounds.1])
      have upper : fraction ≤ 1 := (div_le_iff₀ positive).mpr (by simpa using bounds.2)
      refine ⟨fun i => fraction * budget i, fun i hi => ⟨?_, ?_⟩, ?_⟩
      · simpa using mul_le_mul_of_nonneg_right lower (hbudget i hi)
      · simpa using mul_le_mul_of_nonneg_right upper (hbudget i hi)
      · rw [← Finset.mul_sum]
        exact div_mul_cancel₀ total positive.ne'

/-- Independent layer errors give an exact feasible excess band. Every point in the
band is attained, even when the budget vanishes. -/
theorem layer_excess_range {ι : Type*} (layers : Finset ι) (width budget : ι → Rat)
    {H e indexExcess : Rat} (hH : 0 < H)
    (hwidth : ∀ i ∈ layers, 0 ≤ width i) (hbudget : ∀ i ∈ layers, 0 ≤ budget i) :
    (∃ r : ι → Rat, (∀ i ∈ layers, -budget i ≤ r i ∧ r i ≤ budget i) ∧
      layerBalance layers width r H e indexExcess) ↔
    (H * e - ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i) ≤ indexExcess ∧
      indexExcess ≤ (H * e + ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i) := by
  have denominator : 0 < H + ∑ i ∈ layers, width i :=
    add_pos_of_pos_of_nonneg hH (Finset.sum_nonneg hwidth)
  rw [div_le_iff₀ denominator, le_div_iff₀ denominator]
  have balance_iff (residual : ι → Rat) : layerBalance layers width residual H e indexExcess ↔
      ∑ i ∈ layers, residual i = indexExcess * (H + ∑ i ∈ layers, width i) - H * e := by
    rw [layer_balance_iff denominator.ne', eq_div_iff denominator.ne']
    constructor <;> intro balance <;> linarith only [balance]
  simp only [balance_iff]
  rw [residual_range layers budget hbudget]
  constructor <;> intro interval <;> exact
    ⟨by linarith only [interval.1], by linarith only [interval.2]⟩

/-- The inverse of the upper index endpoint is the smallest attainable optical
threshold, and the inverse of the lower index endpoint is the largest. Every
intermediate threshold is attained by a layer residual within its budget. -/
theorem layer_threshold_range {ι : Type*} (layers : Finset ι) (width budget : ι → Rat)
    {H e t : Rat} (hH : 0 < H)
    (hwidth : ∀ i ∈ layers, 0 ≤ width i) (hbudget : ∀ i ∈ layers, 0 ≤ budget i)
    (total_budget : (∑ i ∈ layers, budget i) ≤ H * e) :
    (∃ x : Rat, 0 ≤ x ∧ t = 1 / (1 + x) ∧
      ∃ r : ι → Rat, (∀ i ∈ layers, -budget i ≤ r i ∧ r i ≤ budget i) ∧
        layerBalance layers width r H e x) ↔
    1 / (1 + (H * e + ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i)) ≤ t ∧
      t ≤ 1 / (1 + (H * e - ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i)) := by
  let lower := (H * e - ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i)
  let upper := (H * e + ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i)
  change _ ↔ 1 / (1 + upper) ≤ t ∧ t ≤ 1 / (1 + lower)
  have denominator : 0 < H + ∑ i ∈ layers, width i :=
    add_pos_of_pos_of_nonneg hH (Finset.sum_nonneg hwidth)
  have lower_nonneg : 0 ≤ lower := div_nonneg (sub_nonneg.mpr total_budget) denominator.le
  have upper_nonneg : 0 ≤ upper := div_nonneg
    (by linarith only [total_budget, Finset.sum_nonneg hbudget]) denominator.le
  have lower_pos : 0 < 1 + lower := by linarith only [lower_nonneg]
  have upper_pos : 0 < 1 + upper := by linarith only [upper_nonneg]
  constructor
  · rintro ⟨x, x_nonneg, rfl, residuals⟩
    obtain ⟨hlo, hhi⟩ := (layer_excess_range layers width budget hH hwidth hbudget).mp residuals
    exact ⟨one_div_le_one_div (by positivity) (by linarith only [hhi]),
      one_div_le_one_div lower_pos (by linarith only [hlo])⟩
  · intro bounds
    have t_pos : 0 < t := (_root_.one_div_pos.mpr upper_pos).trans_le bounds.1
    have lower_bound : lower ≤ 1 / t - 1 := by
      have inequality := (le_div_iff₀ lower_pos).mp bounds.2
      have other : 1 + lower ≤ 1 / t := (le_div_iff₀ t_pos).mpr
        (by simpa only [mul_comm] using inequality)
      linarith only [other]
    have upper_bound : 1 / t - 1 ≤ upper := by
      have inequality := (div_le_iff₀ upper_pos).mp bounds.1
      have other : 1 / t ≤ 1 + upper := (div_le_iff₀ t_pos).mpr
        (by simpa only [mul_comm] using inequality)
      linarith only [other]
    refine ⟨1 / t - 1, lower_nonneg.trans lower_bound, ?_,
      (layer_excess_range layers width budget hH hwidth hbudget).mpr ⟨lower_bound, upper_bound⟩⟩
    rw [show 1 + (1 / t - 1) = 1 / t by ring, one_div_one_div]

end

end LeanPool.CherenkovThresholdInterface
