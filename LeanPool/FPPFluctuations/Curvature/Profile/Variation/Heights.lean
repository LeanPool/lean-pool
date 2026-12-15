/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! Estimates for integer height cells and the typical-piece pigeonhole argument. -/

public section

open scoped BigOperators

namespace FPPCurvature

theorem variation_floor_abs_sub_le (u v : ℝ) :
    |((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ)| ≤ |u - v| + 1 := by
  rw [Int.cast_sub, abs_le]
  constructor
  · have h := neg_abs_le (u - v)
    linarith only [h, Int.lt_floor_add_one u, Int.floor_le v]
  · have h := le_abs_self (u - v)
    linarith only [h, Int.floor_le u, Int.lt_floor_add_one v]

theorem variation_abs_sub_le_floor (u v : ℝ) :
    |u - v| ≤ |((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ)| + 1 := by
  rw [Int.cast_sub, abs_le]
  constructor
  · have h := neg_abs_le ((⌊u⌋ : ℝ) - ⌊v⌋)
    linarith only [h, Int.floor_le u, Int.lt_floor_add_one v]
  · have h := le_abs_self ((⌊u⌋ : ℝ) - ⌊v⌋)
    linarith only [h, Int.lt_floor_add_one u, Int.floor_le v]

theorem variation_height_mem_cell {w : ℝ} (hw : 0 < w) (u : ℝ) :
    (⌊u / w⌋ : ℝ) * w ≤ u ∧ u ≤ (⌊u / w⌋ : ℝ) * w + w := by
  exact ⟨(le_div_iff₀ hw).1 (Int.floor_le _), by
    have h := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (u / w))
    rw [add_mul, one_mul] at h
    exact h.le⟩

theorem variation_typical_budget {m : ℕ} (u A : ℕ → ℝ) {q w B₀ : ℝ}
    (hq : 0 < q) (hw : 0 < w) (hB₀ : 0 < B₀)
    (hbad : 2 * ((Finset.range m).filter fun j =>
      |u (j + 1) - u j| ≤ (2 * B₀ + 1) * w ∧
        -((2 * B₀ + 1) * q) ≤ A j).card < m) :
    B₀ * m < ∑ j ∈ Finset.range m,
      (|((⌊u (j + 1) / w⌋ - ⌊u j / w⌋ : ℤ) : ℝ)| + max 0 (-A j) / q) := by
  classical
  let good : ℕ → Prop := fun j => |u (j + 1) - u j| ≤ (2 * B₀ + 1) * w ∧
    -((2 * B₀ + 1) * q) ≤ A j
  let S := (Finset.range m).filter fun j => ¬ good j
  let cost := fun j => |((⌊u (j + 1) / w⌋ - ⌊u j / w⌋ : ℤ) : ℝ)| + max 0 (-A j) / q
  have hn : ∀ j, 0 ≤ cost j := fun _ =>
    add_nonneg (abs_nonneg _) (div_nonneg (le_max_left ..) hq.le)
  have hc : ((Finset.range m).filter good).card + S.card = m := by
    simpa only [S, Finset.card_range] using (Finset.card_filter_add_card_filter_not (s :=
      Finset.range m) good)
  have hm : m < 2 * S.card := by
    change 2 * ((Finset.range m).filter good).card < m at hbad
    omega
  have hlo (j : ℕ) (hj : j ∈ S) : 2 * B₀ ≤ cost j := by
    have hng : ¬ good j := (Finset.mem_filter.mp hj).2
    have hy : 2 * B₀ < |((⌊u (j + 1) / w⌋ - ⌊u j / w⌋ : ℤ) : ℝ)| ∨
        2 * B₀ < max 0 (-A j) / q := by
      by_contra! h
      apply hng
      constructor
      · have hb := variation_abs_sub_le_floor (u (j + 1) / w) (u j / w)
        rw [← sub_div, abs_div, abs_of_pos hw] at hb
        exact (div_le_iff₀ hw).1 (hb.trans (add_le_add_left h.1 1))
      · have hq' := (div_le_iff₀ hq).1 h.2
        nlinarith only [hq', le_max_right (0 : ℝ) (-A j), hq]
    rcases hy with hy | hy
    · exact hy.le.trans (le_add_of_nonneg_right (div_nonneg (le_max_left ..) hq.le))
    · exact hy.le.trans (le_add_of_nonneg_left (abs_nonneg _))
  calc
    B₀ * m < B₀ * (2 * (S.card : ℝ)) :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hm) hB₀
    _ = ∑ _j ∈ S, 2 * B₀ := by simp [mul_comm, mul_assoc]
    _ ≤ ∑ j ∈ S, cost j := Finset.sum_le_sum hlo
    _ ≤ ∑ j ∈ Finset.range m, cost j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hn j)

end FPPCurvature
