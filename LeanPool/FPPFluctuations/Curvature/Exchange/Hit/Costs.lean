/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The cost comparison for missing rows and for segments of a comparison walk (pl:4819–4824). -/

public section

open scoped BigOperators

namespace FPPCurvature

/-- A budget of one scaled unit above the total row gain forces a visit to every row. The
complementary costs are combined in `rest` and the visiting segments in `cost`. -/
theorem hit_all_rows_of_cost_budget (visited : Finset (Fin 4))
    (gain cost : Fin 4 → ℝ) (rest A B H : ℝ)
    (hH : 0 < H) (hA : 0 ≤ A) (hB : B + 4 * A + 1 ≤ H)
    (hgain : ∀ i, 10 * H ≤ gain i) (hrest : -B ≤ rest)
    (hcost : ∀ i ∈ visited, -gain i - A ≤ cost i)
    (hbudget : rest + ∑ i ∈ visited, cost i ≤ -(∑ i, gain i) + 1) :
    visited = Finset.univ := by
  classical
  by_contra hne
  have hn := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩))
  obtain ⟨j, hj, hj'⟩ := hn
  have hall (i : Fin 4) (hi : i ∈ Finset.univ \ visited) : 0 ≤ gain i := by
    linarith only [hgain i, hH]
  have hj'' : j ∈ Finset.univ \ visited := Finset.mem_sdiff.mpr ⟨hj, hj'⟩
  have hmissing := Finset.single_le_sum hall hj''
  have hsplit := Finset.sum_sdiff (s₁ := visited) (s₂ := Finset.univ) (f := gain)
      (Finset.subset_univ _)
  have hc : ∑ i ∈ visited, (-gain i - A) ≤ ∑ i ∈ visited, cost i := Finset.sum_le_sum hcost
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul] at hc
  have hc4 : (visited.card : ℝ) ≤ 4 := by
    exact_mod_cast (Finset.card_le_univ visited : visited.card ≤ 4)
  have hA' := mul_le_mul_of_nonneg_right hc4 hA
  linarith only [hbudget, hB, hrest, hc, hA', hmissing, hsplit, hgain j, hH]

/-- Once all rows are visited, no individual segment can exceed its prescribed cap. -/
theorem hit_row_caps_of_cost_budget (gain cost : Fin 4 → ℝ) (rest A B H : ℝ)
    (hB : B + 3 * A + 1 ≤ H) (hrest : -B ≤ rest)
    (hcost : ∀ i, -gain i - A ≤ cost i)
    (hbudget : rest + ∑ i, cost i ≤ -(∑ i, gain i) + 1) :
    ∀ j, cost j ≤ -gain j + H := by
  intro j
  classical
  let others := Finset.univ.erase j
  have hsplit (f : Fin 4 → ℝ) : ∑ i ∈ others, f i + f j = ∑ i, f i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hc : ∑ i ∈ others, (-gain i - A) ≤ ∑ i ∈ others, cost i :=
    Finset.sum_le_sum fun i _ => hcost i
  have hcard : others.card = 3 := by simp [others]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at hc
  norm_num at hc
  linarith only [hbudget, hB, hrest, hc, hsplit cost, hsplit gain]

/-- With bounded row offsets the combined exterior and gap budget is independent of the
individual gains, even though the row cap itself grows with `H`. -/
theorem hit_rest_cost_of_cost_budget (gain cost : Fin 4 → ℝ) (rest A : ℝ)
    (hcost : ∀ i, -gain i - A ≤ cost i)
    (hbudget : rest + ∑ i, cost i ≤ -(∑ i, gain i) + 1) :
    rest ≤ 1 + 4 * A := by
  have hc : ∑ i : Fin 4, (-gain i - A) ≤ ∑ i, cost i :=
    Finset.sum_le_sum fun i _ => hcost i
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul] at hc
  norm_num at hc
  linarith only [hbudget, hc]

end FPPCurvature
