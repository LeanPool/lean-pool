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
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Costs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! Missing-row exclusion and the segment caps in the physical cost units of the option walk. -/

public section

open scoped BigOperators

namespace FPPCurvature

/-- The first comparison uses the lower bounds for the row segments that are actually present.
An absent row contributes zero cost. The total comparison budget then forces all rows to be
present and gives the physical cap for each. -/
theorem hit_all_rows_and_physical_caps (visited : Finset (Fin 4))
    (gain cost : Fin 4 → ℝ) (rest A B H Q : ℝ)
    (hH : 0 < H) (hA : 0 ≤ A) (hB : B + 4 * A + 1 ≤ H) (hQ : 0 < Q)
    (hgain : ∀ i, 10 * H ≤ gain i) (hrest : -B * Q ≤ rest)
    (hcost : ∀ i ∈ visited, (-gain i - A) * Q ≤ cost i)
    (hbudget : rest + ∑ i ∈ visited, cost i ≤ (-(∑ i, gain i) + 1) * Q) :
    visited = Finset.univ ∧ ∀ i, cost i ≤ (-gain i + H) * Q := by
  let c := fun i => cost i / Q
  have hc : ∀ i ∈ visited, -gain i - A ≤ c i :=
    fun i hi => (le_div_iff₀ hQ).mpr (hcost i hi)
  have hl : -B ≤ rest / Q := (le_div_iff₀ hQ).mpr hrest
  have hdiv := (div_le_iff₀ hQ).mpr hbudget
  rw [add_div, Finset.sum_div] at hdiv
  have hall := hit_all_rows_of_cost_budget visited gain c (rest / Q) A B H
    hH hA hB hgain hl hc hdiv
  have hB' : B + 3 * A + 1 ≤ H := by linarith only [hA, hB]
  rw [hall] at hc hdiv
  have hcap := hit_row_caps_of_cost_budget gain c (rest / Q) A B H hB' hl
    (fun i => hc i (Finset.mem_univ _)) hdiv
  exact ⟨hall, fun i => (div_le_iff₀ hQ).mp (hcap i)⟩

end FPPCurvature
