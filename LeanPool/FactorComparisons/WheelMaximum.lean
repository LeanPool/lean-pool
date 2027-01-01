/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.WheelBudget

/-!
# One generator for both lower bounds

Choose a maximal affordable product and compare its bound with the quadratic construction
before quantifying over all admissible cycle lists.
-/

@[expose] public section

namespace FactorBound
open Finset

/-- One witness dominates all the affordable coprime products and the square. -/
lemma simultaneous (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ B, Forces k m B ∧ m ^ 2 ≤ B ∧
      ∀ S : Finset ℕ, coprimePeriods S → ∑ i ∈ S, i ≤ m →
        (∏ i ∈ S, i) + (if 2 ≤ m then 1 else 0) ≤ B := by
  classical
  let candidates := (range (m + 1)).powerset.filter fun S => coprimePeriods S ∧ ∑ i ∈ S, i ≤ m
  have empty : ∅ ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [coprimePeriods]⟩
  obtain ⟨S, hS, big⟩ := exists_max_image candidates (fun S => ∏ i ∈ S, i) ⟨_, empty⟩
  have c : coprimePeriods S ∧ ∑ i ∈ S, i ≤ m := (mem_filter.mp hS).2
  have best : ∀ T, coprimePeriods T → ∑ i ∈ T, i ≤ m → ∏ i ∈ T, i ≤ ∏ i ∈ S, i := by
    intro T g h
    apply big
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, g, h⟩
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hi).trans h))
  rcases le_total (m ^ 2) ((∏ i ∈ S, i) + if 2 ≤ m then 1 else 0) with u | u
  · exact ⟨_, affordable hk hm c.1 c.2, u, fun T g h => Nat.add_le_add_right (best T g h) _⟩
  · exact ⟨_, square hk hm, le_rfl, fun T g h => (Nat.add_le_add_right (best T g h) _).trans u⟩

end FactorBound
