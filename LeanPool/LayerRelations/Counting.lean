/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Periods

/-!
# Binary tests with a private pair

Each test separates a pair that all the other tests identify. Add the tests one at a time and
count their response vectors using the general lemmas in PairTools.
-/

@[expose] public section

namespace LengthRows

variable {X Y : Type} [Fintype X]

/-- A family of binary tests with a private separating pair for every test
    has strictly fewer tests than states. No linear algebra is required. -/
theorem private_pairs [Nonempty X] (S : Finset Y) (c : Y → X → Bool)
    (sep : ∀ w ∈ S, ∃ x y, c w x ≠ c w y ∧ ∀ v ∈ S, v ≠ w → c v x = c v y) :
    S.card < Fintype.card X := by
  classical
  let code (T : Finset Y) (x : X) := fun w => w ∈ T ∧ c w x = true
  have codeEq (T : Finset Y) (x y : X) :
      code T x = code T y ↔ ∀ v ∈ T, c v x = c v y := by
    constructor
    · intro eq v hv
      have h := congrFun eq v
      simpa [code, hv] using h
    · intro h
      funext v
      by_cases hv : v ∈ T
      · simp [code, hv, h v hv]
      · simp [code, hv]
  suffices h : ∀ T ⊆ S, T.card < count (code T) from
    lt_of_lt_of_le (h S (Finset.Subset.refl _)) (count_le _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => count_pos _
  | @insert w T hw ih =>
    intro sub
    have small : T ⊆ S := (Finset.subset_insert w T).trans sub
    obtain ⟨x, y, diff, rest⟩ := sep w (sub (Finset.mem_insert_self _ _))
    have strict : count (code T) < count (code (insert w T)) := by
      apply count_split
      · intro a b h
        exact (codeEq _ _ _).mpr fun v hv =>
          (codeEq _ _ _).mp h v (Finset.mem_insert_of_mem hv)
      · refine ⟨x, y, (codeEq _ _ _).mpr ?_, fun eq =>
          diff ((codeEq _ _ _).mp eq w (Finset.mem_insert_self _ _))⟩
        exact fun v hv => rest v (small hv) (by rintro rfl; contradiction)
    rw [Finset.card_insert_of_notMem hw]
    exact lt_of_le_of_lt (ih small) strict

end LengthRows
