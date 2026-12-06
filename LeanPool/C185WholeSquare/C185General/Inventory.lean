/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.Words

/-!
# Inventory in general
-/

@[expose] public section
namespace C185General
/-- The cost-three slack word with two `false` letters followed by `true`. -/
def slackA : Word 3 := ![false,false,true]
/-- The cost-three slack word with `false` followed by two `true` letters. -/
def slackB : Word 3 := ![false,true,true]
/-- The cost-four companion word whose coefficient supplies the slack correction. -/
def mate : Word 3 := ![true,true,false]
/-- The word is one of the two cost-three slack patterns. -/
def exceptional {m} (w : Word m) := List.ofFn w=List.ofFn slackA ∨ List.ofFn w=List.ofFn slackB
instance {m} (w : Word m) : Decidable (exceptional w) := by unfold exceptional;infer_instance
theorem subcritical_tight_or_exception {m} (w : Word m) (he : e w < 4) : allTight w ∨
  exceptional w := by
  have h := length_bound w
  have hm : m≤6 := by omega
  interval_cases m <;> revert w <;> decide
theorem exception_three {m} {w : Word m} (h : exceptional w) : ∃ h' : m=3,
  h' ▸ w=slackA ∨ h' ▸ w=slackB := by
  have hn : m=3 := by rcases h with h|h <;> simpa using congrArg List.length h
  subst m
  exact ⟨rfl,h.imp (fun z => List.ofFn_inj.mp z) (fun z => List.ofFn_inj.mp z)⟩
theorem known_costs : e slackA=3 ∧ e slackB=3 ∧ e mate=4 ∧ allTight mate := by decide
/-- Count oriented words of length `m` with cost `j`. -/
def countAt (m j : ℕ) := (Finset.univ.filter (fun w : Word m => e w=j)).card
/-- Count oriented words of lengths one through eight with cost `j`. -/
def inventory (j : ℕ) := (List.range 8).foldl (fun total i => total+countAt (i+1) j) 0
theorem word_counts : [inventory 1,inventory 2,inventory 3,inventory 4]=[3,4,8,17] := by decide
theorem positive_cost {m} (w : Word m) (hm : 0 < m) : 0<e w := by have := length_bound w;omega
end C185General
