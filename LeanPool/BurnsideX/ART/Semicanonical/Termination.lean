/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Relation
public import Lean.Elab.Tactic.Omega

/-!
# Termination of quantitatively decreasing turn sequences

Strict decrease of a nonnegative rational alone is insufficient. The greedy
proof supplies a uniform positive margin; flooring then gives a natural measure.
The turn relation, invariant, and cost are explicit parameters, not implemented
paper-specific definitions.
-/

@[expose] public section

namespace ART

/-- A progress rule decreasing a natural measure reaches a terminal state by
a finite sequence of steps, preserving the supplied invariant. -/
theorem exists_terminal_of_nat_descent {α : Type*}
    (step : α → α → Prop) (invariant terminal : α → Prop) (measure : α → ℕ)
    (hprogress : ∀ a, invariant a → ¬terminal a →
      ∃ b, invariant b ∧ step a b ∧ measure b < measure a)
    (a : α) (ha : invariant a) :
    ∃ b, invariant b ∧ terminal b ∧ Relation.ReflTransGen step a b := by
  suffices h : ∀ k, ∀ a, measure a = k → invariant a →
      ∃ b, invariant b ∧ terminal b ∧ Relation.ReflTransGen step a b by
    exact h (measure a) a rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hmeasure ha
    by_cases hterminal : terminal a
    · exact ⟨a, ha, hterminal, Relation.ReflTransGen.refl⟩
    · obtain ⟨b, hb, hstep, hdecrease⟩ := hprogress a ha hterminal
      obtain ⟨c, hc, hterminalc, hbc⟩ := ih (measure b) (by omega) b rfl hb
      exact ⟨c, hc, hterminalc, hbc.head hstep⟩

/-- A nonnegative rational cost decreasing by at least one yields a finite
terminal turn sequence. The explicit uniform margin justifies termination. -/
theorem exists_terminal_of_rat_descent {α : Type*}
    (step : α → α → Prop) (invariant terminal : α → Prop) (cost : α → ℚ)
    (hnonneg : ∀ a, invariant a → 0 ≤ cost a)
    (hprogress : ∀ a, invariant a → ¬terminal a →
      ∃ b, invariant b ∧ step a b ∧ cost b + 1 ≤ cost a)
    (a : α) (ha : invariant a) :
    ∃ b, invariant b ∧ terminal b ∧ Relation.ReflTransGen step a b := by
  apply exists_terminal_of_nat_descent step invariant terminal (fun x => ⌊cost x⌋₊) ?_ a ha
  intro x hx hnot
  obtain ⟨y, hy, hstep, hdecrease⟩ := hprogress x hx hnot
  refine ⟨y, hy, hstep, ?_⟩
  have hfloor := Nat.floor_mono hdecrease
  rw [Nat.floor_add_one (hnonneg y hy)] at hfloor
  omega

end ART
