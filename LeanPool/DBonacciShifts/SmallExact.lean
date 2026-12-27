/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.SmallShift

/-!
# The two exact state counts

The indexed machines attain the cut lower bounds. The existing correspondence
between the two sets of feasible sizes transfers the minima to positive inputs.
-/

@[expose] public section

namespace Multinacci.Dyadic

/-- Budgets for machines that return the required optional output on every word. -/
def full (d s : ℕ) : Set ℕ :=
  {n | ∃ a : Machine n, ∀ w, observe a w = shiftedBy d s w}

/-- Budgets constrained only by legal words whose first digit is one. -/
def positive (d s : ℕ) : Set ℕ :=
  {n | ∃ a : Machine n, ∀ v, legal d 0 (true :: v) = true →
    observe a (true :: v) = shiftedBy d s (true :: v)}

theorem tight (d : ℕ) (hd : 2 ≤ d) (two : Bool) :
    IsLeast (full d (offset two)) (capacity d two) ∧
    IsLeast (positive d (offset two)) (capacity d two) := by
  have eq : positive d (offset two) = full d (offset two) :=
    Set.ext fun n => CanonicalPoint.same_budget d _ hd n
  rw [eq, and_self]
  refine ⟨⟨machine hd two, correct hd two⟩, ?_⟩
  rintro n ⟨m, ok⟩
  cases two
  · exact lower d 1 0 hd (by simp [cut]) n m ok
  · exact lower d 2 1 hd (by simp [cut, weight, block]) n m ok

theorem exact_one (d : ℕ) (hd : 2 ≤ d) :
    IsLeast (full d 1) (2 * d - 1) ∧ IsLeast (positive d 1) (2 * d - 1) := by
  have eq : 2 * d - 1 = capacity d false := by simp [capacity]; omega
  rw [eq]
  exact tight d hd false

theorem exact_two (d : ℕ) (hd : 2 ≤ d) :
    IsLeast (full d 2) (3 * d - 2) ∧ IsLeast (positive d 2) (3 * d - 2) := by
  have eq : 3 * d - 2 = capacity d true := by simp [capacity]; omega
  rw [eq]
  exact tight d hd true

end Multinacci.Dyadic
