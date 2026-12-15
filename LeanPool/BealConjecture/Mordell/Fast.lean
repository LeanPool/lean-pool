/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Mordell.Checker
import LeanPool.BealConjecture.Tactic.InlineNat

/-!
# Efficient reduction of the Mordell certificate checker

Inline each checker layer separately so that Lean shares the resulting terms
and can elaborate each layer within its default recursion limit. Each inlined
layer is definitionally equal to its checker implementation.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

/-- The hold for the Mordell finite exclusion, given by `x`. -/
def hold {α : Type} (x : α) := x

/-- The cut of type `α` used in the Mordell finite exclusion. -/
def cut {α : Type} (test : Form → α) (f : Form) : α :=
  hold (fun a b c₁ c₂ d₁ d₂ => test ⟨a, b, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩)
    f.a f.b f.c.plus f.c.minus f.d.plus f.d.minus

/-- Inline the lower and upper Hessian bound check for a proposed witness. -/
def angleReduced : Recursor → Form → ℕ → Vec → ℕ → ℕ → Test :=
  inline_nat [hold] (fun (r : Recursor) => angle (folds := ⟨@r⟩))

/-- Inline the sequence of Hessian bound checks at one form and exponent. -/
def solveReduced : Recursor → (Form → ℕ → Vec → ℕ → ℕ → Test) → Form → ℕ → Vec → Test :=
  inline_nat [hold] (fun (r : Recursor) test => solve (folds := ⟨@r⟩) (cut test))

/-- Inline the mod-three test that selects the lines to verify. -/
def sieveReduced : Recursor → (Form → ℕ → Vec → Test) → Form → ℕ → Test :=
  inline_nat [hold] (fun (r : Recursor) test => sieve (folds := ⟨@r⟩) (cut test))

/-- Inline the iteration over exponents for one cubic form. -/
def formReduced : Recursor → (Form → ℕ → Test) → Form → Test :=
  inline_nat [hold] (fun (r : Recursor) test => form (folds := ⟨@r⟩) (cut test))

/-- Inline the coefficient enumeration over one key interval. -/
def searchReduced : Recursor → (Form → Test) → ℕ → ℕ → Test :=
  inline_nat [hold] (fun (r : Recursor) test => search (folds := ⟨@r⟩) (cut test))

private theorem angleReduced_eq (r : Recursor) :
    angleReduced (@r) = fun f m v l u => angle f m v l u ⟨@r⟩ := by
  inline_nat_rfl

private theorem solveReduced_eq (r : Recursor) (test : Form → ℕ → Vec → ℕ → ℕ → Test) :
    solveReduced (@r) test = fun f m v => solve test f m v ⟨@r⟩ := by
  inline_nat_rfl

private theorem sieveReduced_eq (r : Recursor) (test : Form → ℕ → Vec → Test) :
    sieveReduced (@r) test = fun f m => sieve test f m ⟨@r⟩ := by
  inline_nat_rfl

private theorem formReduced_eq (r : Recursor) (test : Form → ℕ → Test) :
    formReduced (@r) test = fun f => form test f ⟨@r⟩ := by
  inline_nat_rfl

private theorem searchReduced_eq (r : Recursor) (test : Form → Test) :
    searchReduced (@r) test = fun l u => search test l u ⟨@r⟩ := by
  inline_nat_rfl

/-- Run the separately inlined checker layers with the given recursor. -/
def quick (r : Recursor) : ℕ → ℕ → Test :=
  searchReduced (@r) (formReduced (@r) (sieveReduced (@r) (solveReduced (@r) (angleReduced (@r)))))

theorem quick_eq (r : Recursor) : quick (@r) = checker (folds := ⟨@r⟩) := by
  rw [quick, searchReduced_eq, formReduced_eq, sieveReduced_eq, solveReduced_eq, angleReduced_eq]
  rfl

/-- The staged Mordell checker specialized to the standard natural-number recursor. -/
def fast := quick (@Nat.rec)

theorem fast_eq : fast = checker := quick_eq _

end OAI.NumberTheory.Beal.Mordell.Check
