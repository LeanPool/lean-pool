/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Selector.SheetDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Matrix.End

/-!
Selectors and stacks, core constructions. See `OAI.NumberTheory.BSD.RADCOM.Selector.Stack`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} {X : C.Ob} {α ι : Type*} [Finite ι]

namespace Selector

variable (R : Type*) [Ring R]

open scoped Classical in
/-- Point selector. -/
def atPoint (a : α) : Selector R α where
  event s := if a ∈ s then 1 else 0
  event_univ := by simp
  event_compl s := by by_cases h : a ∈ s <;> simp [h]
  event_inter s t := by by_cases h : a ∈ s <;> simp [h]

open scoped Classical in
theorem atPoint_event (a : α) (s : Set α) [Decidable (a ∈ s)] :
    atPoint R a s = if a ∈ s then 1 else 0 := by
  by_cases h : a ∈ s <;> simp [atPoint,h]

end Selector

namespace Sheet.Stack
variable (s : C.Stack ι)

open scoped Classical in
/-- Selector on total by direct sum. -/
def diagSelector (P : ∀ i, Selector (s.part i).End α) : Selector s.total.End α where
  event e := s.diagEnd fun i => P i e
  event_univ := by simp only [Selector.event_univ]; exact map_one _
  event_compl e := by
    rw [← map_one s.diagEnd, ← map_sub]
    exact congrArg s.diagEnd (funext fun i => (P i).event_compl e)
  event_inter e e' := by
    rw [← map_mul]
    exact congrArg s.diagEnd (funext fun i => (P i).event_inter e e')

open scoped Classical in
/-- Selector defined by parts (set-event projects to corresponding direct sum). -/
def selector : Selector s.total.End ι :=
  s.diagSelector fun i => .atPoint _ i

end Sheet.Stack

open scoped Classical in
/-- Selector on columns, acting entrywise. -/
def Selector.cols (P : Selector X.End α) (ι : Type*) [Finite ι] :
    Selector (X.cols ι).End α :=
  P.post (X.endCols ι)

end OAI.NumberTheory.BSD.RADCOM
