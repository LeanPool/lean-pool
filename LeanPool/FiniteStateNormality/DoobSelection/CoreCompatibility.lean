/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.StreamExistence
public import LeanPool.FiniteStateNormality.DoobSelection.StreamExistence

/-!
# Compatibility with the accepted Agafonov selector

This lightweight adapter imports the production non-module semantics without
changing them. The measure proof lives in the isolated `DoobSelection` library.
The two models have definitionally identical state fields and the equivalences
below are proved from their literal finite-word operations.
-/

@[expose] public section


namespace Agafonov.Selector
variable {α : Type u} {Q : Type v}

/-- Same state transition and pre-read retain predicate in the isolated library. -/
def toDoobSelection (M : Selector α Q) : DoobSelection.Selector α Q where
  step := M.step
  keep := M.keep
  start := M.start

@[simp] theorem toDoobSelection_run (M : Selector α Q) (q : Q) (w : List α) :
    M.toDoobSelection.run q w = M.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

@[simp] theorem toDoobSelection_select (M : Selector α Q) (q : Q) (w : List α) :
    M.toDoobSelection.select q w = M.select q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    cases hq : M.keep q <;>
      simp [DoobSelection.Selector.select, select, toDoobSelection, hq]
    all_goals exact ih (M.step q a)

@[simp] theorem toDoobSelection_produces_iff (M : Selector α Q) (x y : Nat → α) :
    M.toDoobSelection.Produces x y ↔ M.Produces x y := by
  simp only [DoobSelection.Selector.Produces, Produces, toDoobSelection_select]
  rfl

@[simp] theorem toDoobSelection_infiniteOutput_iff (M : Selector α Q) (x : Nat → α) :
    M.toDoobSelection.InfiniteOutput x ↔ M.InfiniteOutput x := by
  simp only [DoobSelection.Selector.InfiniteOutput, InfiniteOutput, toDoobSelection_select]
  rfl

end Agafonov.Selector
