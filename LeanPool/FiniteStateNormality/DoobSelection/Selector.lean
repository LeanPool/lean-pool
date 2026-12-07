/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

/-
Finite-word semantics of oblivious selection.
Selection is decided from the state BEFORE the current symbol is read.
The state type remains generic here; the public target uses `Fin q`.
-/

/-!
# Selector
-/

@[expose] public section
namespace DoobSelection

/-- Non-anticipating selector that decides whether to keep the next symbol from its current
state.
-/
structure Selector (α : Type u) (Q : Type v) where
  /-- State transition after the current symbol has been read. -/
  step : Q → α → Q
  /-- Whether to retain the next symbol based on the pre-read state. -/
  keep : Q → Bool
  /-- Initial selector state before any letter is read. -/
  start : Q

namespace Selector
variable {α : Type u} {Q : Type v} {R : Type w}

/-- State reached by processing a finite input word. -/
def run (M : Selector α Q) (q : Q) : List α → Q
  | [] => q
  | a :: u => M.run (M.step q a) u

/-- Subword retained by applying the pre-read predicate at successive states. -/
def select (M : Selector α Q) (q : Q) : List α → List α
  | [] => []
  | a :: u => if M.keep q then a :: M.select (M.step q a) u
             else M.select (M.step q a) u

@[simp] theorem run_nil (M : Selector α Q) (q : Q) : M.run q [] = q := rfl
@[simp] theorem select_nil (M : Selector α Q) (q : Q) : M.select q [] = [] := rfl

@[simp] theorem run_append (M : Selector α Q) (q : Q) (u v : List α) :
    M.run q (u ++ v) = M.run (M.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

@[simp] theorem select_append (M : Selector α Q) (q : Q) (u v : List α) :
    M.select q (u ++ v) = M.select q u ++ M.select (M.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases h : M.keep q <;> simp [select, run, h, ih]

/-- The output has no more symbols than the input. -/
theorem select_length_le (M : Selector α Q) (q : Q) (u : List α) :
    (M.select q u).length ≤ u.length := by
  induction u generalizing q with
  | nil => exact Nat.le_refl 0
  | cons a u ih =>
    cases h : M.keep q
    · simp only [select, h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.le_trans (ih (M.step q a)) (Nat.le_succ _)
    · simpa only [select, h, ↓reduceIte, List.length_cons] using
        Nat.succ_le_succ (ih (M.step q a))

/-- This is literal subsequence selection, not arbitrary transduction. -/
theorem select_sublist (M : Selector α Q) (q : Q) (u : List α) :
    List.Sublist (M.select q u) u := by
  induction u generalizing q with
  | nil => exact List.Sublist.refl []
  | cons a u ih =>
    cases h : M.keep q
    · simp only [select, h, Bool.false_eq_true, ↓reduceIte]
      exact List.Sublist.cons a (ih (M.step q a))
    · simp only [select, h, ↓reduceIte]
      exact List.Sublist.cons_cons a (ih (M.step q a))

/-- Pipeline: the second machine advances exactly when the first emits. -/
def comp (M : Selector α Q) (N : Selector α R) : Selector α (Q × R) where
  step qr a := (M.step qr.1 a, if M.keep qr.1 then N.step qr.2 a else qr.2)
  keep qr := M.keep qr.1 && N.keep qr.2
  start := (M.start, N.start)

/-- Both components of the composite state have the intended meaning. -/
theorem run_comp (M : Selector α Q) (N : Selector α R)
    (q : Q) (r : R) (u : List α) :
    (M.comp N).run (q, r) u = (M.run q u, N.run r (M.select q u)) := by
  induction u generalizing q r with
  | nil => rfl
  | cons a u ih =>
    cases h : M.keep q <;> simp [run, select, comp, h]
    all_goals exact ih _ _

/-- Exact finite-word composition law used in the collective argument. -/
theorem select_comp (M : Selector α Q) (N : Selector α R)
    (q : Q) (r : R) (u : List α) :
    (M.comp N).select (q, r) u = N.select r (M.select q u) := by
  induction u generalizing q r with
  | nil => rfl
  | cons a u ih =>
    cases h : M.keep q <;> cases h' : N.keep r <;>
      simp [select, comp, h, h']
    all_goals first | exact ih _ _ | exact congrArg (List.cons a) (ih _ _)

/-- Selecting every symbol is a one-state machine. -/
def all (α : Type u) : Selector α Unit where
  step _ _ := ()
  keep _ := true
  start := ()

@[simp] theorem select_all (u : List α) : (all α).select () u = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simpa [select, all] using congrArg (List.cons a) ih

/-- Selecting no symbol is permitted and produces a finite output. -/
def none (α : Type u) : Selector α Unit where
  step _ _ := ()
  keep _ := false
  start := ()

@[simp] theorem select_none (u : List α) : (none α).select () u = [] := by
  induction u with
  | nil => rfl
  | cons a u ih => simpa [select, none] using ih

end Selector
end DoobSelection
