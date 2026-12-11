/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call35ColoredWick

/-! The repeated first-occurrence engine folds exactly to a weighted
partner-choice state machine. Equal labels do not discard multiplicities. -/

@[expose] public section
namespace C173.Call41

open Call35 (Atom Row coloredRows pairChoices)

/-- Add one occurrence of a choice to a compressed choice table. -/
def addChoice [DecidableEq A] (x : A) : List (A × Nat) → List (A × Nat)
  | [] => [(x,1)]
  | a :: as => if x = a.1 then (a.1,a.2+1) :: as else a :: addChoice x as

/-- Keep a multiplicity for every identical (partner, remaining list)
alternative from the literal occurrence deletion. -/
def tallyChoices [DecidableEq A] (xs : List A) : List (A × Nat) :=
  xs.foldr addChoice []

private theorem weighted_addChoice [DecidableEq A] (x : A) (v : A → Nat)
    (as : List (A × Nat)) :
    ((addChoice x as).map (fun q ↦ q.2 * v q.1)).sum =
      v x + (as.map (fun q ↦ q.2 * v q.1)).sum := by
  induction as with
  | nil => simp [addChoice]
  | cons a as ih =>
    by_cases h : x = a.1
    · rw [addChoice, ite_eq_left h, h]
      simp only [List.map_cons, List.sum_cons, Nat.succ_mul]
      omega
    · simp only [addChoice, ite_eq_right h, List.map_cons, List.sum_cons, ih]
      omega

/-- Turning identical partner/rest alternatives into multiplicities does
not change the weighted count, for any evaluator on the actual alternatives. -/
theorem tallyChoices_sum [DecidableEq A] (xs : List A) (v : A → Nat) :
    ((tallyChoices xs).map (fun q ↦ q.2 * v q.1)).sum = (xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tallyChoices, List.foldr_cons, weighted_addChoice]
    change _ + ((tallyChoices xs).map (fun q ↦ q.2 * v q.1)).sum = _
    rw [ih, List.map_cons, List.sum_cons]

/-- Run a deterministic finite-state row test, rejecting a failing step. -/
def rowAccepted (step : S → Atom L → Option S) (accept : S → Bool) :
    S → Row L → Bool
  | s, [] => accept s
  | s, a :: as =>
    match step s a with
    | none => false
    | some t => rowAccepted step accept t as

/-- Exact compressed counterpart of coloredRows. States only keep the
information needed by the test; repeated alternatives have integer weight. -/
def countRows [DecidableEq L] (step : S → Atom L → Option S) (accept : S → Bool) :
    Nat → List L → S → Nat
  | _, [], s => if accept s then 1 else 0
  | 0, _ :: _, _ => 0
  | n+1, a :: as, s =>
    let run := fun atom rest ↦
      match step s atom with
      | none => 0
      | some t => countRows step accept n rest t
    run (.mean a) as +
      ((tallyChoices (Call17.chooseOne as)).map fun q ↦
        let j := q.1.1
        let rest := q.1.2
        q.2 * (run (.pair .identity a j) rest + run (.pair .adjacency a j) rest +
          run (.pair .free a j) rest)).sum

private theorem count_cons (step : S → Atom L → Option S) (accept : S → Bool)
    (s : S) (a : Atom L) (rs : List (Row L)) :
    rs.countP (fun r ↦ rowAccepted step accept s (a :: r)) =
      match step s a with
      | none => 0
      | some t => rs.countP (rowAccepted step accept t) := by
  cases h : step s a with
  | some t => simp only [rowAccepted, h]
  | none => simp [rowAccepted, h]

private theorem sum_three_map (f g h : A → Nat) (xs : List A) :
    (xs.map (fun x ↦ f x + g x + h x)).sum =
      (xs.map f).sum + (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem count_as_sum (xs : List A) (p : A → Bool) :
    xs.countP p = (xs.map fun x ↦ if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem countPairChoices (step : S → Atom L → Option S)
    (accept : S → Bool) (s : S) (i j : L) (rs : List (Row L)) :
    (rs.flatMap (pairChoices i j)).countP (rowAccepted step accept s) =
      rs.countP (fun r ↦ rowAccepted step accept s (.pair .identity i j :: r)) +
      rs.countP (fun r ↦ rowAccepted step accept s (.pair .adjacency i j :: r)) +
      rs.countP (fun r ↦ rowAccepted step accept s (.pair .free i j :: r)) := by
  rw [List.countP_flatMap]
  simp only [Function.comp_def, pairChoices, List.countP_cons, List.countP_nil]
  rw [count_as_sum rs (fun r ↦ rowAccepted step accept s (.pair .identity i j :: r)),
    count_as_sum rs (fun r ↦ rowAccepted step accept s (.pair .adjacency i j :: r)),
    count_as_sum rs (fun r ↦ rowAccepted step accept s (.pair .free i j :: r)),
    ← sum_three_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  omega

/-- Kernel-checked equivalence to counting the literal expanded Wick rows.
This works for each possible state machine and original list, without
requiring sorted centers or distinct occurrence labels. -/
theorem countRows_exact [DecidableEq L] (step : S → Atom L → Option S)
    (accept : S → Bool) (fuel : Nat) (xs : List L) (s : S) :
    countRows step accept fuel xs s =
      (coloredRows fuel xs).countP (rowAccepted step accept s) := by
  induction fuel generalizing xs s with
  | zero =>
    cases xs with
    | nil =>
      cases h : accept s <;> simp [countRows, coloredRows, rowAccepted, h]
    | cons a as => rfl
  | succ n ih =>
    cases xs with
    | nil =>
      cases h : accept s <;> simp [countRows, coloredRows, rowAccepted, h]
    | cons a as =>
      rw [countRows, coloredRows, List.countP_append, List.countP_map, List.countP_flatMap]
      simp only [Function.comp_def]
      let run := fun (atom : Atom L) rest ↦
        match step s atom with
        | none => 0
        | some t => countRows step accept n rest t
      let f := fun p : L × List L ↦ run (.pair .identity a p.1) p.2 +
        run (.pair .adjacency a p.1) p.2 + run (.pair .free a p.1) p.2
      change run (.mean a) as +
        ((tallyChoices (Call17.chooseOne as)).map (fun q ↦ q.2 * f q.1)).sum = _
      rw [tallyChoices_sum _ f, count_cons]
      dsimp only [run, f]
      congr 1
      · cases step s (.mean a) <;> simp only [ih]
      · apply congrArg List.sum
        apply List.map_congr_left
        intro p _
        rw [countPairChoices, count_cons, count_cons, count_cons]
        cases step s (.pair .identity a p.1) <;>
          cases step s (.pair .adjacency a p.1) <;>
          cases step s (.pair .free a p.1) <;>
          simp only [ih]

end C173.Call41
