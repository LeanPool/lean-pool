/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import LeanPool.TribonacciWindows.Shift33
public import LeanPool.TribonacciWindows.Shift34
public import LeanPool.TribonacciWindows.Shift43
public import LeanPool.TribonacciWindows.Shift45
public import LeanPool.TribonacciWindows.Shift80
public import LeanPool.TribonacciWindows.Shift82

/-!
# Counting states with a separate rejection output

The input and the shift are unchanged. A total Moore machine must give a fourth
output on every illegal word. Its state type can be any finite type. We do not
require all states to be reachable or a unique state to produce the fourth output.

This file adapts the two results in TotalShift.lean from
Ranbaixin/tribonacci-shift-complexity at cd35e011e9111c0fe92b7388516ea86f775967c8.
The convention is discussed in Section 2 of Zixuan He's WRS-P006010-v1.
-/

@[expose] public section
namespace Tribonacci

/-- A Moore machine with an output on every state, using `none` for rejection. -/
structure Complete (S : Type) where
  /-- Initial state. -/
  start : S
  /-- Total transition for each digit. -/
  step : S → Bool → S
  /-- A letter or the distinguished rejection value. -/
  output : S → Option Letter

/-- Process a word most significant digit first. -/
def Complete.read {S : Type} (m : Complete S) (w : List Bool) : Option Letter :=
  m.output (w.foldl m.step m.start)

/-- An attained minimum among all correct finite total machines. -/
def ExactTotal (s n : Nat) : Prop :=
  (∃ (S : Type) (_ : Fintype S) (m : Complete S), Fintype.card S = n ∧
    ∀ w, m.read w = shiftedBy s w) ∧
  (∀ (S : Type) [Fintype S] (m : Complete S), (∀ w, m.read w = shiftedBy s w) →
    n ≤ Fintype.card S)

private theorem snoc {n} (m : Machine n) (q : Option (Fin n)) (u : List Bool) (b : Bool) :
    run m q (u ++ [b]) = (run m q u).bind (fun i => m.step i b) := by
  induction u generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- A rejecting sink suffices. Conversely, retain all states with letter outputs.
A reached rejecting state cannot return to an accepting state because runs of the
partial witness stay undefined. The input 111 reaches at least one rejected state. -/
theorem Exact.complete {s n} (h : Exact s n) : ExactTotal s (n + 1) := by
  classical
  obtain ⟨⟨p, hp⟩, lower⟩ := h
  constructor
  · let t : Complete (Option (Fin n)) :=
      ⟨some p.start, fun q b => q.bind (fun i => p.step i b), fun q => q.map p.output⟩
    refine ⟨_, inferInstance, t, by simp, ?_⟩
    intro w
    have eq (q : Option (Fin n)) : w.foldl t.step q = run p q w := by
      induction w generalizing q with
      | nil => rfl
      | cons x xs ih => exact ih _
    rw [← hp, Complete.read, eq]
    rfl
  · intro S _ t ht
    let V := {q : S // t.output q ≠ none}
    let e := Fintype.equivFin V
    let code (q : S) : Option (Fin (Fintype.card V)) :=
      if hq : t.output q ≠ none then some (e ⟨q, hq⟩) else none
    have live : t.output t.start ≠ none := by
      change t.read [] ≠ none
      rw [ht, ← hp]
      simp [observe, run]
    let m : Machine (Fintype.card V) :=
      ⟨e ⟨t.start, live⟩, fun i b => code (t.step (e.symm i).val b),
       fun i => ((t.output (e.symm i).val).getD Letter.a)⟩
    have dead (u : List Bool) (b : Bool) (hu : t.read u = none) : t.read (u ++ [b]) = none := by
      rw [ht, ← hp, observe] at hu ⊢
      rw [snoc]
      cases eq : run p (some p.start) u with
      | none => rfl
      | some i => simp [eq] at hu
    have sim (w : List Bool) : run m (some m.start) w = code (w.foldl t.step t.start) := by
      induction w using List.reverseRecOn with
      | nil => simp [run, code, live, m]
      | append_singleton u b ih =>
        rw [snoc, ih, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hu : t.output (u.foldl t.step t.start) = none
        · have hd := dead u b hu
          simp only [Complete.read, List.foldl_append, List.foldl_cons, List.foldl_nil] at hd
          simp [code, hu, hd]
        · simp [code, hu, m]
    have corr : ∀ w, observe m w = shiftedBy s w := by
      intro w
      rw [← ht, observe, sim, Complete.read]
      cases eq : t.output (w.foldl t.step t.start) <;> simp [code, eq, m]
    have lt : Fintype.card V < Fintype.card S := by
      apply Fintype.card_lt_of_injective_not_surjective (fun v : V => v.val) Subtype.val_injective
      intro sur
      obtain ⟨v, hv⟩ := sur ([true, true, true].foldl t.step t.start)
      apply v.property
      change v.val = _ at hv
      rw [hv]
      exact (ht [true, true, true]).trans (by rfl)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (lower _ m corr) lt)

/-- Complete state counts for the same six shifts, including rejection. -/
theorem six_total :
    ExactTotal 33 38 ∧ ExactTotal 34 45 ∧ ExactTotal 43 56 ∧
    ExactTotal 45 56 ∧ ExactTotal 80 79 ∧ ExactTotal 82 61 :=
  ⟨Shift33.exact_count.complete, Shift34.exact_count.complete, Shift43.exact_count.complete,
    Shift45.exact_count.complete, Shift80.exact_count.complete, Shift82.exact_count.complete⟩

end Tribonacci
