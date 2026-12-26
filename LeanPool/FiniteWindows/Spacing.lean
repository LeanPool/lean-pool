/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.SingleHit
public import Mathlib.Data.Finset.Max

/-!
# The minimum gap between consecutive occurrences

Extract and bound the gaps of a sorted collection of occurrences.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

theorem enumerate_starts (K : Nat) (H : Finset Nat) (size : K ≤ H.card) :
    ∃ a : Nat → Nat, (∀ i, i < K → a i ∈ H) ∧
      ∀ i, i + 1 < K → a i < a (i + 1) := by
  induction K generalizing H with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ K ih =>
    have ne := Finset.card_pos.mp (by omega : 0 < H.card)
    let start := H.min' ne
    have mem : start ∈ H := Finset.min'_mem _ _
    obtain ⟨b, h, l⟩ := ih (H.erase start) (by rw [Finset.card_erase_of_mem mem]; omega)
    let a : Nat → Nat | 0 => start | i + 1 => b i
    refine ⟨a, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact mem
      | succ i => exact (Finset.mem_erase.mp (h i (by omega))).2
    · intro i hi
      cases i with
      | zero =>
        obtain ⟨diff, bb⟩ := Finset.mem_erase.mp (h 0 (by omega))
        exact lt_of_le_of_ne (H.min'_le (b 0) bb) diff.symm
      | succ i => exact l i (by omega)

/-- A strictly increasing list of k + 1 hits with an attained minimum gap. -/
structure Run (X Y : Int → α) (n D k : Nat) where
  /-- Selected starts at indices zero through k. -/
  a : Nat → Nat
  /-- All selected starts lie in the allowed window. -/
  pos : ∀ i, i ≤ k → a i ≤ D
  /-- Each selected start gives a complete occurrence. -/
  hit : ∀ i, i ≤ k → copyAt X Y n (a i)
  /-- Consecutive starts strictly increase. -/
  inc : ∀ i, i < k → a i < a (i + 1)
  /-- A minimum gap. -/
  p : Nat
  /-- Every gap is at least p. -/
  sep : ∀ i, i < k → a i + p ≤ a (i + 1)
  /-- A consecutive pair attains p. -/
  tight : ∃ i, i < k ∧ a i + p = a (i + 1)

variable {X Y : Int → α} {n D k : Nat}

theorem pick_run (pos : 0 < k) (hits : manyCopies X Y n D (k + 1)) :
    Nonempty (Run X Y n D k) := by
  obtain ⟨H, num, h⟩ := hits
  obtain ⟨a, mem, inc⟩ := enumerate_starts (k + 1) H num
  have e : ∃ p, ∃ i, i < k ∧ a i + p = a (i + 1) :=
    ⟨a (0 + 1) - a 0, 0, pos, by have := inc 0 (by omega); omega⟩
  classical
  refine ⟨⟨a, fun i l => (h _ (mem i (by omega))).1, fun i l =>
    (h _ (mem i (by omega))).2, fun i l => inc i (by omega), Nat.find e, ?_, Nat.find_spec e⟩⟩
  intro i lt
  have := inc i (by omega)
  have z := Nat.find_min' e (m := a (i + 1) - a i) ⟨i, lt, by omega⟩
  omega

namespace Run

variable (r : Run X Y n D k)

theorem positive : 0 < r.p := by
  obtain ⟨i, l, eq⟩ := r.tight
  have := r.inc i l
  omega

theorem jump (c : Nat) (bound : c ≤ r.p) (i j : Nat) (le : i ≤ j) (top : j ≤ k) :
    r.a i + c * (j - i) ≤ r.a j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j + 1
    · simp [e]
    have := ih (by omega) (by omega)
    have := r.sep j (by omega)
    rw [show j + 1 - i = (j - i) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega

theorem span (i j : Nat) (le : i ≤ j) (hi : j ≤ k) :
    r.a j + i + k ≤ D + j + r.a i := by
  have a := r.jump 1 r.positive 0 i (by omega) (by omega)
  have b := r.jump 1 r.positive j k hi (by omega)
  have := r.pos k (by omega)
  simp only [Nat.one_mul] at a b
  omega

theorem fit (h : 2 ≤ k) (i : Nat) (lt : i < k) :
    r.a (i + 1) - r.a i + r.p ≤ (D - k) + 2 := by
  have inc := r.inc i lt
  by_cases z : i = 0
  · subst i
    have := r.span 0 (0 + 1 + 1) (by omega) h
    have := r.sep (0 + 1) (by omega)
    omega
  have := r.span (i - 1) (i + 1) (by omega) (by omega)
  have g := r.sep (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at g
  omega

end Run
end DiscreteTheory.Rows
