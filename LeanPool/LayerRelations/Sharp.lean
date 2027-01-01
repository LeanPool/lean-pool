/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Onset
public import Mathlib.Data.Fintype.Basic

/-!
# A path attaining the onset bound

Adjacent states form the edges of a chain. Resetting on zero and exchanging the last two states
on one gives a sharp example at every size from three on.
-/

@[expose] public section

namespace LengthRows.Path

/-- A chain of k+3 states. The letter false resets the machine. At the
    upper end true exchanges the final two states. -/
abbrev V (k : ℕ) := Fin (k + 3)

/-- Indices of the adjacent pairs along the chain. -/
abbrev I (k : ℕ) := Fin (k + 2)

variable {k : ℕ}

/-- Reset on false, or advance and exchange the final two states on true. -/
def step (x : V k) (a : Bool) : V k :=
  if a then ⟨if x.val < k + 2 then x.val + 1 else k + 1, by split <;> omega⟩ else 0

/-- The last state alone has output true. -/
def bit (x : V k) := decide (x.val = k + 2)

/-- Lower endpoint of an adjacent pair. -/
def left (i : I k) : V k := ⟨i.val, by omega⟩

/-- Upper endpoint of an adjacent pair. -/
def right (i : I k) : V k := ⟨i.val + 1, by omega⟩

/-- The true letter tracks all adjacent pairs. -/
def sel (_ : I k) : Bool := true

/-- Advance to the next pair, fixing the last pair. -/
def move (i : I k) : I k := ⟨min (i.val + 1) (k + 1), by omega⟩

theorem act (k : ℕ) : Follows (step (k := k)) left right sel move := by
  intro i
  have : i.val < k + 2 := i.isLt
  refine ⟨fun eq => ?_, ?_, ?_⟩
  · have h := congrArg Fin.val eq
    simp [left, right] at h
  · by_cases h : i.val + 1 < k + 2
    · left
      constructor <;> apply Fin.ext <;> simp [step, left, right, move, sel, this, h] <;> omega
    · right
      constructor <;> apply Fin.ext <;> simp [step, left, right, move, sel, this, h] <;> omega
  · intro a ha
    cases a
    · rfl
    · exact (ha rfl).elim

theorem spans (k : ℕ) : Spans (left (k := k)) right := by
  intro c h
  have hc (n : ℕ) (hn : n < k + 3) : c ⟨n, hn⟩ = c 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (h ⟨n, by omega⟩).symm.trans (ih (by omega))
  exact fun x y => (hc _ x.isLt).trans (hc _ y.isLt).symm

theorem at_time (i : I k) (n : ℕ) :
    (hop move n i).val = min (i.val + n) (k + 1) := by
  induction n generalizing i with
  | zero =>
    simp only [hop, Nat.add_zero]
    omega
  | succ n ih =>
    rw [hop, ih]
    simp only [move]
    omega

theorem edge_quiet (i : I k) (n : ℕ) :
    Calm bit left right (hop move n i) ↔ i.val + n < k + 1 := by
  simp [Calm, bit, left, right, at_time]
  omega

theorem exact_threshold (k n : ℕ) (d : ℕ) (hd : 0 < d) :
    (∀ x y : V k, Same step bit n x y ↔ Same step bit (n + d) x y) ↔ k + 1 ≤ n := by
  constructor
  · intro h
    by_contra lt
    let i : I k := ⟨k - n, by omega⟩
    have he := h (left i) (right i)
    rw [on_edge (act k), on_edge (act k), edge_quiet, edge_quiet] at he
    simp only [i] at he
    omega
  · intro hn x y
    apply same_later (act k) (spans k) (fun _ _ _ => rfl)
    intro e
    rw [edge_quiet, edge_quiet]
    omega

theorem climb (x : V k) (n : ℕ) (hn : x.val + n ≤ k + 2) :
    ((List.replicate n true).foldl step x).val = x.val + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append]
    have prev := ih (by omega)
    simp [step, prev, show x.val + n < k + 2 by omega, Nat.add_assoc]

theorem reach (x : V k) : ∃ w, List.foldl step (0 : V k) w = x := by
  refine ⟨List.replicate x.val true, Fin.ext ?_⟩
  rw [climb] <;> simp
  omega

theorem separate_lt {x y : V k} (h : x.val < y.val) :
    ∃ w, eval step bit x w ≠ eval step bit y w := by
  have b : y.val < k + 3 := y.isLt
  refine ⟨List.replicate (k + 2 - y.val) true, ?_⟩
  have eq : x.val + (k + 2 - y.val) ≠ k + 2 := by omega
  simp only [eval, bit, climb x (k + 2 - y.val) (by omega), climb y (k + 2 - y.val) (by omega)]
  simp [eq, show y.val + (k + 2 - y.val) = k + 2 by omega]

theorem minimal (x y : V k) (ne : x ≠ y) : ∃ w, eval step bit x w ≠ eval step bit y w := by
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun e => ne (Fin.ext e)) with h | h
  · exact separate_lt h
  · obtain ⟨w, hw⟩ := separate_lt h
    exact ⟨w, Ne.symm hw⟩

end LengthRows.Path
