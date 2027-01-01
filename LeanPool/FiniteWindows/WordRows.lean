/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Bands

/-!
# Comparing aligned rows at a word boundary

The two overlaps next to row i have lengths Q − t and t at a hit of offset t. An increase on
either side produces a local period.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

/-- The word viewed from a row boundary. -/
def row (X : Int → α) (Q : Int) (i : Nat) := fun j : Int => X (start Q i + j)

/-- Agreement over N rows at a start in the closed interval from zero to Q. -/
def occurs (Q : Int) (N : Nat) (X Y : Int → α) (t : Int) : Prop :=
  0 ≤ t ∧ t ≤ Q ∧ ∀ j, 0 ≤ j → j < start Q N → X j = Y (t + j)

/-- The suffix of U of length s matches the prefix of V of the same length. -/
def matchesAt (Q : Int) (U V : Int → α) (s : Int) : Prop :=
  0 ≤ s ∧ s ≤ Q ∧ ∀ j, 0 ≤ j → j < s → U (Q - s + j) = V j

/-- A matching length at least as large as every other matching length. -/
def longest (Q : Int) (U V : Int → α) (s : Int) : Prop :=
  matchesAt Q U V s ∧ ∀ r, matchesAt Q U V r → r ≤ s

/-- One of the two overlaps adjacent to some row reaches its maximum length. -/
def witness (Q : Int) (N : Nat) (X Y : Int → α) (t : Int) : Prop :=
  ∃ i : Nat, i < N ∧
    (longest Q (row Y Q i) (row X Q i) (Q - t) ∨
     longest Q (row X Q i) (row Y Q (i + 1)) t)

theorem extend_match {Q : Int} {U V : Int → α} {s : Int}
    (ok : matchesAt Q U V s) (miss : ¬longest Q U V s) :
    ∃ p : Int, 0 < p ∧ p ≤ Q - s ∧ ∀ j, 0 ≤ j → j < s + p → U (Q - (s + p) + j) = V j := by
  have longer : ∃ r : Int, matchesAt Q U V r ∧ s < r := by
    apply Classical.byContradiction
    intro bad
    exact miss ⟨ok, fun r h => Int.le_of_not_gt (fun lt => bad ⟨r, h, lt⟩)⟩
  obtain ⟨r, ⟨_, hr, e⟩, lt⟩ := longer
  refine ⟨r - s, by omega, by omega, ?_⟩
  rw [show s + (r - s) = r by omega]
  exact e

theorem one {Q t : Int} {N : Nat} {X Y : Int → α} (pos : 0 < Q)
    (hx : occurs Q N X Y t) (none : ¬witness Q N X Y t) (i : Nat) (hi : i < N) :
    band Y (t + start Q i) (t + start Q (i + 1)) t Q := by
  have lower := start_nonneg pos i
  have upper := start_mono pos (show i + 1 ≤ N from hi)
  rw [next_start] at upper
  obtain ⟨tl, tu, e⟩ := hx
  have first : matchesAt Q (row Y Q i) (row X Q i) (Q - t) := by
    refine ⟨by omega, by omega, ?_⟩
    intro j l r
    unfold row
    rw [e _ (by omega) (by omega)]
    congr 1
    omega
  have second : matchesAt Q (row X Q i) (row Y Q (i + 1)) t := by
    refine ⟨tl, tu, ?_⟩
    intro j l r
    unfold row
    rw [next_start, e _ (by omega) (by omega)]
    congr 1
    omega
  obtain ⟨p, hp, pl, ep⟩ := extend_match first (fun h => none ⟨i, hi, Or.inl h⟩)
  obtain ⟨q, hq, ql, eq⟩ := extend_match second (fun h => none ⟨i, hi, Or.inr h⟩)
  have pl' : p ≤ t := by omega
  rw [next_start, ← Int.add_assoc]
  refine ⟨p, q, hp, pl', hq, ql, ?_⟩
  have shift : t + start Q i + Q = t + start Q i + (Q - t + t) := by omega
  rw [shift]
  apply tile hp hq pl' ql
  · intro z l r
    have w := ep (z + p - (t + start Q i)) (by omega) (by omega)
    unfold row at w
    rw [e _ (by omega) (by omega)] at w
    rw [show t + (start Q i + (z + p - (t + start Q i))) = z + p by omega] at w
    rw [show start Q i + (Q - (Q - t + p) + (z + p - (t + start Q i))) = z by omega] at w
    exact w.symm
  · intro z l r
    have w := eq (z + q - (start Q i + Q)) (by omega) (by omega)
    unfold row at w
    rw [next_start, e _ (by omega) (by omega)] at w
    rw [show t + (start Q i + (Q - (t + q) + (z + q - (start Q i + Q)))) = z by omega,
      show start Q i + Q + (z + q - (start Q i + Q)) = z + q by omega] at w
    exact w.symm

end DiscreteTheory.Rows
