/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.Onset

/-!
# A binary machine with least positive period 120

The sixteen edges form cycles of lengths 3, 5 and 8. Access words witness reachability from
state 11, and nine test words distinguish all the states.
-/

@[expose] public section

namespace LengthRows.Fourteen

/-- The fourteen states of the example. -/
abbrev V := Fin 14

/-- Indices for the sixteen pairs of states in the witness. -/
abbrev I := Fin 16

/-- Transitions for each of the two input letters. -/
def step (i : V) (a : Bool) : V :=
  if a then ([1, 2, 0, 2, 2, 2, 1, 3, 4, 5, 3, 12, 13, 6] : List V).get ⟨i.val, i.isLt⟩
  else ([7, 7, 7, 8, 9, 6, 10, 10, 10, 10, 11, 11, 8, 7] : List V).get ⟨i.val, i.isLt⟩

/-- The output is true exactly at states 0 and 4. -/
def bit (i : V) := decide (i.val = 0 ∨ i.val = 4)

/-- First endpoint of each witness pair. -/
def left (i : I) :=
  ([0, 1, 2, 6, 10, 11, 12, 13, 1, 7, 3, 8, 4, 9, 5, 6] : List V).get ⟨i.val, i.isLt⟩

/-- Second endpoint of each witness pair. -/
def right (i : I) :=
  ([1, 2, 0, 0, 7, 10, 3, 2, 3, 8, 4, 9, 5, 6, 1, 7] : List V).get ⟨i.val, i.isLt⟩

/-- Letter carrying a pair to its successor up to reversal. -/
def sel (i : I) :=
  ([true, true, true, false, false, true, true, true,
    false, true, false, true, false, true, false, true] : List Bool).get ⟨i.val, i.isLt⟩

/-- Successor on the three cycles of lengths 3, 5 and 8. -/
def move (i : I) :=
  ([1, 2, 0, 4, 5, 6, 7, 3, 9, 10, 11, 12, 13, 14, 15, 8] : List I).get ⟨i.val, i.isLt⟩

theorem act : Follows step left right sel move := by
  unfold Follows
  decide +kernel

theorem spans : Spans left right := by
  intro c h
  have h0 : c (0 : V) = c 0 := rfl
  have h1 : c (1 : V) = c 0 := Eq.trans (h 0).symm h0
  have h2 : c (2 : V) = c 0 := Eq.trans (h 1).symm h1
  have h6 : c (6 : V) = c 0 := Eq.trans (h 3) h0
  have h13 : c (13 : V) = c 0 := Eq.trans (h 7) h2
  have h3 : c (3 : V) = c 0 := Eq.trans (h 8).symm h1
  have h4 : c (4 : V) = c 0 := Eq.trans (h 10).symm h3
  have h5 : c (5 : V) = c 0 := Eq.trans (h 12).symm h4
  have h9 : c (9 : V) = c 0 := Eq.trans (h 13) h6
  have h7 : c (7 : V) = c 0 := Eq.trans (h 15).symm h6
  have h10 : c (10 : V) = c 0 := Eq.trans (h 4) h7
  have h11 : c (11 : V) = c 0 := Eq.trans (h 5) h10
  have h12 : c (12 : V) = c 0 := Eq.trans (h 6) h3
  have h8 : c (8 : V) = c 0 := Eq.trans (h 9).symm h7
  have all : ∀ x : V, c x = c 0 := by
    simp only [V, Fin.forall_fin_succ]
    exact ⟨trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun i => Fin.elim0 i⟩
  exact fun x y => (all x).trans (all y).symm

private theorem multiple (e : I) (p : ℕ) (he : hop move p e = e) (n : ℕ) :
    hop move (n * p) e = e := by
  induction n with
  | zero => simp [hop]
  | succ n ih => rw [Nat.succ_mul, hop_add, ih, he]

/-- Each of the three displayed cycles closes after 120 steps. -/
theorem returns : ∀ e, hop move 120 e = e := by
  have lengths : ∀ e, hop move 3 e = e ∨ hop move 5 e = e ∨ hop move 8 e = e := by
    decide +kernel
  intro e
  rcases lengths e with h | h | h
  · exact multiple e 3 h 40
  · exact multiple e 5 h 24
  · exact multiple e 8 h 15

private theorem reduce_hop (e : I) (p : ℕ) (he : hop move p e = e) (n : ℕ) :
    hop move n e = hop move (n % p) e := by
  have decomp : n / p * p + n % p = n := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div n p
  calc
    hop move n e = hop move (n / p * p + n % p) e :=
      congrArg (fun k => hop move k e) decomp.symm
    _ = hop move (n % p) e := by rw [hop_add, multiple e p he]

/-- Edges 1 and 3 distinguish offsets on the two shorter cycles.
Edges 10 and 12 together distinguish all offsets on the eight-cycle. -/
theorem short : ∀ d : Fin 120,
    (∀ e, Calm bit left right e ↔ Calm bit left right (hop move d.val e)) → d.val = 0 := by
  intro d h
  have atEdge (e : I) (p : ℕ) (he : hop move p e = e) :
      Calm bit left right e ↔ Calm bit left right (hop move (d.val % p) e) := by
    rw [← reduce_hop e p he d.val]
    exact h e
  have three : ∀ i : Fin 3,
      (Calm bit left right 1 ↔ Calm bit left right (hop move i.val 1)) → i.val = 0 := by
    unfold Calm
    decide +kernel
  have five : ∀ i : Fin 5,
      (Calm bit left right 3 ↔ Calm bit left right (hop move i.val 3)) → i.val = 0 := by
    unfold Calm
    decide +kernel
  have eight : ∀ i : Fin 8,
      (Calm bit left right 10 ↔ Calm bit left right (hop move i.val 10)) →
      (Calm bit left right 12 ↔ Calm bit left right (hop move i.val 12)) → i.val = 0 := by
    unfold Calm
    decide +kernel
  have joint : ∀ i : Fin 120, i.val % 3 = 0 → i.val % 5 = 0 → i.val % 8 = 0 →
      i.val = 0 := by
    decide +kernel
  exact joint d
    (three ⟨d.val % 3, by omega⟩ (atEdge 1 3 (by decide +kernel)))
    (five ⟨d.val % 5, by omega⟩ (atEdge 3 5 (by decide +kernel)))
    (eight ⟨d.val % 8, by omega⟩ (atEdge 10 8 (by decide +kernel))
      (atEdge 12 8 (by decide +kernel)))

theorem exact_period (d : ℕ) : Period step bit d ↔ 120 ∣ d := by
  rw [period_iff act spans (by decide : 0 < 120) returns]
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    apply short ⟨d % 120, by omega⟩
    intro e
    have red : hop move d e = hop move (d % 120) e := by
      have u := Nat.mod_add_div d 120
      rw [Nat.mul_comm] at u
      conv => lhs; rw [← u, hop_add, hop_mul returns]
    exact red ▸ h e
  · rintro ⟨m, rfl⟩ e
    rw [Nat.mul_comm, hop_mul returns]

/-- Words reaching each state from the initial state 11. -/
def access (i : V) : List Bool :=
  ([[true, false, true, true, true],
    [true, true, true, true],
    [true, false, true, true],
    [true, false, false, true],
    [true, false, true],
    [true, false, true, false, true],
    [true, true, true],
    [true, true, false],
    [true, false],
    [true, false, true, false],
    [true, false, false],
    [true, true, true, false, false],
    [true],
    [true, true]] : List (List Bool)).get ⟨i.val, i.isLt⟩

theorem reached : ∀ i, (access i).foldl step 11 = i := by
  decide +kernel

/-- Words distinguishing the fourteen states by their output profiles. -/
def columns : List (List Bool) :=
  [[],
    [true],
    [false, true],
    [true, true],
    [true, false, true],
    [true, true, true],
    [false, true, false, true],
    [false, true, true, true],
    [true, false, true, false, true]]

/-- Responses to the nine words above, computed from the transition table.
The next two checks validate the entries and their pairwise distinction. -/
def response (x : V) : List Bool :=
  ([[true, false, false, false, false, true, true, true, true],
    [false, false, false, true, false, false, true, true, true],
    [false, true, false, false, false, false, true, true, true],
    [false, false, true, true, false, false, false, true, true],
    [true, false, false, true, false, false, false, true, true],
    [false, false, false, true, false, false, false, true, true],
    [false, false, false, false, false, true, true, true, true],
    [false, false, false, false, true, true, true, true, false],
    [false, true, false, false, false, true, true, true, false],
    [false, false, false, false, false, true, true, true, false],
    [false, false, false, false, true, true, true, false, false],
    [false, false, false, false, true, false, true, false, false],
    [false, false, true, false, false, false, false, true, true],
    [false, false, false, false, false, false, true, true, true]] : List (List Bool)).get
    ⟨x.val, x.isLt⟩

private theorem response_eq : ∀ x : V, columns.map (eval step bit x) = response x := by
  decide +kernel

private theorem response_injective : ∀ x y : V, response x = response y → x = y := by
  decide +kernel

theorem separated : ∀ x y, columns.map (eval step bit x) =
    columns.map (eval step bit y) → x = y := by
  intro x y eq
  rw [response_eq x, response_eq y] at eq
  exact response_injective x y eq

theorem minimal (x y : V) (ne : x ≠ y) : ∃ w, eval step bit x w ≠ eval step bit y w := by
  by_contra h
  apply ne
  apply separated
  have eq : eval step bit x = eval step bit y :=
    funext fun w => by_contradiction fun no => h ⟨w, no⟩
  rw [eq]

end LengthRows.Fourteen
