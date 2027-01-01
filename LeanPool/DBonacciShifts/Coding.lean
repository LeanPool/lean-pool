/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Triple

/-!
# Numbering the states for shifts one and two

At phase zero the index stores the next letter. For shift two it also stores
the third letter at phase one. In higher phases the phase alone suffices.
-/

@[expose] public section

namespace Multinacci.Dyadic

variable {d : ℕ}

/-- The number of states allocated to the selected shift. -/
def capacity (d : ℕ) (two : Bool) := d + (d - 1) * (if two then 2 else 1)

/-- The shift selected by the Boolean flag. -/
def offset (two : Bool) := if two then 2 else 1

/-- Number the window by phase, retaining only the letters needed for updates. -/
def number (d : ℕ) (two : Bool) (a b c : ℕ) : ℕ :=
  if a = 0 then b else
    if two then if a = 1 then d + c else d + d + (a - 2)
    else d + (a - 1)

/-- Turn raw coordinates into an index. The modulus has no effect on valid windows. -/
def index (hd : 2 ≤ d) (two : Bool) (a b c : ℕ) : Fin (capacity d two) :=
  ⟨number d two a b c % capacity d two, Nat.mod_lt _ (by unfold capacity; omega)⟩

/-- Index of a window satisfying the adjacency and alphabet restrictions. -/
def encode (hd : 2 ≤ d) (two : Bool) (v : View d) : Fin (capacity d two) :=
  index hd two v.a v.b v.c

variable (hd : 2 ≤ d) (two : Bool) (v : View d)

theorem enc_val : (encode hd two v).val = number d two v.a v.b v.c := by
  have := v.ltA
  have := v.ltB
  have := v.ltC
  apply Nat.mod_eq_of_lt
  cases two <;> simp [number, capacity] <;> split_ifs <;> omega

/-- Recover the trailing run length from an index. -/
def phase (d : ℕ) (two : Bool) (i : ℕ) : ℕ :=
  if i < d then 0 else
    if two then if i < d + d then 1 else i + 2 - (d + d)
    else i + 1 - d

/-- Recover the second letter of the window. -/
def next (d i : ℕ) : ℕ := if i < d then i else 0

/-- Recover the third letter from a shift-two index. -/
def third (d i : ℕ) : ℕ :=
  if i < d then if i = 0 then 1 else 0 else if i < d + d then i - d else 1

theorem phase_enc : phase d two (encode hd two v).val = v.a := by
  have := v.ltB
  have := v.ltC
  rw [enc_val]
  cases two <;> simp [number, phase] <;> split_ifs <;> omega

theorem next_enc : next d (encode hd two v).val = v.b := by
  have := v.ltB
  have := v.adjacent
  rw [enc_val]
  cases two <;> simp [number, next] <;> split_ifs <;> omega

theorem third_enc : third d (encode hd true v).val = v.c := by
  have := v.ltB
  have := v.ltC
  have := v.base
  have hi := v.high
  rw [enc_val]
  simp only [third, number, ↓reduceIte]
  split_ifs <;> first | omega | (specialize ‹v.a = 0 → _› (by omega); split at * <;> omega)

end Multinacci.Dyadic
