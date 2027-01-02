/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs

/-! # Indexed masks for three-prime subdivision checks -/

@[expose] public section

namespace Sun273568.Triples

open Geo Sun273568.Field

/-- Precomputed masks for the three indices of a rotation entry. -/
structure MaskTable where
  /-- Masks for the directions modulo three. -/
  first : Array Nat
  /-- Masks for the directions modulo five. -/
  second : Array Nat
  /-- Masks for the directions modulo the third prime. -/
  third : Array Nat

/-- The stripe covering pairs of directions modulo three. -/
def firstMask (D : List Vec) (i : Nat) : Nat := stripe (width D * 15) dirs3 i

/-- The repeated stripe covering pairs of directions modulo five. -/
def secondMask (D : List Vec) (j : Nat) : Nat :=
  repeatBits (width D * 15) (stripe (width D) dirs5 j) 3

/-- The repeated stripe covering pairs of directions modulo the third prime. -/
def thirdMask (D : List Vec) (k : Nat) : Nat :=
  repeatBits (width D) (stripe 1 D k) 7

/-- Check each stored bitset against the value at its index. -/
def checkArray (table : Array Nat) (value : Nat → Nat) : Bool :=
  (List.range table.size).all fun i => table[i]?.getD 0 == value i

/-- Verify every cached mask against its stripe formula. -/
def checkMasks (D : List Vec) (table : MaskTable) : Bool :=
  checkArray table.first (firstMask D) && checkArray table.second (secondMask D) &&
    checkArray table.third (thirdMask D)

private theorem checked_get {table : Array Nat} {value : Nat → Nat}
    (checked : checkArray table value = true) (i : Nat) :
    table[i]?.getD (value i) = value i := by
  by_cases hi : i < table.size
  · have result := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
    simpa only [getElem?_pos table i hi, Option.getD_some, beq_iff_eq] using result
  · simp only [getElem?_neg table i hi, Option.getD_none]

/-- Intersect the three masks using the cached entries when available. -/
def maskFromTable (D : List Vec) (table : MaskTable) (entry : Panels.Entry) : Nat :=
  table.first[entry.i]?.getD (firstMask D entry.i) &&&
    table.second[entry.j]?.getD (secondMask D entry.j) &&&
    table.third[entry.k]?.getD (thirdMask D entry.k)

private theorem maskFromTable_eq {D : List Vec} {table : MaskTable}
    (checked : checkMasks D table = true) (entry : Panels.Entry) :
    maskFromTable D table entry = mask D entry := by
  simp only [checkMasks, Bool.and_eq_true] at checked
  unfold maskFromTable
  rw [checked_get checked.1.1 entry.i, checked_get checked.1.2 entry.j,
    checked_get checked.2 entry.k]
  rfl

/-- Compute the certified contribution of a list of rotations using cached masks. -/
def scoreFromTable (p : Nat) (D : List Vec) (table : MaskTable) (x b r : Vec) :
    List Panels.Entry → Nat
  | [] => 0
  | entry :: rest =>
    (if check p D x b r entry then maskFromTable D table entry else 0) |||
      scoreFromTable p D table x b r rest

private theorem scoreFromTable_eq {D : List Vec} {table : MaskTable}
    (checked : checkMasks D table = true) (p : Nat) (x b r : Vec) (entries : List Panels.Entry) :
    scoreFromTable p D table x b r entries = score p D x b r entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih => simp only [scoreFromTable, score, maskFromTable_eq checked, ih]

/-- Compute the coverage of a subdivision using its verified mask table. -/
def fastCovered (p : Nat) (D : List Vec) (table : MaskTable) (x b r : Vec) : Tree → Nat
  | .leaf entries => scoreFromTable p D table x b r entries
  | .split entries first second third fourth =>
    scoreFromTable p D table x b r entries |||
      (fastCovered p D table x (child b r 1 1 1) r first &&&
        fastCovered p D table x (child b r 1 (-1) (-1)) r second &&&
        fastCovered p D table x (child b r (-1) 1 (-1)) r third &&&
        fastCovered p D table x (child b r (-1) (-1) 1) r fourth)

theorem fastCovered_eq {D : List Vec} {table : MaskTable}
    (checked : checkMasks D table = true) (p : Nat) (x b r : Vec) (tree : Tree) :
    fastCovered p D table x b r tree = covered p D x b r tree := by
  induction tree generalizing b with
  | leaf entries => exact scoreFromTable_eq checked p x b r entries
  | split entries first second third fourth hfirst hsecond hthird hfourth =>
    simp only [fastCovered, covered, scoreFromTable_eq checked, hfirst, hsecond, hthird, hfourth]

end Sun273568.Triples
