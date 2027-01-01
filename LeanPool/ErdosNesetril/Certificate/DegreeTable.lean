/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Enumerate

/-! Execute the degree identity of Lemma 3.4(ii) on every eligible pattern.
The sparse row coefficients count the labelled extensions with multiplicity. -/

@[expose] public section

namespace EN.Certificate

/-- A sparse integer row with the terms sorted by serialized key. -/
abbrev DegreeRow := Array (PatternKey × Int)

/-- Use the same coordinate order as the canonical key. -/
def PatternKey.asList (p : PatternKey) : List Nat :=
  p.activeSize :: p.mask :: p.firstMark :: p.secondMark :: p.leaves.toList

/-- Combine identical keys and omit zero coefficients. -/
def sparseRow (entries : Std.HashMap PatternKey Int) : DegreeRow :=
  ((entries.toList.filter fun entry => entry.2 != 0).mergeSort
    fun a b => decide (a.1.asList ≤ b.1.asList)).toArray

/-- Accumulate an integer coefficient at the specified canonical pattern key. -/
def addTerm (entries : Std.HashMap PatternKey Int) (p : PatternKey) (c : Int) :
    Std.HashMap PatternKey Int :=
  entries.insert p (entries.getD p 0 + c)

/-- Transfer the adjacency mask to the encoding with one more active position. -/
def liftMask (a : Nat) (mask : Nat) : Nat := Id.run do
  let ps := pairs a
  let mut result := 0
  for k in [:ps.size] do
    if mask.testBit k then
      let (x, y) := ps[k]!
      result := result ||| (1 <<< pairNumber (a + 1) x y)
  return result

/-- The row for one active position of a pattern with at most six positions. -/
def degreeRow (tables : Array CanonTable) (p : PatternKey) (u : Nat) : Option DegreeRow := do
  let a := p.activeSize
  let leaf ← canonKey tables {p with leaves := p.leaves.modify u (· + 1)}
  let mut entries : Std.HashMap PatternKey Int := ∅
  entries := addTerm (addTerm entries p 1) leaf (-1)
  let oldPairs := pairs a
  let (x, y) ← oldPairs[p.firstMark]?
  let (z, v) ← oldPairs[p.secondMark]?
  let mark₁ := pairNumber (a + 1) x y
  let mark₂ := pairNumber (a + 1) z v
  let extended := liftMask a p.mask
  for sig in [:1 <<< a] do
    if sig.testBit u then
      let mut mask := extended
      for i in [:a] do
        if sig.testBit i then
          mask := mask ||| (1 <<< pairNumber (a + 1) i a)
      let q ← canonKey tables ⟨a + 1, mask, mark₁, mark₂, p.leaves.push 0⟩
      entries := addTerm entries q (-1)
  return sparseRow entries

/-- Deduplicate rows whose canonical coefficients are identical. -/
def degreeRows (tables : Array CanonTable) (patterns : Array PatternKey) :
    Option (Std.HashSet DegreeRow) := do
  let mut rows := ∅
  for p in patterns do
    if p.activeSize + p.leaves.foldl (· + ·) 0 ≤ 6 then
      for u in [:p.activeSize] do
        let row ← degreeRow tables p u
        rows := rows.insert row
  return rows

end EN.Certificate
