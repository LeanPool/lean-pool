/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.FiniteReplay
public import LeanPool.Hilbert16.Proof.Certificate.WitnessData

/-! # Integer conditions checked against the raw bracket table -/

@[expose] public section

namespace Hilbert16.Certificate

/-- Exact bounds and exponents of one row in the raw bracket table. -/
def RawBracketValid (k : Fin 183) : Prop :=
  (WitnessData.bracketRaw k).1.2 = -82 ∧
    (WitnessData.bracketRaw k).2.2 = -82 ∧
    0 < (WitnessData.bracketRaw k).1.1 ∧
    (WitnessData.bracketRaw k).1.1 < (WitnessData.bracketRaw k).2.1 ∧
    (WitnessData.bracketRaw k).2.1 < 22 * (2 : ℤ) ^ (82 : ℕ)

/-- The right endpoint of one row lies below the next left endpoint. -/
def RawNeighborsSeparate (j : Fin 182) : Prop :=
  (WitnessData.bracketRaw j.castSucc).2.1 < (WitnessData.bracketRaw j.succ).1.1

/-! ## Checks of the whole table

Traverse the raw data once, then retrieve the checked row or neighboring pair by index.
The block theorems retain their per-entry auxiliary lemmas.

To diagnose a failed check, make a scratch copy of this file and add
`meta import LeanPool.Hilbert16.Proof.Certificate.WitnessData` to its imports.
Evaluate the corresponding expression immediately after its private predicate:

```lean
#eval WitnessData.bracketEntries.toList.findIdx? (fun row => !rawRowCheck row)
#eval (WitnessData.bracketEntries.toList.zip WitnessData.bracketEntries.toList.tail).findIdx?
  (fun pair => !rawNeighborsCheck pair)
```

The result is `none` when the check passes. A result of `some j` gives the
zero-based row index for the first expression and the left row of the first
failing pair `(j, j + 1)` for the second.
-/

private abbrev RawBracketRow := (ℤ × ℤ) × (ℤ × ℤ)

private def rawRowCheck (row : RawBracketRow) : Bool :=
  decide (row.1.2 = -82 ∧ row.2.2 = -82 ∧ 0 < row.1.1 ∧ row.1.1 < row.2.1 ∧
    row.2.1 < 22 * (2 : ℤ) ^ (82 : ℕ))

private theorem checkedRawRows : WitnessData.bracketEntries.toList.all rawRowCheck = true := by
  -- The kernel checks the fixed integer data in a single list traversal.
  decide +kernel

/-- Every entry in the raw bracket table satisfies the endpoint bounds and exponents. -/
theorem rawBracketValid_at (k : Fin 183) : RawBracketValid k := by
  have hsize : k.val < WitnessData.bracketEntries.size := k.isLt
  have h := List.all_eq_true.mp checkedRawRows _ (Array.getElem_mem_toList hsize)
  unfold RawBracketValid
  exact of_decide_eq_true h

private def rawNeighborsCheck (rows : RawBracketRow × RawBracketRow) : Bool :=
  decide (rows.1.2.1 < rows.2.1.1)

private theorem checkedRawNeighbors :
    (WitnessData.bracketEntries.toList.zip WitnessData.bracketEntries.toList.tail).all
      rawNeighborsCheck = true := by
  -- Zipping with the tail presents each adjacent pair to the kernel once.
  decide +kernel

private theorem bracketEntries_size : WitnessData.bracketEntries.size = 183 := by
  simp only [WitnessData.bracketEntries, Array.size_append]
  rfl

/-- Each raw bracket ends strictly before the next bracket begins. -/
theorem rawNeighborsSeparate_at (j : Fin 182) : RawNeighborsSeparate j := by
  have hbound : j.val <
      (WitnessData.bracketEntries.toList.zip WitnessData.bracketEntries.toList.tail).length := by
    simp only [List.length_zip, List.length_tail, Array.length_toList, bracketEntries_size]
    exact j.isLt
  have h := List.all_eq_true.mp checkedRawNeighbors _ (List.getElem_mem hbound)
  simp only [rawNeighborsCheck, List.getElem_zip, List.getElem_tail, Array.getElem_toList] at h
  unfold RawNeighborsSeparate
  exact of_decide_eq_true h

end Hilbert16.Certificate
