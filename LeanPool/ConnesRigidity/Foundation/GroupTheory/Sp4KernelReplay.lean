/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ConnesRigidity.Foundation.GroupTheory.Sp4KernelDetector

/-!
# Row-by-row replay of the `Sp₄(𝔽₂)` detector

A matrix can preserve the symplectic form only if its rows have the six
prescribed pairings. Checking each pairing as soon as both rows are known
lets the certificate skip incompatible continuations of a row prefix.
-/

namespace Connes.Sp4

/- A block fixes row 3 and the most significant bit of row 2. -/
private def lastRow (block : Fin 32) : Fin 16 :=
  ⟨block.val / 2, by omega⟩

private def thirdRow (block : Fin 32) (high : Fin 8) : Fin 16 :=
  ⟨8 * (block.val % 2) + high.val, by omega⟩

private def blockMatrix (block : Fin 32) (high : Fin 8) (middle low : Fin 16) : BitVec 16 :=
  BitVec.ofNat 16 (2048 * block.val + 256 * high.val + 16 * middle.val + low.val)

private def blockRows (block : Fin 32) (high : Fin 8) (middle low : Fin 16) :
    Fin 4 → Fin 16 :=
  ![low, middle, thirdRow block high, lastRow block]

private theorem blockMatrix_eq_append (block : Fin 32) (high : Fin 8) (middle low : Fin 16) :
    blockMatrix block high middle low =
      @BitVec.ofFin 4 (lastRow block) ++ @BitVec.ofFin 4 (thirdRow block high) ++
        @BitVec.ofFin 4 middle ++ @BitVec.ofFin 4 low := by
  apply BitVec.eq_of_toNat_eq
  simp only [blockMatrix, BitVec.toNat_ofNat, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofFin,
    lastRow, thirdRow]
  omega

private theorem blockEntry (block : Fin 32) (high : Fin 8) (middle low : Fin 16)
    (row col : Fin 4) :
    bvEntry (blockMatrix block high middle low) row col =
      (blockRows block high middle low row).val.testBit col.val := by
  rw [blockMatrix_eq_append]
  fin_cases row <;> fin_cases col <;>
    simp only [bvEntry, BitVec.getLsbD_append, BitVec.getLsbD_ofFin, blockRows] <;> rfl

private def rowPairing (left right : Fin 16) : Bool :=
  boolPairing (fun col => left.val.testBit col.val) (fun col => right.val.testBit col.val)

private theorem blockPairing (block : Fin 32) (high : Fin 8) (middle low : Fin 16)
    (i j : Fin 4) :
    boolPairing (bvEntry (blockMatrix block high middle low) i)
        (bvEntry (blockMatrix block high middle low) j) =
      rowPairing (blockRows block high middle low i) (blockRows block high middle low j) := by
  simp only [boolPairing, rowPairing, blockEntry]

/-- Check a detector block, pruning rows as soon as a required pairing fails. -/
private def kernelDetectorBlockCheck (block : Fin 32) : Bool :=
  (List.finRange 16).all fun middle =>
    !rowPairing middle (lastRow block) ||
    (List.finRange 8).all fun high =>
      let third := thirdRow block high
      rowPairing middle third || rowPairing third (lastRow block) ||
      (List.finRange 16).all fun low =>
        !rowPairing low third || rowPairing low middle || rowPairing low (lastRow block) ||
        kernelDetectorCheck (blockMatrix block high middle low)

/-- A successful pruned check proves the original detector assertion throughout the block. -/
private theorem kernelDetectorBlock_of_check (block : Fin 32)
    (checked : kernelDetectorBlockCheck block = true) :
    ∀ high : Fin 8, ∀ middle low : Fin 16,
      kernelDetectorCheck (BitVec.ofNat 16
        (2048 * block.val + 256 * high.val + 16 * middle.val + low.val)) = true := by
  intro high middle low
  change kernelDetectorCheck (blockMatrix block high middle low) = true
  cases symplectic : boolSymplecticB (bvEntry (blockMatrix block high middle low))
  · simp only [kernelDetectorCheck, symplectic, Bool.not_false, Bool.true_or]
  · simp only [boolSymplecticB, Fin.isValue, blockPairing, blockRows, Matrix.cons_val_zero,
      Matrix.cons_val, Matrix.cons_val_one, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at symplectic
    have pairings :
        rowPairing middle (lastRow block) = true ∧
        rowPairing middle (thirdRow block high) = false ∧
        rowPairing (thirdRow block high) (lastRow block) = false ∧
        rowPairing low (thirdRow block high) = true ∧
        rowPairing low middle = false ∧
        rowPairing low (lastRow block) = false := by
      simpa only [and_assoc, and_left_comm, and_comm] using symplectic
    obtain ⟨middleLast, middleThird, thirdLast, lowThird, lowMiddle, lowLast⟩ := pairings
    rw [kernelDetectorBlockCheck] at checked
    have checkedMiddle := List.all_eq_true.mp checked middle (List.mem_finRange middle)
    simp only [middleLast, Bool.not_true, Bool.false_or] at checkedMiddle
    have checkedHigh := List.all_eq_true.mp checkedMiddle high (List.mem_finRange high)
    simp only [middleThird, thirdLast, Bool.false_or] at checkedHigh
    have checkedLow := List.all_eq_true.mp checkedHigh low (List.mem_finRange low)
    simpa only [lowThird, lowMiddle, lowLast, Bool.not_true, Bool.false_or] using checkedLow

private theorem checkedBlocks : ∀ block : Fin 32, kernelDetectorBlockCheck block = true := by
  -- The shard proofs reuse this kernel-checked finite search.
  decide +kernel

/-- The row-by-row certificate covers every matrix in a detector block. -/
public theorem kernelDetectorBlock (block : Fin 32) :
    ∀ high : Fin 8, ∀ middle low : Fin 16,
      kernelDetectorCheck (BitVec.ofNat 16
        (2048 * block.val + 256 * high.val + 16 * middle.val + low.val)) = true :=
  kernelDetectorBlock_of_check block (checkedBlocks block)

end Connes.Sp4
