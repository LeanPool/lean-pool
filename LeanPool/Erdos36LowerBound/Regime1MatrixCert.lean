/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime1IntegerArithmetic

/-! # Gram matrix and diagonal-dominance checks for Regime I -/

@[expose] public section

open Erdos36.Regime1Data

namespace Erdos36.Regime1Cert

/-! ### Rounded Gram matrices and their products with the completion matrices -/

/-- Check the rounded even Gram matrix against the moment certificate. -/
def checkGeTilde : Bool :=
  (List.range 41).all fun j =>
    let row := geTildeRows.getD j []
    (List.range 41).all fun l =>
      row.getD l 0 == momApprox.getD (j + l) 0 + momApprox.getD (Int.natAbs ((j : Int) - l)) 0

/-- Check the rounded odd Gram matrix against the moment certificate. -/
def checkGoTilde : Bool :=
  (List.range 40).all fun j =>
    let row := goTildeRows.getD j []
    (List.range 40).all fun l =>
      row.getD l 0 == momApprox.getD (j + l + 1) 0 + momApprox.getD (Int.natAbs ((j : Int) - l)) 0

theorem h_ge_tilde : checkGeTilde = true := by decide +kernel
theorem h_go_tilde : checkGoTilde = true := by decide +kernel

/-- Check one stored column of the even Gram-matrix product. -/
def checkQeCol (i : Nat) : Bool :=
  let bCol := beCols.getD i []
  let qCol := qeCols.getD i []
  geTildeRows.map (fun gRow => dotList gRow bCol) == qCol

/-- Check one stored column of the odd Gram-matrix product. -/
def checkQoCol (i : Nat) : Bool :=
  let bCol := boCols.getD i []
  let qCol := qoCols.getD i []
  goTildeRows.map (fun gRow => dotList gRow bCol) == qCol

/-- Check a range of columns of the even Gram-matrix product. -/
def checkQeCols (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkQeCol (lo + t)

/-- Check a range of columns of the odd Gram-matrix product. -/
def checkQoCols (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkQoCol (lo + t)

theorem h_qe_0 : checkQeCols 0 4 = true := by decide +kernel
theorem h_qe_1 : checkQeCols 4 8 = true := by decide +kernel
theorem h_qe_2 : checkQeCols 8 12 = true := by decide +kernel
theorem h_qe_3 : checkQeCols 12 16 = true := by decide +kernel
theorem h_qe_4 : checkQeCols 16 20 = true := by decide +kernel
theorem h_qe_5 : checkQeCols 20 24 = true := by decide +kernel
theorem h_qe_6 : checkQeCols 24 28 = true := by decide +kernel
theorem h_qe_7 : checkQeCols 28 32 = true := by decide +kernel
theorem h_qe_8 : checkQeCols 32 36 = true := by decide +kernel
theorem h_qe_9 : checkQeCols 36 40 = true := by decide +kernel

theorem h_qo_0 : checkQoCols 0 4 = true := by decide +kernel
theorem h_qo_1 : checkQoCols 4 8 = true := by decide +kernel
theorem h_qo_2 : checkQoCols 8 12 = true := by decide +kernel
theorem h_qo_3 : checkQoCols 12 16 = true := by decide +kernel
theorem h_qo_4 : checkQoCols 16 20 = true := by decide +kernel
theorem h_qo_5 : checkQoCols 20 24 = true := by decide +kernel
theorem h_qo_6 : checkQoCols 24 28 = true := by decide +kernel
theorem h_qo_7 : checkQoCols 28 32 = true := by decide +kernel
theorem h_qo_8 : checkQoCols 32 36 = true := by decide +kernel
theorem h_qo_9 : checkQoCols 36 40 = true := by decide +kernel

/-! ### Frobenius Rounding Margin & 121-Bit Strict Diagonal Dominance -/

theorem h_frob_e_lo :
    frobSqMat (beColsChunk0 ++ beColsChunk1 ++ beColsChunk2 ++ beColsChunk3 ++
      beColsChunk4 ++ beColsChunk5 ++
      beColsChunk6) =
      380164337960223131886 := by decide +kernel

theorem h_frob_e_hi :
    frobSqMat (beColsChunk7 ++ beColsChunk8 ++ beColsChunk9 ++ beColsChunk10 ++
      beColsChunk11 ++ beColsChunk12 ++
      beColsChunk13) =
      118677705705422517449 := by decide +kernel

theorem h_frob_e : 82 * frobSqMat beCols + 10 * (2 ^ 69 : Int) = deltaEInt := by
  have hbe : beCols =
      (beColsChunk0 ++ beColsChunk1 ++ beColsChunk2 ++ beColsChunk3 ++ beColsChunk4 ++
        beColsChunk5 ++ beColsChunk6) ++
      (beColsChunk7 ++ beColsChunk8 ++ beColsChunk9 ++ beColsChunk10 ++ beColsChunk11 ++
        beColsChunk12 ++
        beColsChunk13) := by
    simp only [beCols, List.append_assoc]
  rw [hbe, frobSqMat_append, h_frob_e_lo, h_frob_e_hi]
  decide
theorem h_frob_o : 80 * frobSqMat boCols + 10 * (2 ^ 69 : Int) = deltaOInt := by decide +kernel
theorem h_gamma_dyad : gammaDyad * gammaDen ≤ gammaNum * S52 := by decide +kernel

/-- Fixed-point scale 2^87 for the integer certificate. -/
def S87 : Int := 2 ^ 87
/-- Fixed-point scale 2^67 for the integer certificate. -/
def S67 : Int := 2 ^ 67
/-- Fixed-point scale 2^37 for the integer certificate. -/
def S37 : Int := 2 ^ 37
/-- Fixed-point scale 2^69 for the integer certificate. -/
def S69 : Int := 2 ^ 69

/-- Integer-scaled entry of the even quadratic-form remainder. -/
def entryEe (i j : Nat) : Int :=
  let bColI := beCols.getD i []
  let bColJ := beCols.getD j []
  let qColJ := qeCols.getD j []
  let rColI := reCols.getD i []
  let rColJ := reCols.getD j []
  (bColJ.getD (i + 1) 0 + bColI.getD (j + 1) 0) * S87 -
    dotList bColI qColJ -
    (deApprox.getD i []).getD j 0 * S67 -
    dotList rColI rColJ * S37

/-- Integer-scaled entry of the odd quadratic-form remainder. -/
def entryEo (i j : Nat) : Int :=
  let bColI := boCols.getD i []
  let bColJ := boCols.getD j []
  let qColJ := qoCols.getD j []
  let rColI := roCols.getD i []
  let rColJ := roCols.getD j []
  (bColJ.getD i 0 + bColI.getD j 0) * S87 -
    dotList bColI qColJ -
    (doApprox.getD i []).getD j 0 * S67 -
    dotList rColI rColJ * S37 +
    if i == 0 && j == 0 then gammaDyad * S69 else 0

-- Even cleaner direct indexless traversal (keeping exact equality with entryEe / entryEo!)
/-- Check strict diagonal dominance of one even remainder row. -/
def checkDdERowSimple (i : Nat) : Bool :=
  let diag := entryEe i i
  let off := sumList ((List.range 40).map fun j =>
    if j == i then 0 else (Int.natAbs (entryEe i j) : Int))
  off + deltaEInt ≤ diag

/-- Check strict diagonal dominance of one odd remainder row. -/
def checkDdORowSimple (i : Nat) : Bool :=
  let diag := entryEo i i
  let off := sumList ((List.range 40).map fun j =>
    if j == i then 0 else (Int.natAbs (entryEo i j) : Int))
  off + deltaOInt ≤ diag

/-- Check strict diagonal dominance across a range of even remainder rows. -/
def checkDdERange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkDdERowSimple (lo + t)

/-- Check strict diagonal dominance across a range of odd remainder rows. -/
def checkDdORange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkDdORowSimple (lo + t)

theorem h_dd_e_0 : checkDdERange 0 4 = true := by decide +kernel
theorem h_dd_e_1 : checkDdERange 4 8 = true := by decide +kernel
theorem h_dd_e_2 : checkDdERange 8 12 = true := by decide +kernel
theorem h_dd_e_3 : checkDdERange 12 16 = true := by decide +kernel
theorem h_dd_e_4 : checkDdERange 16 20 = true := by decide +kernel
theorem h_dd_e_5 : checkDdERange 20 24 = true := by decide +kernel
theorem h_dd_e_6 : checkDdERange 24 28 = true := by decide +kernel
theorem h_dd_e_7 : checkDdERange 28 32 = true := by decide +kernel
theorem h_dd_e_8 : checkDdERange 32 36 = true := by decide +kernel
theorem h_dd_e_9 : checkDdERange 36 40 = true := by decide +kernel

theorem h_dd_o_0 : checkDdORange 0 4 = true := by decide +kernel
theorem h_dd_o_1 : checkDdORange 4 8 = true := by decide +kernel
theorem h_dd_o_2 : checkDdORange 8 12 = true := by decide +kernel
theorem h_dd_o_3 : checkDdORange 12 16 = true := by decide +kernel
theorem h_dd_o_4 : checkDdORange 16 20 = true := by decide +kernel
theorem h_dd_o_5 : checkDdORange 20 24 = true := by decide +kernel
theorem h_dd_o_6 : checkDdORange 24 28 = true := by decide +kernel
theorem h_dd_o_7 : checkDdORange 28 32 = true := by decide +kernel
theorem h_dd_o_8 : checkDdORange 32 36 = true := by decide +kernel
theorem h_dd_o_9 : checkDdORange 36 40 = true := by decide +kernel

end Erdos36.Regime1Cert
