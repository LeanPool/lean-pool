/-
Copyright (c) 2026 Nathan Pflueger and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger and Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow04CoverBase
public import LeanPool.BrillNoetherGraphs.LowGenus.CodedCellReplay

/-!
# Shared endpoint row codes for the row-04 closed cover

Each code names an affine form. Lean checks the endpoint forms once for every witness,
then verifies each cell's row hints by comparing codes in its cone.
-/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow04CoverCodes

open Utilities.Certificate
open ExplicitPotential (AnchorWitness)
open AffineCover (AffineForm allFinFold allFinFold_eq allFin_eq_true_iff)
open GenusFiveClosedCover GenusFiveCoreAtlas GenusFiveRow04CoverBase

/-- The nonzero affine row codes, with the twelve coordinate rows first. -/
def rowCodeDictionary : List (AffineForm 12) :=
  [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
   aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
   aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1],
   aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1],
   aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 1, 0, 2, -1, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, 0, -1, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
   aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1],
   aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
   aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 2, 1, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 1, 1],
   aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, -1, -1]]

/-- Nonzero endpoint codes for each witness, indexed by position in its hint row. -/
def rowEndpointCodes : List (List (ℕ × ℕ)) :=
  [[],
   [(2, 13), (3, 1), (10, 14), (11, 15)],
   [(10, 16), (11, 17), (20, 10), (21, 18)],
   [(2, 13), (3, 1), (10, 19), (11, 20)],
   [(10, 21), (11, 22), (20, 10), (21, 18)],
   [(14, 23), (15, 7), (20, 10), (21, 18), (22, 24), (23, 25)],
   [(14, 23), (15, 7), (16, 24), (17, 26), (20, 10), (21, 18)],
   [(12, 27), (13, 28), (14, 29), (15, 28), (20, 10), (21, 18)],
   [(2, 13), (3, 1), (8, 4), (9, 30), (22, 31), (23, 32)],
   [(2, 13), (3, 1), (4, 33), (5, 32), (8, 4), (9, 30)],
   [(2, 13), (3, 1), (6, 34), (7, 35), (8, 34), (9, 36)],
   [(0, 37), (1, 2), (10, 38), (11, 39)],
   [(0, 37), (1, 2), (10, 40), (11, 41)],
   [(2, 13), (3, 1), (4, 31), (5, 42), (8, 4), (9, 30)],
   [(0, 31), (1, 43), (2, 44), (3, 43), (8, 4), (9, 30)],
   [(2, 13), (3, 1), (8, 4), (9, 30), (22, 45), (23, 42)],
   [(2, 13), (3, 37), (4, 33), (5, 32), (8, 4), (9, 30)],
   [(2, 13), (3, 1), (6, 46), (7, 32), (8, 46), (9, 47)],
   [(2, 13), (3, 37), (4, 48), (5, 32), (8, 4), (9, 30)],
   [(0, 45), (1, 49), (2, 50), (3, 49), (8, 4), (9, 30)],
   [(0, 37), (1, 2), (4, 44), (5, 51), (8, 4), (9, 30)],
   [(10, 52), (11, 53), (18, 11), (19, 54)],
   [(10, 55), (11, 56), (18, 11), (19, 54)],
   [(14, 23), (15, 7), (16, 57), (17, 25), (20, 10), (21, 18)],
   [(14, 23), (15, 7), (18, 58), (19, 25), (20, 58), (21, 59)],
   [(14, 23), (15, 7), (16, 24), (17, 26), (20, 54), (21, 18)],
   [(14, 23), (15, 7), (20, 10), (21, 18), (22, 57), (23, 60)],
   [(12, 24), (13, 61), (14, 62), (15, 61), (20, 10), (21, 18)],
   [(14, 23), (15, 7), (16, 24), (17, 63), (20, 54), (21, 18)],
   [(14, 23), (15, 7), (18, 64), (19, 60), (20, 64), (21, 65)],
   [(14, 23), (15, 7), (16, 66), (17, 59), (18, 11), (19, 54)]]

private def rowWitnessLookup (index : ℕ) : AnchorWitness 12 8 12 :=
  witnesses.getD index defaultWitness

private theorem endpointCodesCheckedWithOppositeSlopes :
    (allFinFold fun index : Fin (expandEndpointCodes 12 rowEndpointCodes).length =>
      checkWitnessEndpointCodesShort row04Core 0 rowWitnessLookup rowCodeDictionary
        (expandEndpointCodes 12 rowEndpointCodes) index.val) = true := by
  decide +kernel

private theorem rowEndpointCodesChecked :
    checkEndpointCodes row04Core 0 rowWitnessLookup rowCodeDictionary
      (expandEndpointCodes 12 rowEndpointCodes) = true := by
  as_aux_lemma =>
    exact checkEndpointCodes_of_short endpointCodesCheckedWithOppositeSlopes

private theorem rowSegmentCodesChecked :
    allFinFold (fun edge : Fin 12 =>
      AffineForm.kernelEqual (decodeRow rowCodeDictionary (edge.val + 1))
        (coordinateForm edge)) = true := by
  decide +kernel

private theorem rowSegmentCode (edge : Fin 12) :
    decodeRow rowCodeDictionary (edge.val + 1) = coordinateForm edge := by
  have checked := rowSegmentCodesChecked
  simp only [allFinFold_eq, allFin_eq_true_iff, AffineForm.kernelEqual_eq_equal,
    AffineForm.equal_eq_true_iff] at checked
  exact checked edge

private theorem rowLoopless (edge : Fin 12) : row04Core.tail edge ≠ row04Core.head edge := by
  fin_cases edge <;> decide

private theorem rowDegree : (∑ vertex : Fin 8, rowDivisor vertex) = 4 := by
  decide

/-- Verify row-04 cell hints through the shared dictionary and checked endpoint table. -/
theorem checkRowsUsingWitnessCodes (selection extraRows : List ℕ) {hints : List (List ℕ)}
    (checked : checkSparseCodedCell 8 12 rowEndpointCodes selection extraRows hints = true) :
    ExplicitPotential.CertificateData.checkClosedRows
      (codedCell row04Core rowDivisor (fun index => witnesses.getD index defaultWitness)
        rowCodeDictionary selection (List.range' 1 12 ++ extraRows)).certificate 4 hints = true :=
  ExplicitPotential.CertificateData.checkClosedRows_of_checkClosedRowsAtHints
    (@checkClosedRowsAtHints_of_codes 8 12 row04Core rowDivisor 4 0 rowWitnessLookup
      rowCodeDictionary (expandEndpointCodes 12 rowEndpointCodes) selection
      (List.range' 1 12 ++ extraRows) hints
      rowLoopless rowDegree rowSegmentCode rowEndpointCodesChecked
        (checkCodedCell_of_sparse checked))

/-- Verify the row's cell hints by scanning each witness's endpoints in order. -/
theorem checkRowsUsingOrderedWitnessCodes (cell : CoordinateCell row04Core)
    (selection extraRows : List ℕ) {hints : List (List ℕ)}
    (cell_eq : codedCell row04Core rowDivisor (fun index => witnesses.getD index defaultWitness)
      rowCodeDictionary selection (List.range' 1 12 ++ extraRows) = cell)
    (checked : checkOrderedCodedCell 8 12 rowEndpointCodes selection extraRows hints = true) :
    cell.certificate.checkClosedRows 4 hints = true := by
  rw [← cell_eq]
  exact checkRowsUsingWitnessCodes selection extraRows (checkSparseCodedCell_of_ordered checked)

end AtanasovRanganathan.GenusFiveRow04CoverCodes
