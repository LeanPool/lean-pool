/-
Copyright (c) 2026 Nathan Pflueger and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger and Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow06CoverBase
public import LeanPool.BrillNoetherGraphs.LowGenus.CodedCellReplay

/-!
# Shared endpoint row codes for the row-06 closed cover

Each code names an affine form. Lean checks the endpoint forms once for every witness,
then verifies each cell's row hints by comparing codes in its cone.
-/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow06CoverCodes

open Utilities.Certificate
open ExplicitPotential (AnchorWitness)
open AffineCover (AffineForm allFinFold allFinFold_eq allFin_eq_true_iff)
open GenusFiveClosedCover GenusFiveCoreAtlas GenusFiveRow06CoverBase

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
   aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
   aff [0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, -1, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, -1, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 1, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 1, -1, 0, -2, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 2, -1, 0, -2, 0, 0, 0, 0],
   aff [0, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 1, -1, -1, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -1, 1, 0, 2, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -1, 0, 1, 2, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -1, 0],
   aff [0, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0],
   aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, -1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -1, 0],
   aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0],
   aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 1],
   aff [0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -2, -1, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -2, -1, 0, 2, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 2, 1, 0, -1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 2, 0, 1, -1, 0, 0, 0, 0]]

/-- Nonzero endpoint codes for each witness, indexed by position in its hint row. -/
def rowEndpointCodes : List (List (ℕ × ℕ)) :=
  [[(6, 3), (7, 13)],
   [(4, 14), (5, 4)],
   [],
   [(16, 15), (17, 10)],
   [(18, 16), (19, 9)],
   [(8, 17), (9, 8)],
   [(14, 5), (15, 18)],
   [(4, 19), (5, 20)],
   [(4, 21), (5, 4)],
   [(2, 22), (3, 1), (6, 23), (7, 24)],
   [(2, 22), (3, 1), (6, 23), (7, 25)],
   [(0, 26), (1, 27), (2, 28), (3, 27)],
   [(14, 5), (15, 29)],
   [(8, 30), (9, 31), (12, 6), (13, 32)],
   [(8, 33), (9, 31), (12, 6), (13, 32)],
   [(14, 34), (15, 35), (20, 13), (21, 14), (22, 13), (23, 14)],
   [(10, 36), (11, 37), (12, 36), (13, 38)],
   [(18, 39), (19, 9)],
   [(16, 40), (17, 41), (22, 42), (23, 11)],
   [(16, 43), (17, 41), (22, 42), (23, 11)],
   [(14, 13), (15, 14), (18, 44), (19, 45)],
   [(20, 46), (21, 47), (22, 48), (23, 47)],
   [(16, 49), (17, 10)],
   [(18, 50), (19, 51), (22, 11), (23, 42)],
   [(18, 52), (19, 51), (22, 11), (23, 42)],
   [(14, 13), (15, 14), (16, 53), (17, 54)],
   [(20, 55), (21, 56), (22, 55), (23, 57)],
   [(8, 58), (9, 8)],
   [(12, 32), (13, 6), (14, 59), (15, 60)],
   [(12, 32), (13, 6), (14, 59), (15, 61)],
   [(10, 62), (11, 63), (12, 64), (13, 63)]]

private def rowWitnessLookup (index : ℕ) : AnchorWitness 12 8 12 :=
  witnesses.getD index defaultWitness

private theorem endpointCodesCheckedWithOppositeSlopes :
    (allFinFold fun index : Fin (expandEndpointCodes 12 rowEndpointCodes).length =>
      checkWitnessEndpointCodesShort row06Core 0 rowWitnessLookup rowCodeDictionary
        (expandEndpointCodes 12 rowEndpointCodes) index.val) = true := by
  decide +kernel

private theorem rowEndpointCodesChecked :
    checkEndpointCodes row06Core 0 rowWitnessLookup rowCodeDictionary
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

private theorem rowLoopless (edge : Fin 12) : row06Core.tail edge ≠ row06Core.head edge := by
  fin_cases edge <;> decide

private theorem rowDegree : (∑ vertex : Fin 8, rowDivisor vertex) = 4 := by
  decide

/-- Verify row-06 cell hints through the shared dictionary and checked endpoint table. -/
theorem checkRowsUsingWitnessCodes (selection extraRows : List ℕ) {hints : List (List ℕ)}
    (checked : checkSparseCodedCell 8 12 rowEndpointCodes selection extraRows hints = true) :
    ExplicitPotential.CertificateData.checkClosedRowsAtHints
      (codedCell row06Core rowDivisor (fun index => witnesses.getD index defaultWitness)
        rowCodeDictionary selection (List.range' 1 12 ++ extraRows)).certificate 4 hints = true :=
  (@checkClosedRowsAtHints_of_codes 8 12 row06Core rowDivisor 4 0 rowWitnessLookup
      rowCodeDictionary (expandEndpointCodes 12 rowEndpointCodes) selection
      (List.range' 1 12 ++ extraRows) hints
      rowLoopless rowDegree rowSegmentCode rowEndpointCodesChecked
        (checkCodedCell_of_sparse checked))

/-- Verify the row's cell hints by scanning each witness's endpoints in order. -/
theorem checkRowsUsingOrderedWitnessCodes (cell : CoordinateCell row06Core)
    (selection extraRows : List ℕ) {hints : List (List ℕ)}
    (cell_eq : codedCell row06Core rowDivisor (fun index => witnesses.getD index defaultWitness)
      rowCodeDictionary selection (List.range' 1 12 ++ extraRows) = cell)
    (checked : checkOrderedCodedCell 8 12 rowEndpointCodes selection extraRows hints = true) :
    cell.certificate.checkClosedRowsAtHints 4 hints = true := by
  rw [← cell_eq]
  exact checkRowsUsingWitnessCodes selection extraRows (checkSparseCodedCell_of_ordered checked)

end AtanasovRanganathan.GenusFiveRow06CoverCodes
