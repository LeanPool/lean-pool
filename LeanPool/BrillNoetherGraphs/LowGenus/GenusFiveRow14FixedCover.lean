/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module


public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow14CoverReceipts
public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow14FixedCoverData
import LeanPool.BrillNoetherGraphs.LowGenus.PairedCoverReplay
import LeanPool.BrillNoetherGraphs.LowGenus.CodedCellReplay

/-! **Independent generated check.** The main row-14 proof is the readable
`GenusFiveRow14` construction via `ConfigurationBananaTail`; this module gives
an additional exact replay.

Generated exact replay of the fixed AR row-14 divisor. The cell proofs share a checked
dictionary of affine rows and a table of witness endpoint identifiers.
`cells_check` and `tree_check` replay every arithmetic obligation in the kernel. -/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow14FixedCover

open Utilities

open Certificate ExplicitPotential
open Certificate.ExplicitPotential
open Certificate.AffineCover
open GenusFiveCoreAtlas GenusFiveClosedCover Configurations


/-! Anchor geometry does not depend on the cone; check each used pair once. -/

/-- Witness indices used at each anchor by the generated closed-cover cells. -/
private def witnessGeometryRows : List (List ℕ) :=
  [[0], [1, 11, 12, 15, 21], [2, 6, 14], [0], [3, 5, 24], [0], [4, 7, 8, 9, 10, 13, 16, 17, 18,
   19, 20, 22, 23], [0]]

/-- Every used anchor/witness pair passes the original slope and endpoint checks. -/
private theorem witnessGeometryChecked :
    CertificateData.checkWitnessPool row14Core rowDivisor witnesses defaultWitness
      witnessGeometryRows = true := by
  decide +kernel

-- The first twelve dictionary entries are the coordinate forms in edge order.
private def rowCodeDictionary : List (ExplicitPotential.AffineForm 12) :=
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
   aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
   aff [0, 1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1],
   aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0],
   aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 1, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, -1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 1, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0],
   aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
   aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 1, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, -1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
   aff [0, -1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
   aff [0, 1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
   aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1]]

-- Each witness has one pair of lower and upper endpoint row identifiers per edge.
private def rowEndpointCodes : List (List (ℕ × ℕ)) :=
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(13, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (14, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (15, 11), (11, 16),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (17, 12), (12, 18), (0, 0), (0, 0)],
   [(0, 0), (19, 20), (0, 0), (0, 0), (0, 0), (0, 0),
    (14, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (9, 21), (0, 0), (22, 9)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (23, 6), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (6, 24), (0, 0)],
   [(0, 0), (13, 25), (0, 0), (0, 0), (0, 0), (0, 0),
    (14, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(26, 27), (0, 0), (28, 4), (0, 0), (0, 0), (0, 0),
    (14, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (29, 30), (31, 30), (0, 0), (0, 0),
    (14, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(32, 33), (0, 0), (0, 0), (34, 3), (0, 0), (0, 0),
    (14, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (35, 8), (0, 0), (0, 0), (0, 0), (0, 0),
    (14, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (36, 2), (2, 37), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (38, 1), (1, 20), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 39),
    (0, 0), (0, 0), (0, 0), (0, 0), (5, 40), (0, 0)],
   [(41, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (41, 38), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (41, 43), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(44, 45), (0, 0), (28, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(46, 47), (0, 0), (0, 0), (34, 3), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (48, 49), (50, 49), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (51, 7), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (52, 38), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (7, 42), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (53, 54), (54, 55), (0, 0), (0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (56, 10), (0, 0), (0, 0), (57, 10)]]

private def rowWitnessLookup (index : ℕ) : AnchorWitness 12 8 12 :=
  witnesses.getD index defaultWitness

private theorem rowEndpointCodesChecked :
    checkEndpointCodes row14Core 0 rowWitnessLookup rowCodeDictionary rowEndpointCodes = true := by
  decide +kernel

private theorem rowSegmentCodesChecked :
    allFinFold (fun edge : Fin 12 =>
      AffineCover.AffineForm.kernelEqual (decodeRow rowCodeDictionary (edge.val + 1))
        (coordinateForm edge)) = true := by
  decide +kernel

private theorem rowSegmentCode (edge : Fin 12) :
    decodeRow rowCodeDictionary (edge.val + 1) = coordinateForm edge := by
  have checked := rowSegmentCodesChecked
  simp only [allFinFold_eq, AffineCover.allFin_eq_true_iff,
    AffineCover.AffineForm.kernelEqual_eq_equal, AffineCover.AffineForm.equal_eq_true_iff]
    at checked
  exact checked edge

private theorem rowLoopless (edge : Fin 12) : row14Core.tail edge ≠ row14Core.head edge := by
  fin_cases edge <;> decide

private theorem rowDegree : (∑ vertex : Fin 8, rowDivisor vertex) = 4 := by
  decide

private theorem checkRowsUsingWitnessCodes (selection cone : List ℕ) {hints : List (List ℕ)}
    (checked : checkCodedCell 8 12 rowEndpointCodes selection cone hints = true) :
    (codedCell row14Core rowDivisor rowWitnessLookup rowCodeDictionary selection
      cone).certificate.checkClosedRowsAtHints 4 hints = true :=
  checkClosedRowsAtHints_of_codes rowLoopless rowDegree rowSegmentCode rowEndpointCodesChecked
    checked

-- The same table with zero endpoint codes omitted.
private def rowSparseEndpointCodes : List (List (ℕ × ℕ)) :=
  [[],
   [(0, 13), (1, 8), (12, 14), (13, 8)],
   [(8, 15), (9, 11), (10, 11), (11, 16)],
   [(16, 17), (17, 12), (18, 12), (19, 18)],
   [(2, 19), (3, 20), (12, 14), (13, 8)],
   [(18, 9), (19, 21), (22, 22), (23, 9)],
   [(8, 23), (9, 6), (20, 6), (21, 24)],
   [(2, 13), (3, 25), (12, 14), (13, 8)],
   [(0, 26), (1, 27), (4, 28), (5, 4), (12, 14), (13, 8)],
   [(4, 29), (5, 30), (6, 31), (7, 30), (12, 14), (13, 8)],
   [(0, 32), (1, 33), (6, 34), (7, 3), (12, 14), (13, 8)],
   [(2, 35), (3, 8), (12, 14), (13, 8)],
   [(12, 36), (13, 2), (14, 2), (15, 37)],
   [(12, 38), (13, 1), (14, 1), (15, 20)],
   [(10, 5), (11, 39), (20, 5), (21, 40)],
   [(0, 41), (1, 7), (14, 7), (15, 42)],
   [(2, 41), (3, 38), (14, 7), (15, 42)],
   [(2, 41), (3, 43), (14, 7), (15, 42)],
   [(0, 44), (1, 45), (4, 28), (5, 4), (14, 7), (15, 42)],
   [(0, 46), (1, 47), (6, 34), (7, 3), (14, 7), (15, 42)],
   [(4, 48), (5, 49), (6, 50), (7, 49), (14, 7), (15, 42)],
   [(2, 51), (3, 7), (14, 7), (15, 42)],
   [(2, 52), (3, 38), (14, 7), (15, 42)],
   [(12, 53), (13, 54), (14, 54), (15, 55)],
   [(16, 56), (17, 10), (22, 57), (23, 10)]]

private theorem rowSparseEndpointCodes_eq :
    expandEndpointCodes 12 rowSparseEndpointCodes = rowEndpointCodes := by
  rfl

private theorem checkRowsUsingSparseWitnessCodes (selection extraRows : List ℕ)
    {hints : List (List ℕ)}
    (checked : checkSparseCodedCell 8 12 rowSparseEndpointCodes selection extraRows hints = true) :
    (codedCell row14Core rowDivisor rowWitnessLookup rowCodeDictionary selection
      (List.range' 1 12 ++ extraRows)).certificate.checkClosedRowsAtHints 4 hints = true := by
  apply checkRowsUsingWitnessCodes selection (List.range' 1 12 ++ extraRows)
  simpa only [rowSparseEndpointCodes_eq] using checkCodedCell_of_sparse checked

/-- Check the coded rows after matching the cell itself to its compact data. -/
private theorem checkCellUsingSparseWitnessCodes (cell : CoordinateCell row14Core)
    (selection extraRows : List ℕ) {hints : List (List ℕ)}
    (cell_eq : codedCell row14Core rowDivisor rowWitnessLookup rowCodeDictionary selection
      (List.range' 1 12 ++ extraRows) = cell)
    (checked : checkOrderedCodedCell 8 12 rowSparseEndpointCodes selection extraRows hints = true) :
    cell.certificate.checkClosedRowsAtHints 4 hints = true := by
  rw [← cell_eq]
  exact checkRowsUsingSparseWitnessCodes selection extraRows
    (checkSparseCodedCell_of_ordered checked)

attribute [local instance 2000] CertificateData.decidableCheckClosedRowsKernel

private theorem cell0_check_hints : cell0.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 19, 20, 0,
     0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell0 [0, 1, 2, 0, 3, 0, 4, 0]
      [13, 14, 15, 16, 17, 18, 19, 20] rfl rfl

private theorem cell0_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell0_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell0_check_hints

theorem cell0_check :
    cell0.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 3, 0, 4, 0] witnessGeometryChecked (by decide))
      cell0_check_indexed

private theorem cell1_check_hints : cell1.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0, 0,
     19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell1 [0, 1, 2, 0, 5, 0, 4, 0]
      [13, 14, 15, 16, 21, 22, 19, 20] rfl rfl

private theorem cell1_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell1_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell1_check_hints

theorem cell1_check :
    cell1.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 5, 0, 4, 0] witnessGeometryChecked (by decide))
      cell1_check_indexed

private theorem cell2_check_hints : cell2.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell2 [0, 1, 6, 0, 3, 0, 4, 0]
      [13, 14, 23, 24, 17, 18, 19, 20] rfl rfl

private theorem cell2_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell2_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell2_check_hints

theorem cell2_check :
    cell2.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 3, 0, 4, 0] witnessGeometryChecked (by decide))
      cell2_check_indexed

private theorem cell3_check_hints : cell3.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell3 [0, 1, 6, 0, 5, 0, 4, 0]
      [13, 14, 23, 24, 21, 22, 19, 20] rfl rfl

private theorem cell3_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell3_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell3_check_hints

theorem cell3_check :
    cell3.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 5, 0, 4, 0] witnessGeometryChecked (by decide))
      cell3_check_indexed

private theorem cell4_check_hints : cell4.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 13, 19, 0,
     0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell4 [0, 1, 2, 0, 3, 0, 7, 0]
      [13, 14, 15, 16, 17, 18, 25] rfl rfl

private theorem cell4_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell4_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell4_check_hints

theorem cell4_check :
    cell4.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 3, 0, 7, 0] witnessGeometryChecked (by decide))
      cell4_check_indexed

private theorem cell5_check_hints : cell5.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0, 0,
     13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell5 [0, 1, 2, 0, 5, 0, 7, 0]
      [13, 14, 15, 16, 21, 22, 25] rfl rfl

private theorem cell5_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell5_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell5_check_hints

theorem cell5_check :
    cell5.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 5, 0, 7, 0] witnessGeometryChecked (by decide))
      cell5_check_indexed

private theorem cell6_check_hints : cell6.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell6 [0, 1, 6, 0, 3, 0, 7, 0]
      [13, 14, 23, 24, 17, 18, 25] rfl rfl

private theorem cell6_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell6_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell6_check_hints

theorem cell6_check :
    cell6.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 3, 0, 7, 0] witnessGeometryChecked (by decide))
      cell6_check_indexed

private theorem cell7_check_hints : cell7.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell7 [0, 1, 6, 0, 5, 0, 7, 0]
      [13, 14, 23, 24, 21, 22, 25] rfl rfl

private theorem cell7_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell7_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell7_check_hints

theorem cell7_check :
    cell7.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 5, 0, 7, 0] witnessGeometryChecked (by decide))
      cell7_check_indexed

private theorem cell8_check_hints : cell8.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [19, 20, 0, 0, 21,
     4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell8 [0, 1, 2, 0, 3, 0, 8, 0]
      [13, 14, 15, 16, 17, 18, 26, 27, 28] rfl rfl

private theorem cell8_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell8_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell8_check_hints

theorem cell8_check :
    cell8.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 3, 0, 8, 0] witnessGeometryChecked (by decide))
      cell8_check_indexed

private theorem cell9_check_hints : cell9.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 0, 0, 19,
     20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell9 [0, 1, 2, 0, 3, 0, 9, 0]
      [13, 14, 15, 16, 17, 18, 29, 30, 31] rfl rfl

private theorem cell9_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell9_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell9_check_hints

theorem cell9_check :
    cell9.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 3, 0, 9, 0] witnessGeometryChecked (by decide))
      cell9_check_indexed

private theorem cell10_check_hints : cell10.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [19, 20, 0, 0, 0,
     0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell10 [0, 1, 2, 0, 3, 0, 10, 0]
      [13, 14, 15, 16, 17, 18, 32, 33, 34] rfl rfl

private theorem cell10_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell10_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell10_check_hints

theorem cell10_check :
    cell10.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 3, 0, 10, 0] witnessGeometryChecked (by decide))
      cell10_check_indexed

private theorem cell11_check_hints : cell11.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [19, 20,
     0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell11 [0, 1, 2, 0, 5, 0, 8, 0]
      [13, 14, 15, 16, 21, 22, 26, 27, 28] rfl rfl

private theorem cell11_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell11_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell11_check_hints

theorem cell11_check :
    cell11.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 5, 0, 8, 0] witnessGeometryChecked (by decide))
      cell11_check_indexed

private theorem cell12_check_hints : cell12.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [19, 20,
     0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell12 [0, 1, 2, 0, 5, 0, 10, 0]
      [13, 14, 15, 16, 21, 22, 32, 33, 34] rfl rfl

private theorem cell12_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell12_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell12_check_hints

theorem cell12_check :
    cell12.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 5, 0, 10, 0] witnessGeometryChecked (by decide))
      cell12_check_indexed

private theorem cell13_check_hints : cell13.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0, 0, 0,
     0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell13 [0, 1, 2, 0, 5, 0, 9, 0]
      [13, 14, 15, 16, 21, 22, 29, 30, 31] rfl rfl

private theorem cell13_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell13_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell13_check_hints

theorem cell13_check :
    cell13.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 5, 0, 9, 0] witnessGeometryChecked (by decide))
      cell13_check_indexed

private theorem cell14_check_hints : cell14.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell14 [0, 1, 6, 0, 3, 0, 8, 0]
      [13, 14, 23, 24, 17, 18, 26, 27, 28] rfl rfl

private theorem cell14_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell14_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell14_check_hints

theorem cell14_check :
    cell14.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 3, 0, 8, 0] witnessGeometryChecked (by decide))
      cell14_check_indexed

private theorem cell15_check_hints : cell15.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell15 [0, 1, 6, 0, 3, 0, 9, 0]
      [13, 14, 23, 24, 17, 18, 29, 30, 31] rfl rfl

private theorem cell15_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell15_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell15_check_hints

theorem cell15_check :
    cell15.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 3, 0, 9, 0] witnessGeometryChecked (by decide))
      cell15_check_indexed

private theorem cell16_check_hints : cell16.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell16 [0, 1, 6, 0, 5, 0, 8, 0]
      [13, 14, 23, 24, 21, 22, 26, 27, 28] rfl rfl

private theorem cell16_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell16_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell16_check_hints

theorem cell16_check :
    cell16.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 5, 0, 8, 0] witnessGeometryChecked (by decide))
      cell16_check_indexed

private theorem cell17_check_hints : cell17.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell17 [0, 1, 6, 0, 5, 0, 9, 0]
      [13, 14, 23, 24, 21, 22, 29, 30, 31] rfl rfl

private theorem cell17_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell17_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell17_check_hints

theorem cell17_check :
    cell17.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 5, 0, 9, 0] witnessGeometryChecked (by decide))
      cell17_check_indexed

private theorem cell18_check_hints : cell18.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell18 [0, 1, 6, 0, 3, 0, 10, 0]
      [13, 14, 23, 24, 17, 18, 32, 33, 34] rfl rfl

private theorem cell18_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell18_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell18_check_hints

theorem cell18_check :
    cell18.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 3, 0, 10, 0] witnessGeometryChecked (by decide))
      cell18_check_indexed

private theorem cell19_check_hints : cell19.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell19 [0, 1, 6, 0, 5, 0, 10, 0]
      [13, 14, 23, 24, 21, 22, 32, 33, 34] rfl rfl

private theorem cell19_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell19_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell19_check_hints

theorem cell19_check :
    cell19.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 5, 0, 10, 0] witnessGeometryChecked (by decide))
      cell19_check_indexed

private theorem cell20_check_hints : cell20.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 19, 20, 0,
     0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell20 [0, 11, 2, 0, 3, 0, 4, 0]
      [35, 14, 15, 16, 17, 18, 19, 20] rfl rfl

private theorem cell20_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell20_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell20_check_hints

theorem cell20_check :
    cell20.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 2, 0, 3, 0, 4, 0] witnessGeometryChecked (by decide))
      cell20_check_indexed

private theorem cell21_check_hints : cell21.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0, 0,
     19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell21 [0, 11, 2, 0, 5, 0, 4, 0]
      [35, 14, 15, 16, 21, 22, 19, 20] rfl rfl

private theorem cell21_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell21_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell21_check_hints

theorem cell21_check :
    cell21.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 2, 0, 5, 0, 4, 0] witnessGeometryChecked (by decide))
      cell21_check_indexed

private theorem cell22_check_hints : cell22.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell22 [0, 11, 6, 0, 3, 0, 4, 0]
      [35, 14, 23, 24, 17, 18, 19, 20] rfl rfl

private theorem cell22_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell22_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell22_check_hints

theorem cell22_check :
    cell22.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 6, 0, 3, 0, 4, 0] witnessGeometryChecked (by decide))
      cell22_check_indexed

private theorem cell23_check_hints : cell23.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell23 [0, 11, 6, 0, 5, 0, 4, 0]
      [35, 14, 23, 24, 21, 22, 19, 20] rfl rfl

private theorem cell23_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell23_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell23_check_hints

theorem cell23_check :
    cell23.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 6, 0, 5, 0, 4, 0] witnessGeometryChecked (by decide))
      cell23_check_indexed

private theorem cell24_check_hints : cell24.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell24 [0, 12, 2, 0, 3, 0, 13, 0]
      [36, 37, 15, 16, 17, 18, 38, 20] rfl rfl

private theorem cell24_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell24_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell24_check_hints

theorem cell24_check :
    cell24.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 2, 0, 3, 0, 13, 0] witnessGeometryChecked (by decide))
      cell24_check_indexed

private theorem cell25_check_hints : cell25.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell25 [0, 12, 2, 0, 5, 0, 13, 0]
      [36, 37, 15, 16, 21, 22, 38, 20] rfl rfl

private theorem cell25_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell25_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell25_check_hints

theorem cell25_check :
    cell25.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 2, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell25_check_indexed

private theorem cell26_check_hints : cell26.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell26 [0, 12, 6, 0, 3, 0, 13, 0]
      [36, 37, 23, 24, 17, 18, 38, 20] rfl rfl

private theorem cell26_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell26_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell26_check_hints

theorem cell26_check :
    cell26.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 6, 0, 3, 0, 13, 0] witnessGeometryChecked (by decide))
      cell26_check_indexed

private theorem cell27_check_hints : cell27.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell27 [0, 12, 6, 0, 5, 0, 13, 0]
      [36, 37, 23, 24, 21, 22, 38, 20] rfl rfl

private theorem cell27_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell27_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell27_check_hints

theorem cell27_check :
    cell27.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 6, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell27_check_indexed

private theorem cell28_check_hints : cell28.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell28 [0, 1, 14, 0, 3, 0, 4, 0]
      [13, 14, 39, 40, 17, 18, 19, 20] rfl rfl

private theorem cell28_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell28_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell28_check_hints

theorem cell28_check :
    cell28.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 3, 0, 4, 0] witnessGeometryChecked (by decide))
      cell28_check_indexed

private theorem cell29_check_hints : cell29.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell29 [0, 1, 14, 0, 5, 0, 4, 0]
      [13, 14, 39, 40, 21, 22, 19, 20] rfl rfl

private theorem cell29_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell29_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell29_check_hints

theorem cell29_check :
    cell29.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 5, 0, 4, 0] witnessGeometryChecked (by decide))
      cell29_check_indexed

private theorem cell30_check_hints : cell30.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell30 [0, 1, 14, 0, 3, 0, 7, 0]
      [13, 14, 39, 40, 17, 18, 25] rfl rfl

private theorem cell30_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell30_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell30_check_hints

theorem cell30_check :
    cell30.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 3, 0, 7, 0] witnessGeometryChecked (by decide))
      cell30_check_indexed

private theorem cell31_check_hints : cell31.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell31 [0, 1, 14, 0, 5, 0, 7, 0]
      [13, 14, 39, 40, 21, 22, 25] rfl rfl

private theorem cell31_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell31_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell31_check_hints

theorem cell31_check :
    cell31.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 5, 0, 7, 0] witnessGeometryChecked (by decide))
      cell31_check_indexed

private theorem cell32_check_hints : cell32.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell32 [0, 1, 14, 0, 3, 0, 8, 0]
      [13, 14, 39, 40, 17, 18, 26, 27, 28] rfl rfl

private theorem cell32_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell32_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell32_check_hints

theorem cell32_check :
    cell32.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 3, 0, 8, 0] witnessGeometryChecked (by decide))
      cell32_check_indexed

private theorem cell33_check_hints : cell33.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell33 [0, 1, 14, 0, 3, 0, 9, 0]
      [13, 14, 39, 40, 17, 18, 29, 30, 31] rfl rfl

private theorem cell33_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell33_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell33_check_hints

theorem cell33_check :
    cell33.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 3, 0, 9, 0] witnessGeometryChecked (by decide))
      cell33_check_indexed

private theorem cell34_check_hints : cell34.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell34 [0, 1, 14, 0, 5, 0, 8, 0]
      [13, 14, 39, 40, 21, 22, 26, 27, 28] rfl rfl

private theorem cell34_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell34_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell34_check_hints

theorem cell34_check :
    cell34.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 5, 0, 8, 0] witnessGeometryChecked (by decide))
      cell34_check_indexed

private theorem cell35_check_hints : cell35.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell35 [0, 1, 14, 0, 5, 0, 9, 0]
      [13, 14, 39, 40, 21, 22, 29, 30, 31] rfl rfl

private theorem cell35_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell35_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell35_check_hints

theorem cell35_check :
    cell35.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 5, 0, 9, 0] witnessGeometryChecked (by decide))
      cell35_check_indexed

private theorem cell36_check_hints : cell36.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell36 [0, 1, 14, 0, 3, 0, 10, 0]
      [13, 14, 39, 40, 17, 18, 32, 33, 34] rfl rfl

private theorem cell36_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell36_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell36_check_hints

theorem cell36_check :
    cell36.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 3, 0, 10, 0] witnessGeometryChecked (by decide))
      cell36_check_indexed

private theorem cell37_check_hints : cell37.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell37 [0, 1, 14, 0, 5, 0, 10, 0]
      [13, 14, 39, 40, 21, 22, 32, 33, 34] rfl rfl

private theorem cell37_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell37_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell37_check_hints

theorem cell37_check :
    cell37.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 5, 0, 10, 0] witnessGeometryChecked (by decide))
      cell37_check_indexed

private theorem cell38_check_hints : cell38.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12,
     18], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell38 [0, 11, 14, 0, 3, 0, 4, 0]
      [35, 14, 39, 40, 17, 18, 19, 20] rfl rfl

private theorem cell38_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell38_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell38_check_hints

theorem cell38_check :
    cell38.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 14, 0, 3, 0, 4, 0] witnessGeometryChecked (by decide))
      cell38_check_indexed

private theorem cell39_check_hints : cell39.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell39 [0, 11, 14, 0, 5, 0, 4, 0]
      [35, 14, 39, 40, 21, 22, 19, 20] rfl rfl

private theorem cell39_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell39_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell39_check_hints

theorem cell39_check :
    cell39.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 14, 0, 5, 0, 4, 0] witnessGeometryChecked (by decide))
      cell39_check_indexed

private theorem cell40_check_hints : cell40.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell40 [0, 12, 14, 0, 3, 0, 13, 0]
      [36, 37, 39, 40, 17, 18, 38, 20] rfl rfl

private theorem cell40_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell40_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell40_check_hints

theorem cell40_check :
    cell40.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 14, 0, 3, 0, 13, 0] witnessGeometryChecked (by decide))
      cell40_check_indexed

private theorem cell41_check_hints : cell41.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell41 [0, 12, 14, 0, 5, 0, 13, 0]
      [36, 37, 39, 40, 21, 22, 38, 20] rfl rfl

private theorem cell41_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell41_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell41_check_hints

theorem cell41_check :
    cell41.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 14, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell41_check_indexed

private theorem cell42_check_hints : cell42.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 13, 19,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell42 [0, 15, 2, 0, 3, 0, 16, 0]
      [41, 42, 15, 16, 17, 18, 38] rfl rfl

private theorem cell42_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell42_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell42_check_hints

theorem cell42_check :
    cell42.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 3, 0, 16, 0] witnessGeometryChecked (by decide))
      cell42_check_indexed

private theorem cell43_check_hints : cell43.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell43 [0, 15, 6, 0, 3, 0, 16, 0]
      [41, 42, 23, 24, 17, 18, 38] rfl rfl

private theorem cell43_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell43_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell43_check_hints

theorem cell43_check :
    cell43.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 3, 0, 16, 0] witnessGeometryChecked (by decide))
      cell43_check_indexed

private theorem cell44_check_hints : cell44.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell44 [0, 15, 14, 0, 3, 0, 16, 0]
      [41, 42, 39, 40, 17, 18, 38] rfl rfl

private theorem cell44_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell44_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell44_check_hints

theorem cell44_check :
    cell44.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 3, 0, 16, 0] witnessGeometryChecked (by decide))
      cell44_check_indexed

private theorem cell45_check_hints : cell45.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 13, 19,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell45 [0, 15, 2, 0, 3, 0, 17, 0]
      [41, 42, 15, 16, 17, 18, 43] rfl rfl

private theorem cell45_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell45_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell45_check_hints

theorem cell45_check :
    cell45.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 3, 0, 17, 0] witnessGeometryChecked (by decide))
      cell45_check_indexed

private theorem cell46_check_hints : cell46.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell46 [0, 15, 6, 0, 3, 0, 17, 0]
      [41, 42, 23, 24, 17, 18, 43] rfl rfl

private theorem cell46_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell46_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell46_check_hints

theorem cell46_check :
    cell46.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 3, 0, 17, 0] witnessGeometryChecked (by decide))
      cell46_check_indexed

private theorem cell47_check_hints : cell47.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell47 [0, 15, 14, 0, 3, 0, 17, 0]
      [41, 42, 39, 40, 17, 18, 43] rfl rfl

private theorem cell47_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell47_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell47_check_hints

theorem cell47_check :
    cell47.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 3, 0, 17, 0] witnessGeometryChecked (by decide))
      cell47_check_indexed

private theorem cell48_check_hints : cell48.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [19, 20, 0, 0,
     21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell48 [0, 15, 2, 0, 3, 0, 18, 0]
      [41, 42, 15, 16, 17, 18, 44, 45, 28] rfl rfl

private theorem cell48_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell48_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell48_check_hints

theorem cell48_check :
    cell48.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 3, 0, 18, 0] witnessGeometryChecked (by decide))
      cell48_check_indexed

private theorem cell49_check_hints : cell49.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell49 [0, 15, 6, 0, 3, 0, 18, 0]
      [41, 42, 23, 24, 17, 18, 44, 45, 28] rfl rfl

private theorem cell49_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell49_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell49_check_hints

theorem cell49_check :
    cell49.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 3, 0, 18, 0] witnessGeometryChecked (by decide))
      cell49_check_indexed

private theorem cell50_check_hints : cell50.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell50 [0, 15, 14, 0, 3, 0, 18, 0]
      [41, 42, 39, 40, 17, 18, 44, 45, 28] rfl rfl

private theorem cell50_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell50_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell50_check_hints

theorem cell50_check :
    cell50.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 3, 0, 18, 0] witnessGeometryChecked (by decide))
      cell50_check_indexed

private theorem cell51_check_hints : cell51.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [19, 20, 0, 0,
     0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell51 [0, 15, 2, 0, 3, 0, 19, 0]
      [41, 42, 15, 16, 17, 18, 46, 47, 34] rfl rfl

private theorem cell51_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell51_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell51_check_hints

theorem cell51_check :
    cell51.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 3, 0, 19, 0] witnessGeometryChecked (by decide))
      cell51_check_indexed

private theorem cell52_check_hints : cell52.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell52 [0, 15, 6, 0, 3, 0, 19, 0]
      [41, 42, 23, 24, 17, 18, 46, 47, 34] rfl rfl

private theorem cell52_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell52_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell52_check_hints

theorem cell52_check :
    cell52.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 3, 0, 19, 0] witnessGeometryChecked (by decide))
      cell52_check_indexed

private theorem cell53_check_hints : cell53.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell53 [0, 15, 14, 0, 3, 0, 19, 0]
      [41, 42, 39, 40, 17, 18, 46, 47, 34] rfl rfl

private theorem cell53_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell53_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell53_check_hints

theorem cell53_check :
    cell53.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 3, 0, 19, 0] witnessGeometryChecked (by decide))
      cell53_check_indexed

private theorem cell54_check_hints : cell54.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 0, 0,
     19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell54 [0, 15, 2, 0, 3, 0, 20, 0]
      [41, 42, 15, 16, 17, 18, 48, 49, 50] rfl rfl

private theorem cell54_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell54_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell54_check_hints

theorem cell54_check :
    cell54.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 3, 0, 20, 0] witnessGeometryChecked (by decide))
      cell54_check_indexed

private theorem cell55_check_hints : cell55.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell55 [0, 15, 6, 0, 3, 0, 20, 0]
      [41, 42, 23, 24, 17, 18, 48, 49, 50] rfl rfl

private theorem cell55_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell55_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell55_check_hints

theorem cell55_check :
    cell55.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 3, 0, 20, 0] witnessGeometryChecked (by decide))
      cell55_check_indexed

private theorem cell56_check_hints : cell56.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell56 [0, 15, 14, 0, 3, 0, 20, 0]
      [41, 42, 39, 40, 17, 18, 48, 49, 50] rfl rfl

private theorem cell56_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell56_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell56_check_hints

theorem cell56_check :
    cell56.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 3, 0, 20, 0] witnessGeometryChecked (by decide))
      cell56_check_indexed

private theorem cell57_check_hints : cell57.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12, 12, 18], [], [0, 0, 19, 20,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell57 [0, 21, 2, 0, 3, 0, 22, 0]
      [51, 42, 15, 16, 17, 18, 52, 38] rfl rfl

private theorem cell57_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell57_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell57_check_hints

theorem cell57_check :
    cell57.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 2, 0, 3, 0, 22, 0] witnessGeometryChecked (by decide))
      cell57_check_indexed

private theorem cell58_check_hints : cell58.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell58 [0, 21, 6, 0, 3, 0, 22, 0]
      [51, 42, 23, 24, 17, 18, 52, 38] rfl rfl

private theorem cell58_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell58_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell58_check_hints

theorem cell58_check :
    cell58.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 6, 0, 3, 0, 22, 0] witnessGeometryChecked (by decide))
      cell58_check_indexed

private theorem cell59_check_hints : cell59.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 12,
     12, 18], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell59 [0, 21, 14, 0, 3, 0, 22, 0]
      [51, 42, 39, 40, 17, 18, 52, 38] rfl rfl

private theorem cell59_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell59_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell59_check_hints

theorem cell59_check :
    cell59.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 14, 0, 3, 0, 22, 0] witnessGeometryChecked (by decide))
      cell59_check_indexed

private theorem cell60_check_hints : cell60.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20, 20, 21]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell60 [0, 15, 2, 0, 5, 0, 23, 0]
      [41, 42, 15, 16, 21, 22, 53, 54, 55] rfl rfl

private theorem cell60_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell60_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell60_check_hints

theorem cell60_check :
    cell60.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 5, 0, 23, 0] witnessGeometryChecked (by decide))
      cell60_check_indexed

private theorem cell61_check_hints : cell61.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell61 [0, 15, 2, 0, 5, 0, 13, 0]
      [41, 42, 15, 16, 21, 22, 38, 20] rfl rfl

private theorem cell61_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell61_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell61_check_hints

theorem cell61_check :
    cell61.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell61_check_indexed

private theorem cell62_check_hints : cell62.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell62 [0, 15, 2, 0, 5, 0, 17, 0]
      [41, 42, 15, 16, 21, 22, 43] rfl rfl

private theorem cell62_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell62_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell62_check_hints

theorem cell62_check :
    cell62.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 5, 0, 17, 0] witnessGeometryChecked (by decide))
      cell62_check_indexed

private theorem cell63_check_hints : cell63.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [19,
     20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell63 [0, 15, 2, 0, 5, 0, 18, 0]
      [41, 42, 15, 16, 21, 22, 44, 45, 28] rfl rfl

private theorem cell63_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell63_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell63_check_hints

theorem cell63_check :
    cell63.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 5, 0, 18, 0] witnessGeometryChecked (by decide))
      cell63_check_indexed

private theorem cell64_check_hints : cell64.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [19,
     20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell64 [0, 15, 2, 0, 5, 0, 19, 0]
      [41, 42, 15, 16, 21, 22, 46, 47, 34] rfl rfl

private theorem cell64_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell64_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell64_check_hints

theorem cell64_check :
    cell64.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 5, 0, 19, 0] witnessGeometryChecked (by decide))
      cell64_check_indexed

private theorem cell65_check_hints : cell65.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell65 [0, 15, 2, 0, 5, 0, 20, 0]
      [41, 42, 15, 16, 21, 22, 48, 49, 50] rfl rfl

private theorem cell65_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell65_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell65_check_hints

theorem cell65_check :
    cell65.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 5, 0, 20, 0] witnessGeometryChecked (by decide))
      cell65_check_indexed

private theorem cell66_check_hints : cell66.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20, 20, 21]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell66 [0, 15, 14, 0, 5, 0, 23, 0]
      [41, 42, 39, 40, 21, 22, 53, 54, 55] rfl rfl

private theorem cell66_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell66_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell66_check_hints

theorem cell66_check :
    cell66.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 5, 0, 23, 0] witnessGeometryChecked (by decide))
      cell66_check_indexed

private theorem cell67_check_hints : cell67.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell67 [0, 15, 14, 0, 5, 0, 13, 0]
      [41, 42, 39, 40, 21, 22, 38, 20] rfl rfl

private theorem cell67_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell67_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell67_check_hints

theorem cell67_check :
    cell67.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell67_check_indexed

private theorem cell68_check_hints : cell68.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell68 [0, 15, 14, 0, 5, 0, 17, 0]
      [41, 42, 39, 40, 21, 22, 43] rfl rfl

private theorem cell68_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell68_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell68_check_hints

theorem cell68_check :
    cell68.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 5, 0, 17, 0] witnessGeometryChecked (by decide))
      cell68_check_indexed

private theorem cell69_check_hints : cell69.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell69 [0, 15, 14, 0, 5, 0, 18, 0]
      [41, 42, 39, 40, 21, 22, 44, 45, 28] rfl rfl

private theorem cell69_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell69_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell69_check_hints

theorem cell69_check :
    cell69.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 5, 0, 18, 0] witnessGeometryChecked (by decide))
      cell69_check_indexed

private theorem cell70_check_hints : cell70.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell70 [0, 15, 14, 0, 5, 0, 19, 0]
      [41, 42, 39, 40, 21, 22, 46, 47, 34] rfl rfl

private theorem cell70_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell70_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell70_check_hints

theorem cell70_check :
    cell70.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 5, 0, 19, 0] witnessGeometryChecked (by decide))
      cell70_check_indexed

private theorem cell71_check_hints : cell71.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell71 [0, 15, 14, 0, 5, 0, 20, 0]
      [41, 42, 39, 40, 21, 22, 48, 49, 50] rfl rfl

private theorem cell71_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell71_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell71_check_hints

theorem cell71_check :
    cell71.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 5, 0, 20, 0] witnessGeometryChecked (by decide))
      cell71_check_indexed

private theorem cell72_check_hints : cell72.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell72 [0, 21, 2, 0, 5, 0, 13, 0]
      [51, 42, 15, 16, 21, 22, 38, 20] rfl rfl

private theorem cell72_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell72_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell72_check_hints

theorem cell72_check :
    cell72.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 2, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell72_check_indexed

private theorem cell73_check_hints : cell73.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell73 [0, 21, 14, 0, 5, 0, 13, 0]
      [51, 42, 39, 40, 21, 22, 38, 20] rfl rfl

private theorem cell73_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell73_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell73_check_hints

theorem cell73_check :
    cell73.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 14, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell73_check_indexed

private theorem cell74_check_hints : cell74.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20, 20, 21]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell74 [0, 15, 6, 0, 5, 0, 23, 0]
      [41, 42, 23, 24, 21, 22, 53, 54, 55] rfl rfl

private theorem cell74_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell74_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell74_check_hints

theorem cell74_check :
    cell74.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 5, 0, 23, 0] witnessGeometryChecked (by decide))
      cell74_check_indexed

private theorem cell75_check_hints : cell75.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell75 [0, 15, 6, 0, 5, 0, 13, 0]
      [41, 42, 23, 24, 21, 22, 38, 20] rfl rfl

private theorem cell75_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell75_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell75_check_hints

theorem cell75_check :
    cell75.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell75_check_indexed

private theorem cell76_check_hints : cell76.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell76 [0, 15, 6, 0, 5, 0, 17, 0]
      [41, 42, 23, 24, 21, 22, 43] rfl rfl

private theorem cell76_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell76_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell76_check_hints

theorem cell76_check :
    cell76.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 5, 0, 17, 0] witnessGeometryChecked (by decide))
      cell76_check_indexed

private theorem cell77_check_hints : cell77.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell77 [0, 15, 6, 0, 5, 0, 18, 0]
      [41, 42, 23, 24, 21, 22, 44, 45, 28] rfl rfl

private theorem cell77_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell77_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell77_check_hints

theorem cell77_check :
    cell77.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 5, 0, 18, 0] witnessGeometryChecked (by decide))
      cell77_check_indexed

private theorem cell78_check_hints : cell78.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell78 [0, 15, 6, 0, 5, 0, 19, 0]
      [41, 42, 23, 24, 21, 22, 46, 47, 34] rfl rfl

private theorem cell78_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell78_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell78_check_hints

theorem cell78_check :
    cell78.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 5, 0, 19, 0] witnessGeometryChecked (by decide))
      cell78_check_indexed

private theorem cell79_check_hints : cell79.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell79 [0, 15, 6, 0, 5, 0, 20, 0]
      [41, 42, 23, 24, 21, 22, 48, 49, 50] rfl rfl

private theorem cell79_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell79_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell79_check_hints

theorem cell79_check :
    cell79.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 5, 0, 20, 0] witnessGeometryChecked (by decide))
      cell79_check_indexed

private theorem cell80_check_hints : cell80.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell80 [0, 21, 6, 0, 5, 0, 13, 0]
      [51, 42, 23, 24, 21, 22, 38, 20] rfl rfl

private theorem cell80_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell80_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell80_check_hints

theorem cell80_check :
    cell80.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 6, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell80_check_indexed

private theorem cell81_check_hints : cell81.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell81 [0, 15, 2, 0, 5, 0, 16, 0]
      [41, 42, 15, 16, 21, 22, 38] rfl rfl

private theorem cell81_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell81_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell81_check_hints

theorem cell81_check :
    cell81.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 5, 0, 16, 0] witnessGeometryChecked (by decide))
      cell81_check_indexed

private theorem cell82_check_hints : cell82.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell82 [0, 15, 6, 0, 5, 0, 16, 0]
      [41, 42, 23, 24, 21, 22, 38] rfl rfl

private theorem cell82_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell82_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell82_check_hints

theorem cell82_check :
    cell82.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 5, 0, 16, 0] witnessGeometryChecked (by decide))
      cell82_check_indexed

private theorem cell83_check_hints : cell83.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 18, 9], [], [0,
     0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell83 [0, 21, 2, 0, 5, 0, 22, 0]
      [51, 42, 15, 16, 21, 22, 52, 38] rfl rfl

private theorem cell83_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell83_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell83_check_hints

theorem cell83_check :
    cell83.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 2, 0, 5, 0, 22, 0] witnessGeometryChecked (by decide))
      cell83_check_indexed

private theorem cell84_check_hints : cell84.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell84 [0, 21, 6, 0, 5, 0, 22, 0]
      [51, 42, 23, 24, 21, 22, 52, 38] rfl rfl

private theorem cell84_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell84_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell84_check_hints

theorem cell84_check :
    cell84.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 6, 0, 5, 0, 22, 0] witnessGeometryChecked (by decide))
      cell84_check_indexed

private theorem cell85_check_hints : cell85.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell85 [0, 15, 14, 0, 5, 0, 16, 0]
      [41, 42, 39, 40, 21, 22, 38] rfl rfl

private theorem cell85_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell85_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell85_check_hints

theorem cell85_check :
    cell85.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 5, 0, 16, 0] witnessGeometryChecked (by decide))
      cell85_check_indexed

private theorem cell86_check_hints : cell86.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
     17, 0, 0, 18, 9], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell86 [0, 21, 14, 0, 5, 0, 22, 0]
      [51, 42, 39, 40, 21, 22, 52, 38] rfl rfl

private theorem cell86_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell86_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell86_check_hints

theorem cell86_check :
    cell86.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 14, 0, 5, 0, 22, 0] witnessGeometryChecked (by decide))
      cell86_check_indexed

private theorem cell87_check_hints : cell87.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [], [0, 0,
     19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell87 [0, 1, 2, 0, 24, 0, 4, 0]
      [13, 14, 15, 16, 56, 57, 19, 20] rfl rfl

private theorem cell87_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell87_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell87_check_hints

theorem cell87_check :
    cell87.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 24, 0, 4, 0] witnessGeometryChecked (by decide))
      cell87_check_indexed

private theorem cell88_check_hints : cell88.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [], [0, 0,
     13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell88 [0, 1, 2, 0, 24, 0, 7, 0]
      [13, 14, 15, 16, 56, 57, 25] rfl rfl

private theorem cell88_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell88_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell88_check_hints

theorem cell88_check :
    cell88.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 24, 0, 7, 0] witnessGeometryChecked (by decide))
      cell88_check_indexed

private theorem cell89_check_hints : cell89.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [], [19,
     20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell89 [0, 1, 2, 0, 24, 0, 8, 0]
      [13, 14, 15, 16, 56, 57, 26, 27, 28] rfl rfl

private theorem cell89_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell89_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell89_check_hints

theorem cell89_check :
    cell89.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 24, 0, 8, 0] witnessGeometryChecked (by decide))
      cell89_check_indexed

private theorem cell90_check_hints : cell90.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [], [0, 0,
     0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell90 [0, 1, 2, 0, 24, 0, 9, 0]
      [13, 14, 15, 16, 56, 57, 29, 30, 31] rfl rfl

private theorem cell90_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell90_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell90_check_hints

theorem cell90_check :
    cell90.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 24, 0, 9, 0] witnessGeometryChecked (by decide))
      cell90_check_indexed

private theorem cell91_check_hints : cell91.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [], [19,
     20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell91 [0, 1, 2, 0, 24, 0, 10, 0]
      [13, 14, 15, 16, 56, 57, 32, 33, 34] rfl rfl

private theorem cell91_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell91_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell91_check_hints

theorem cell91_check :
    cell91.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 2, 0, 24, 0, 10, 0] witnessGeometryChecked (by decide))
      cell91_check_indexed

private theorem cell92_check_hints : cell92.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11, 16],
     [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [], [0, 0,
     19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell92 [0, 11, 2, 0, 24, 0, 4, 0]
      [35, 14, 15, 16, 56, 57, 19, 20] rfl rfl

private theorem cell92_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell92_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell92_check_hints

theorem cell92_check :
    cell92.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 2, 0, 24, 0, 4, 0] witnessGeometryChecked (by decide))
      cell92_check_indexed

private theorem cell93_check_hints : cell93.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell93 [0, 12, 2, 0, 24, 0, 13, 0]
      [36, 37, 15, 16, 56, 57, 38, 20] rfl rfl

private theorem cell93_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell93_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell93_check_hints

theorem cell93_check :
    cell93.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 2, 0, 24, 0, 13, 0] witnessGeometryChecked (by decide))
      cell93_check_indexed

private theorem cell94_check_hints : cell94.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell94 [0, 1, 14, 0, 24, 0, 4, 0]
      [13, 14, 39, 40, 56, 57, 19, 20] rfl rfl

private theorem cell94_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell94_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell94_check_hints

theorem cell94_check :
    cell94.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 24, 0, 4, 0] witnessGeometryChecked (by decide))
      cell94_check_indexed

private theorem cell95_check_hints : cell95.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell95 [0, 1, 14, 0, 24, 0, 7, 0]
      [13, 14, 39, 40, 56, 57, 25] rfl rfl

private theorem cell95_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell95_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell95_check_hints

theorem cell95_check :
    cell95.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 24, 0, 7, 0] witnessGeometryChecked (by decide))
      cell95_check_indexed

private theorem cell96_check_hints : cell96.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell96 [0, 1, 14, 0, 24, 0, 8, 0]
      [13, 14, 39, 40, 56, 57, 26, 27, 28] rfl rfl

private theorem cell96_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell96_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell96_check_hints

theorem cell96_check :
    cell96.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 24, 0, 8, 0] witnessGeometryChecked (by decide))
      cell96_check_indexed

private theorem cell97_check_hints : cell97.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell97 [0, 1, 14, 0, 24, 0, 9, 0]
      [13, 14, 39, 40, 56, 57, 29, 30, 31] rfl rfl

private theorem cell97_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell97_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell97_check_hints

theorem cell97_check :
    cell97.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 24, 0, 9, 0] witnessGeometryChecked (by decide))
      cell97_check_indexed

private theorem cell98_check_hints : cell98.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell98 [0, 1, 14, 0, 24, 0, 10, 0]
      [13, 14, 39, 40, 56, 57, 32, 33, 34] rfl rfl

private theorem cell98_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell98_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell98_check_hints

theorem cell98_check :
    cell98.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 14, 0, 24, 0, 10, 0] witnessGeometryChecked (by decide))
      cell98_check_indexed

private theorem cell99_check_hints : cell99.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell99 [0, 11, 14, 0, 24, 0, 13, 0]
      [35, 14, 39, 40, 56, 57, 38, 20] rfl rfl

private theorem cell99_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell99_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell99_check_hints

theorem cell99_check :
    cell99.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 14, 0, 24, 0, 13, 0] witnessGeometryChecked (by decide))
      cell99_check_indexed

private theorem cell100_check_hints : cell100.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell100 [0, 12, 14, 0, 24, 0, 13, 0]
      [36, 37, 39, 40, 56, 57, 38, 20] rfl rfl

private theorem cell100_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell100_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell100_check_hints

theorem cell100_check :
    cell100.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 14, 0, 24, 0, 13, 0] witnessGeometryChecked (by decide))
      cell100_check_indexed

private theorem cell101_check_hints : cell101.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell101 [0, 11, 14, 0, 5, 0, 13, 0]
      [35, 14, 39, 40, 21, 22, 38, 20] rfl rfl

private theorem cell101_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell101_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell101_check_hints

theorem cell101_check :
    cell101.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 14, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell101_check_indexed

private theorem cell102_check_hints : cell102.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell102 [0, 1, 6, 0, 24, 0, 4, 0]
      [13, 14, 23, 24, 56, 57, 19, 20] rfl rfl

private theorem cell102_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell102_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell102_check_hints

theorem cell102_check :
    cell102.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 24, 0, 4, 0] witnessGeometryChecked (by decide))
      cell102_check_indexed

private theorem cell103_check_hints : cell103.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell103 [0, 1, 6, 0, 24, 0, 7, 0]
      [13, 14, 23, 24, 56, 57, 25] rfl rfl

private theorem cell103_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell103_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell103_check_hints

theorem cell103_check :
    cell103.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 24, 0, 7, 0] witnessGeometryChecked (by decide))
      cell103_check_indexed

private theorem cell104_check_hints : cell104.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell104 [0, 1, 6, 0, 24, 0, 8, 0]
      [13, 14, 23, 24, 56, 57, 26, 27, 28] rfl rfl

private theorem cell104_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell104_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell104_check_hints

theorem cell104_check :
    cell104.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 24, 0, 8, 0] witnessGeometryChecked (by decide))
      cell104_check_indexed

private theorem cell105_check_hints : cell105.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell105 [0, 1, 6, 0, 24, 0, 9, 0]
      [13, 14, 23, 24, 56, 57, 29, 30, 31] rfl rfl

private theorem cell105_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell105_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell105_check_hints

theorem cell105_check :
    cell105.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 24, 0, 9, 0] witnessGeometryChecked (by decide))
      cell105_check_indexed

private theorem cell106_check_hints : cell106.certificate.checkClosedRowsAtHints 4
    [[], [13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell106 [0, 1, 6, 0, 24, 0, 10, 0]
      [13, 14, 23, 24, 56, 57, 32, 33, 34] rfl rfl

private theorem cell106_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell106_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell106_check_hints

theorem cell106_check :
    cell106.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 6, 0, 24, 0, 10, 0] witnessGeometryChecked (by decide))
      cell106_check_indexed

private theorem cell107_check_hints : cell107.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell107 [0, 11, 6, 0, 24, 0, 4, 0]
      [35, 14, 23, 24, 56, 57, 19, 20] rfl rfl

private theorem cell107_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell107_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell107_check_hints

theorem cell107_check :
    cell107.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 6, 0, 24, 0, 4, 0] witnessGeometryChecked (by decide))
      cell107_check_indexed

private theorem cell108_check_hints : cell108.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0,
     0, 0, 18, 10], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell108 [0, 11, 14, 0, 24, 0, 4, 0]
      [35, 14, 39, 40, 56, 57, 19, 20] rfl rfl

private theorem cell108_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell108_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell108_check_hints

theorem cell108_check :
    cell108.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 14, 0, 24, 0, 4, 0] witnessGeometryChecked (by decide))
      cell108_check_indexed

private theorem cell109_check_hints : cell109.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 2, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell109 [0, 12, 6, 0, 24, 0, 13, 0]
      [36, 37, 23, 24, 56, 57, 38, 20] rfl rfl

private theorem cell109_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell109_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell109_check_hints

theorem cell109_check :
    cell109.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 12, 6, 0, 24, 0, 13, 0] witnessGeometryChecked (by decide))
      cell109_check_indexed

private theorem cell110_check_hints : cell110.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17,
     0, 0, 18, 9], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell110 [0, 11, 6, 0, 5, 0, 13, 0]
      [35, 14, 23, 24, 21, 22, 38, 20] rfl rfl

private theorem cell110_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell110_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell110_check_hints

theorem cell110_check :
    cell110.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 6, 0, 5, 0, 13, 0] witnessGeometryChecked (by decide))
      cell110_check_indexed

private theorem cell111_check_hints : cell111.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20, 20, 21]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell111 [0, 15, 2, 0, 24, 0, 23, 0]
      [41, 42, 15, 16, 56, 57, 53, 54, 55] rfl rfl

private theorem cell111_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell111_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell111_check_hints

theorem cell111_check :
    cell111.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 24, 0, 23, 0] witnessGeometryChecked (by decide))
      cell111_check_indexed

private theorem cell112_check_hints : cell112.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell112 [0, 15, 2, 0, 24, 0, 13, 0]
      [41, 42, 15, 16, 56, 57, 38, 20] rfl rfl

private theorem cell112_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell112_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell112_check_hints

theorem cell112_check :
    cell112.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 24, 0, 13, 0] witnessGeometryChecked (by decide))
      cell112_check_indexed

private theorem cell113_check_hints : cell113.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell113 [0, 15, 2, 0, 24, 0, 17, 0]
      [41, 42, 15, 16, 56, 57, 43] rfl rfl

private theorem cell113_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell113_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell113_check_hints

theorem cell113_check :
    cell113.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 24, 0, 17, 0] witnessGeometryChecked (by decide))
      cell113_check_indexed

private theorem cell114_check_hints : cell114.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell114 [0, 15, 2, 0, 24, 0, 18, 0]
      [41, 42, 15, 16, 56, 57, 44, 45, 28] rfl rfl

private theorem cell114_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell114_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell114_check_hints

theorem cell114_check :
    cell114.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 24, 0, 18, 0] witnessGeometryChecked (by decide))
      cell114_check_indexed

private theorem cell115_check_hints : cell115.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell115 [0, 15, 2, 0, 24, 0, 19, 0]
      [41, 42, 15, 16, 56, 57, 46, 47, 34] rfl rfl

private theorem cell115_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell115_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell115_check_hints

theorem cell115_check :
    cell115.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 24, 0, 19, 0] witnessGeometryChecked (by decide))
      cell115_check_indexed

private theorem cell116_check_hints : cell116.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell116 [0, 15, 2, 0, 24, 0, 20, 0]
      [41, 42, 15, 16, 56, 57, 48, 49, 50] rfl rfl

private theorem cell116_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell116_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell116_check_hints

theorem cell116_check :
    cell116.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 24, 0, 20, 0] witnessGeometryChecked (by decide))
      cell116_check_indexed

private theorem cell117_check_hints : cell117.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 1, 1, 20]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell117 [0, 21, 2, 0, 24, 0, 13, 0]
      [51, 42, 15, 16, 56, 57, 38, 20] rfl rfl

private theorem cell117_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell117_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell117_check_hints

theorem cell117_check :
    cell117.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 2, 0, 24, 0, 13, 0] witnessGeometryChecked (by decide))
      cell117_check_indexed

private theorem cell118_check_hints : cell118.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 11, 11,
     16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10, 0, 0, 0, 0, 18, 10], [],
     [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell118 [0, 15, 2, 0, 24, 0, 16, 0]
      [41, 42, 15, 16, 56, 57, 38] rfl rfl

private theorem cell118_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell118_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell118_check_hints

theorem cell118_check :
    cell118.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 2, 0, 24, 0, 16, 0] witnessGeometryChecked (by decide))
      cell118_check_indexed

private theorem cell119_check_hints : cell119.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell119 [0, 15, 6, 0, 24, 0, 16, 0]
      [41, 42, 23, 24, 56, 57, 38] rfl rfl

private theorem cell119_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell119_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell119_check_hints

theorem cell119_check :
    cell119.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 24, 0, 16, 0] witnessGeometryChecked (by decide))
      cell119_check_indexed

private theorem cell120_check_hints : cell120.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell120 [0, 15, 6, 0, 24, 0, 17, 0]
      [41, 42, 23, 24, 56, 57, 43] rfl rfl

private theorem cell120_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell120_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell120_check_hints

theorem cell120_check :
    cell120.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 24, 0, 17, 0] witnessGeometryChecked (by decide))
      cell120_check_indexed

private theorem cell121_check_hints : cell121.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell121 [0, 15, 6, 0, 24, 0, 18, 0]
      [41, 42, 23, 24, 56, 57, 44, 45, 28] rfl rfl

private theorem cell121_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell121_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell121_check_hints

theorem cell121_check :
    cell121.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 24, 0, 18, 0] witnessGeometryChecked (by decide))
      cell121_check_indexed

private theorem cell122_check_hints : cell122.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell122 [0, 15, 6, 0, 24, 0, 19, 0]
      [41, 42, 23, 24, 56, 57, 46, 47, 34] rfl rfl

private theorem cell122_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell122_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell122_check_hints

theorem cell122_check :
    cell122.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 24, 0, 19, 0] witnessGeometryChecked (by decide))
      cell122_check_indexed

private theorem cell123_check_hints : cell123.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell123 [0, 15, 6, 0, 24, 0, 20, 0]
      [41, 42, 23, 24, 56, 57, 48, 49, 50] rfl rfl

private theorem cell123_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell123_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell123_check_hints

theorem cell123_check :
    cell123.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 6, 0, 24, 0, 20, 0] witnessGeometryChecked (by decide))
      cell123_check_indexed

private theorem cell124_check_hints : cell124.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 15, 6, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 6, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell124 [0, 21, 6, 0, 24, 0, 22, 0]
      [51, 42, 23, 24, 56, 57, 52, 38] rfl rfl

private theorem cell124_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell124_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell124_check_hints

theorem cell124_check :
    cell124.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 6, 0, 24, 0, 22, 0] witnessGeometryChecked (by decide))
      cell124_check_indexed

private theorem cell125_check_hints : cell125.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell125 [0, 15, 14, 0, 24, 0, 16, 0]
      [41, 42, 39, 40, 56, 57, 38] rfl rfl

private theorem cell125_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell125_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell125_check_hints

theorem cell125_check :
    cell125.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 24, 0, 16, 0] witnessGeometryChecked (by decide))
      cell125_check_indexed

private theorem cell126_check_hints : cell126.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell126 [0, 15, 14, 0, 24, 0, 17, 0]
      [41, 42, 39, 40, 56, 57, 43] rfl rfl

private theorem cell126_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell126_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell126_check_hints

theorem cell126_check :
    cell126.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 24, 0, 17, 0] witnessGeometryChecked (by decide))
      cell126_check_indexed

private theorem cell127_check_hints : cell127.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [19, 20, 0, 0, 21, 4, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell127 [0, 15, 14, 0, 24, 0, 18, 0]
      [41, 42, 39, 40, 56, 57, 44, 45, 28] rfl rfl

private theorem cell127_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell127_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell127_check_hints

theorem cell127_check :
    cell127.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 24, 0, 18, 0] witnessGeometryChecked (by decide))
      cell127_check_indexed

private theorem cell128_check_hints : cell128.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [19, 20, 0, 0, 0, 0, 21, 3, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell128 [0, 15, 14, 0, 24, 0, 19, 0]
      [41, 42, 39, 40, 56, 57, 46, 47, 34] rfl rfl

private theorem cell128_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell128_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell128_check_hints

theorem cell128_check :
    cell128.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 24, 0, 19, 0] witnessGeometryChecked (by decide))
      cell128_check_indexed

private theorem cell129_check_hints : cell129.certificate.checkClosedRowsAtHints 4
    [[], [13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 0, 0, 19, 20, 21, 20, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell129 [0, 15, 14, 0, 24, 0, 20, 0]
      [41, 42, 39, 40, 56, 57, 48, 49, 50] rfl rfl

private theorem cell129_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell129_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell129_check_hints

theorem cell129_check :
    cell129.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 14, 0, 24, 0, 20, 0] witnessGeometryChecked (by decide))
      cell129_check_indexed

private theorem cell130_check_hints : cell130.certificate.checkClosedRowsAtHints 4
    [[], [0, 0, 13, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 5, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 10,
     0, 0, 0, 0, 18, 10], [], [0, 0, 19, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14]] = true := by
  as_aux_lemma =>
    exact checkCellUsingSparseWitnessCodes cell130 [0, 21, 14, 0, 24, 0, 22, 0]
      [51, 42, 39, 40, 56, 57, 52, 38] rfl rfl

private theorem cell130_check_indexed :
    type_of% (CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell130_check_hints) := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_of_checkClosedRowsAtHints cell130_check_hints

theorem cell130_check :
    cell130.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row14Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 21, 14, 0, 24, 0, 22, 0] witnessGeometryChecked (by decide))
      cell130_check_indexed

theorem splitForm0 : splitForms.getD 0 0 = aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1] := by rfl

theorem splitForm1 : splitForms.getD 1 0 = aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0] := by rfl

theorem splitForm2 : splitForms.getD 2 0 = aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0] := by rfl

theorem splitForm3 : splitForms.getD 3 0 = aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] := by rfl

theorem splitForm4 : splitForms.getD 4 0 = aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by rfl

theorem splitForm5 : splitForms.getD 5 0 = aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by rfl

theorem splitForm6 : splitForms.getD 6 0 = aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0] := by rfl

theorem splitForm7 : splitForms.getD 7 0 = aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by rfl

theorem splitForm8 : splitForms.getD 8 0 = aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl

theorem splitForm9 : splitForms.getD 9 0 = aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1] := by rfl

theorem splitForm10 : splitForms.getD 10 0 = aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm11 : splitForms.getD 11 0 = aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm12 : splitForms.getD 12 0 = aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm13 : splitForms.getD 13 0 = aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm14 :
    splitForms.getD 14 0 = aff [0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm15 : splitForms.getD 15 0 = aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0] := by rfl

theorem splitForm16 : splitForms.getD 16 0 = aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0] := by rfl

theorem splitForm17 : splitForms.getD 17 0 = aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0] := by rfl

theorem splitForm18 : splitForms.getD 18 0 = aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1] := by rfl

theorem splitForm19 : splitForms.getD 19 0 = aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0] := by rfl

theorem splitForm20 : splitForms.getD 20 0 = aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0] := by rfl

theorem splitForm21 :
    splitForms.getD 21 0 = aff [0, 1, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0] := by rfl

theorem splitForm22 : splitForms.getD 22 0 = aff [0, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by rfl

theorem splitForm23 :
    splitForms.getD 23 0 = aff [0, 1, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0] := by rfl

theorem splitForm24 : splitForms.getD 24 0 = aff [0, -1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] := by rfl

theorem splitForm25 : splitForms.getD 25 0 = aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl

theorem splitForm26 : splitForms.getD 26 0 = aff [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] := by rfl

theorem splitForm27 : splitForms.getD 27 0 = aff [0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm28 :
    splitForms.getD 28 0 = aff [0, 1, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm29 : splitForms.getD 29 0 = aff [0, -1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm30 : splitForms.getD 30 0 = aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0] := by rfl

theorem splitForm31 : splitForms.getD 31 0 = aff [0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] := by rfl

theorem splitForm32 : splitForms.getD 32 0 = aff [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0] := by rfl

theorem splitForm33 : splitForms.getD 33 0 = aff [0, -1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] := by rfl

private theorem cellCount : 131 = cells.length := by
  decide +kernel

@[instance_reducible]
private noncomputable def decidableCheckFixedCover (subtree : CompactCellTree)
    (forms active : List (ExplicitPotential.AffineForm 12)) :
    Decidable (subtree.checkPaired forms farkasReceiptLookup cells active = true) :=
  subtree.decidableCheckPairedWithinBlocks forms farkasReceiptChunks cells active 131 cellCount

attribute [local instance 2000] decidableCheckFixedCover

private def cellConeAtBlocked (index : ℕ) : List (ExplicitPotential.AffineForm 12) :=
  (cells.getDByBlock index
    { divisor := fun _ => 0
      witness := fun _ =>
        { alpha := fun _ => 0
          beta := fun _ => 0
          potential := fun _ => 0 }
      cone := [] }).cone

private theorem cellConeAtBlocked_eq (index : ℕ) :
    cellConeAtBlocked index = CellTree.coneAt cells index := by
  unfold cellConeAtBlocked CellTree.coneAt
  rw [List.getDByBlock_eq]

private theorem cells_count : 131 = cells.length := by
  decide +kernel

-- Decide the original proposition through the lookups with shared prefixes.
@[instance_reducible]
private noncomputable def decidableRow14TreeBlocked (tree : CompactCellTree)
    (forms active : List (ExplicitPotential.AffineForm 12)) :
    Decidable (tree.checkPaired forms farkasReceiptLookup cells active = true) :=
  @decidable_of_iff _ (tree.checkPaired forms farkasReceiptBlockedLookup cells active = true)
    (by rw [farkasReceiptBlockedLookup_eq])
    (CompactCellTree.decidableCheckPairedKernelWithLookup tree forms farkasReceiptBlockedLookup
      cells active 131 cellConeAtBlocked cells_count cellConeAtBlocked_eq)

attribute [local instance 2010] decidableRow14TreeBlocked

private theorem treePart0_check_paired :
    treePart0.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart0_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart0_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart0_check_paired

theorem treePart0_check :
    treePart0.check splitForms farkasReceipts cells
      (((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart0_check_chunked

private theorem treePart1_check_paired :
    treePart1.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart1_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart1_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart1_check_paired

theorem treePart1_check :
    treePart1.check splitForms farkasReceipts cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart1_check_chunked

private theorem treePart2_check_paired :
    treePart2.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [aff [0,
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) = true := by
  decide +kernel

private theorem treePart2_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart2_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart2_check_paired

theorem treePart2_check :
    treePart2.check splitForms farkasReceipts cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [aff [0,
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart2_check_chunked

private theorem treePart3_check_paired :
    treePart3.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, -1, -1, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart3_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart3_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart3_check_paired

theorem treePart3_check :
    treePart3.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, -1, -1, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart3_check_chunked

private theorem treePart4_check_paired :
    treePart4.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart4_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart4_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart4_check_paired

theorem treePart4_check :
    treePart4.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart4_check_chunked

private theorem treePart5_check_paired :
    treePart5.checkPaired splitForms farkasReceiptLookup cells
      ((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation
      (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart5_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart5_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart5_check_paired

theorem treePart5_check :
    treePart5.check splitForms farkasReceipts cells
      ((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation
      (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart5_check_chunked

private theorem treePart6_check_paired :
    treePart6.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0]]) = true := by
  decide +kernel

private theorem treePart6_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart6_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart6_check_paired

theorem treePart6_check :
    treePart6.check splitForms farkasReceipts cells
      (((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart6_check_chunked

private theorem treePart7_check_paired :
    treePart7.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart7_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart7_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart7_check_paired

theorem treePart7_check :
    treePart7.check splitForms farkasReceipts cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart7_check_chunked

private theorem treePart8_check_paired :
    treePart8.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart8_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart8_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart8_check_paired

theorem treePart8_check :
    treePart8.check splitForms farkasReceipts cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart8_check_chunked

private theorem treePart9_check_paired :
    treePart9.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [aff
      [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart9_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart9_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart9_check_paired

theorem treePart9_check :
    treePart9.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [aff
      [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart9_check_chunked

private theorem treePart10_check_paired :
    treePart10.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart10_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart10_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart10_check_paired

theorem treePart10_check :
    treePart10.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart10_check_chunked

private theorem treePart11_check_paired :
    treePart11.checkPaired splitForms farkasReceiptLookup cells
      ((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart11_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart11_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart11_check_paired

theorem treePart11_check :
    treePart11.check splitForms farkasReceipts cells
      ((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 1,
      -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart11_check_chunked

private theorem treePart12_check_paired :
    treePart12.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff [0,
      0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]]) ++
      [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
      0]]) = true := by
  decide +kernel

private theorem treePart12_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart12_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart12_check_paired

theorem treePart12_check :
    treePart12.check splitForms farkasReceipts cells
      (((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff [0,
      0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]]) ++
      [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
      0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart12_check_chunked

private theorem treePart13_check_paired :
    treePart13.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart13_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart13_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart13_check_paired

theorem treePart13_check :
    treePart13.check splitForms farkasReceipts cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart13_check_chunked

private theorem treePart14_check_paired :
    treePart14.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart14_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart14_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart14_check_paired

theorem treePart14_check :
    treePart14.check splitForms farkasReceipts cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart14_check_chunked

private theorem treePart15_check_paired :
    treePart15.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff
      [0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart15_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart15_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart15_check_paired

theorem treePart15_check :
    treePart15.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff
      [0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart15_check_chunked

private theorem treePart16_check_paired :
    treePart16.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart16_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart16_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart16_check_paired

theorem treePart16_check :
    treePart16.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]])
      ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 1, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart16_check_chunked

private theorem treePart17_check_paired :
    treePart17.checkPaired splitForms farkasReceiptLookup cells
      ((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff [0,
      0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart17_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart17_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart17_check_paired

theorem treePart17_check :
    treePart17.check splitForms farkasReceipts cells
      ((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff [0,
      0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1]]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart17_check_chunked

private theorem treePart18_check_paired :
    treePart18.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) = true := by
  decide +kernel

private theorem treePart18_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart18_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart18_check_paired

theorem treePart18_check :
    treePart18.check splitForms farkasReceipts cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart18_check_chunked

private theorem treePart19_check_paired :
    treePart19.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, -1, -1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart19_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart19_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart19_check_paired

theorem treePart19_check :
    treePart19.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, -1, -1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart19_check_chunked

private theorem treePart20_check_paired :
    treePart20.checkPaired splitForms farkasReceiptLookup cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart20_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart20_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart20_check_paired

theorem treePart20_check :
    treePart20.check splitForms farkasReceipts cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart20_check_chunked

private theorem treePart21_check_paired :
    treePart21.checkPaired splitForms farkasReceiptLookup cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart21_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart21_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart21_check_paired

theorem treePart21_check :
    treePart21.check splitForms farkasReceipts cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart21_check_chunked

private theorem treePart22_check_paired :
    treePart22.checkPaired splitForms farkasReceiptLookup cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart22_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart22_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart22_check_paired

theorem treePart22_check :
    treePart22.check splitForms farkasReceipts cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart22_check_chunked

private theorem treePart23_check_paired :
    treePart23.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0,
      0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart23_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart23_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart23_check_paired

theorem treePart23_check :
    treePart23.check splitForms farkasReceipts cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0,
      0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0,
      0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart23_check_chunked

private theorem treePart24_check_paired :
    treePart24.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart24_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart24_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart24_check_paired

theorem treePart24_check :
    treePart24.check splitForms farkasReceipts cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart24_check_chunked

private theorem treePart25_check_paired :
    treePart25.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart25_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart25_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart25_check_paired

theorem treePart25_check :
    treePart25.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart25_check_chunked

private theorem treePart26_check_paired :
    treePart26.checkPaired splitForms farkasReceiptLookup cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0,
      -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart26_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart26_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart26_check_paired

theorem treePart26_check :
    treePart26.check splitForms farkasReceipts cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0,
      -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart26_check_chunked

private theorem treePart27_check_paired :
    treePart27.checkPaired splitForms farkasReceiptLookup cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart27_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart27_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart27_check_paired

theorem treePart27_check :
    treePart27.check splitForms farkasReceipts cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart27_check_chunked

private theorem treePart28_check_paired :
    treePart28.checkPaired splitForms farkasReceiptLookup cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart28_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart28_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart28_check_paired

theorem treePart28_check :
    treePart28.check splitForms farkasReceipts cells
      ((((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation
      (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart28_check_chunked

private theorem treePart29_check_paired :
    treePart29.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart29_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart29_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart29_check_paired

theorem treePart29_check :
    treePart29.check splitForms farkasReceipts cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart29_check_chunked

private theorem treePart30_check_paired :
    treePart30.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) = true := by
  decide +kernel

private theorem treePart30_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart30_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart30_check_paired

theorem treePart30_check :
    treePart30.check splitForms farkasReceipts cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart30_check_chunked

private theorem treePart31_check_paired :
    treePart31.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart31_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart31_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart31_check_paired

theorem treePart31_check :
    treePart31.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart31_check_chunked

private theorem treePart32_check_paired :
    treePart32.checkPaired splitForms farkasReceiptLookup cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart32_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart32_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart32_check_paired

theorem treePart32_check :
    treePart32.check splitForms farkasReceipts cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++ [aff [0, -1, 1, 0,
      0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart32_check_chunked

private theorem treePart33_check_paired :
    treePart33.checkPaired splitForms farkasReceiptLookup cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart33_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart33_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart33_check_paired

theorem treePart33_check :
    treePart33.check splitForms farkasReceipts cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart33_check_chunked

private theorem treePart34_check_paired :
    treePart34.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart34_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart34_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart34_check_paired

theorem treePart34_check :
    treePart34.check splitForms farkasReceipts cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart34_check_chunked

private theorem treePart35_check_paired :
    treePart35.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) = true
      := by
  decide +kernel

private theorem treePart35_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart35_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart35_check_paired

theorem treePart35_check :
    treePart35.check splitForms farkasReceipts cells
      (((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) = true
      := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart35_check_chunked

private theorem treePart36_check_paired :
    treePart36.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0,
      0, 0, 0, 0])]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart36_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart36_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart36_check_paired

theorem treePart36_check :
    treePart36.check splitForms farkasReceipts cells
      ((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0,
      0, 0, 0, 0])]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart36_check_chunked

private theorem treePart37_check_paired :
    treePart37.checkPaired splitForms farkasReceiptLookup cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0,
      0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart37_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart37_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart37_check_paired

theorem treePart37_check :
    treePart37.check splitForms farkasReceipts cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0,
      0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart37_check_chunked

private theorem treePart38_check_paired :
    treePart38.checkPaired splitForms farkasReceiptLookup cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0,
      0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart38_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart38_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart38_check_paired

theorem treePart38_check :
    treePart38.check splitForms farkasReceipts cells
      (((((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0,
      0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart38_check_chunked

private theorem treePart39_check_paired :
    treePart39.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart39_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart39_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart39_check_paired

theorem treePart39_check :
    treePart39.check splitForms farkasReceipts cells
      ((((((base ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1]]) ++ [AffineForm.violation (aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 0, -1])]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart39_check_chunked

private theorem treePart40_check_paired :
    treePart40.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1,
      0, 0]]) = true := by
  decide +kernel

private theorem treePart40_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart40_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart40_check_paired

theorem treePart40_check :
    treePart40.check splitForms farkasReceipts cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1,
      0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart40_check_chunked

private theorem treePart41_check_paired :
    treePart41.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  decide +kernel

private theorem treePart41_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart41_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart41_check_paired

theorem treePart41_check :
    treePart41.check splitForms farkasReceipts cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart41_check_chunked

private theorem treePart42_check_paired :
    treePart42.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart42_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart42_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart42_check_paired

theorem treePart42_check :
    treePart42.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart42_check_chunked

private theorem treePart43_check_paired :
    treePart43.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0,
      0, 1, -1, 0, 0]]) = true := by
  decide +kernel

private theorem treePart43_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart43_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart43_check_paired

theorem treePart43_check :
    treePart43.check splitForms farkasReceipts cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0,
      0, 1, -1, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart43_check_chunked

private theorem treePart44_check_paired :
    treePart44.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  decide +kernel

private theorem treePart44_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart44_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart44_check_paired

theorem treePart44_check :
    treePart44.check splitForms farkasReceipts cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart44_check_chunked

private theorem treePart45_check_paired :
    treePart45.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0])]) = true :=
      by
  decide +kernel

private theorem treePart45_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart45_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart45_check_paired

theorem treePart45_check :
    treePart45.check splitForms farkasReceipts cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0])]) = true :=
      by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart45_check_chunked

private theorem treePart46_check_paired :
    treePart46.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart46_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart46_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart46_check_paired

theorem treePart46_check :
    treePart46.check splitForms farkasReceipts cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]])
      ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart46_check_chunked

private theorem treePart47_check_paired :
    treePart47.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart47_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart47_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart47_check_paired

theorem treePart47_check :
    treePart47.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart47_check_chunked

private theorem treePart48_check_paired :
    treePart48.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0,
      0, 0])]) = true := by
  decide +kernel

private theorem treePart48_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart48_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart48_check_paired

theorem treePart48_check :
    treePart48.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0,
      0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart48_check_chunked

private theorem treePart49_check_paired :
    treePart49.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 1]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart49_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart49_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart49_check_paired

theorem treePart49_check :
    treePart49.check splitForms farkasReceipts cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 1]]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart49_check_chunked

private theorem treePart50_check_paired :
    treePart50.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 1]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart50_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart50_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart50_check_paired

theorem treePart50_check :
    treePart50.check splitForms farkasReceipts cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 1]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart50_check_chunked

private theorem treePart51_check_paired :
    treePart51.checkPaired splitForms farkasReceiptLookup cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 1]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart51_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart51_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart51_check_paired

theorem treePart51_check :
    treePart51.check splitForms farkasReceipts cells
      ((((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      0, 0, 0, 0, -1, 0, 0, 1]]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart51_check_chunked

private theorem treePart52_check_paired :
    treePart52.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1])]) = true := by
  decide +kernel

private theorem treePart52_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart52_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart52_check_paired

theorem treePart52_check :
    treePart52.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart52_check_chunked

private theorem treePart53_check_paired :
    treePart53.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) = true := by
  decide +kernel

private theorem treePart53_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart53_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart53_check_paired

theorem treePart53_check :
    treePart53.check splitForms farkasReceipts cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart53_check_chunked

private theorem treePart54_check_paired :
    treePart54.checkPaired splitForms farkasReceiptLookup cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  decide +kernel

private theorem treePart54_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart54_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart54_check_paired

theorem treePart54_check :
    treePart54.check splitForms farkasReceipts cells
      (((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++ [aff
      [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, -1, 0])]) ++ [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart54_check_chunked

private theorem treePart55_check_paired :
    treePart55.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true
      := by
  decide +kernel

private theorem treePart55_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart55_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart55_check_paired

theorem treePart55_check :
    treePart55.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true
      := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart55_check_chunked

private theorem treePart56_check_paired :
    treePart56.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0])]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart56_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart56_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart56_check_paired

theorem treePart56_check :
    treePart56.check splitForms farkasReceipts cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0])]) ++ [aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart56_check_chunked

private theorem treePart57_check_paired :
    treePart57.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) =
      true := by
  decide +kernel

private theorem treePart57_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart57_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart57_check_paired

theorem treePart57_check :
    treePart57.check splitForms farkasReceipts cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, -1, -1, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0])]) ++ [AffineForm.violation (aff [0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) =
      true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart57_check_chunked

private theorem treePart58_check_paired :
    treePart58.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart58_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart58_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart58_check_paired

theorem treePart58_check :
    treePart58.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart58_check_chunked

private theorem treePart59_check_paired :
    treePart59.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart59_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart59_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart59_check_paired

theorem treePart59_check :
    treePart59.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart59_check_chunked

private theorem treePart60_check_paired :
    treePart60.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart60_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart60_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart60_check_paired

theorem treePart60_check :
    treePart60.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [aff [0, -1, -1, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart60_check_chunked

private theorem treePart61_check_paired :
    treePart61.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, -1,
      -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart61_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart61_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart61_check_paired

theorem treePart61_check :
    treePart61.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, -1,
      -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart61_check_chunked

private theorem treePart62_check_paired :
    treePart62.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) = true := by
  decide +kernel

private theorem treePart62_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart62_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart62_check_paired

theorem treePart62_check :
    treePart62.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1,
      0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart62_check_chunked

private theorem treePart63_check_paired :
    treePart63.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart63_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart63_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart63_check_paired

theorem treePart63_check :
    treePart63.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++ [aff [0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, -1, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart63_check_chunked

private theorem treePart64_check_paired :
    treePart64.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) = true := by
  decide +kernel

private theorem treePart64_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart64_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart64_check_paired

theorem treePart64_check :
    treePart64.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++ [aff [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart64_check_chunked

private theorem treePart65_check_paired :
    treePart65.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  decide +kernel

private theorem treePart65_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart65_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart65_check_paired

theorem treePart65_check :
    treePart65.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart65_check_chunked

private theorem treePart66_check_paired :
    treePart66.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0]]) = true := by
  decide +kernel

private theorem treePart66_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart66_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart66_check_paired

theorem treePart66_check :
    treePart66.check splitForms farkasReceipts cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0]]) ++ [aff [0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, -1, 0, 0]]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart66_check_chunked

private theorem treePart67_check_paired :
    treePart67.checkPaired splitForms farkasReceiptLookup cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0]]) ++ [AffineForm.violation (aff [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  decide +kernel

private theorem treePart67_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart67_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart67_check_paired

theorem treePart67_check :
    treePart67.check splitForms farkasReceipts cells
      (((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0,
      0])]) ++ [aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0]]) ++ [AffineForm.violation (aff [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart67_check_chunked

private theorem treePart68_check_paired :
    treePart68.checkPaired splitForms farkasReceiptLookup cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0])]) = true := by
  decide +kernel

private theorem treePart68_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart68_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart68_check_paired

theorem treePart68_check :
    treePart68.check splitForms farkasReceipts cells
      ((((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++ [aff [0, 1, 0, 0, 0,
      0, 0, -1, 0, 0, 0, 0, 0]]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0,
      0])]) ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart68_check_chunked

private theorem treePart69_check_paired :
    treePart69.checkPaired splitForms farkasReceiptLookup cells
      ((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  decide +kernel

private theorem treePart69_check_chunked :
    type_of% (CompactCellTree.checkLookup_of_checkPaired treePart69_check_paired) := by
  as_aux_lemma =>
    exact CompactCellTree.checkLookup_of_checkPaired treePart69_check_paired

theorem treePart69_check :
    treePart69.check splitForms farkasReceipts cells
      ((((base ++ [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0])]) ++
      [AffineForm.violation (aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0])]) ++
      [AffineForm.violation (aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])]) = true := by
  as_aux_lemma =>
    exact (CompactCellTree.checkLookup_eq_check _ _ _ _
      farkasReceiptLookup_eq_getD _ _).symm.trans treePart69_check_chunked

theorem cells_check :
    cells.all (fun cell => cell.certificate.checkClosed 4) = true := by
  simp [cells, cell0_check, cell1_check, cell2_check, cell3_check, cell4_check, cell5_check,
    cell6_check, cell7_check, cell8_check, cell9_check, cell10_check, cell11_check, cell12_check,
    cell13_check, cell14_check, cell15_check, cell16_check, cell17_check, cell18_check,
    cell19_check, cell20_check, cell21_check, cell22_check, cell23_check, cell24_check,
    cell25_check, cell26_check, cell27_check, cell28_check, cell29_check, cell30_check,
    cell31_check, cell32_check, cell33_check, cell34_check, cell35_check, cell36_check,
    cell37_check, cell38_check, cell39_check, cell40_check, cell41_check, cell42_check,
    cell43_check, cell44_check, cell45_check, cell46_check, cell47_check, cell48_check,
    cell49_check, cell50_check, cell51_check, cell52_check, cell53_check, cell54_check,
    cell55_check, cell56_check, cell57_check, cell58_check, cell59_check, cell60_check,
    cell61_check, cell62_check, cell63_check, cell64_check, cell65_check, cell66_check,
    cell67_check, cell68_check, cell69_check, cell70_check, cell71_check, cell72_check,
    cell73_check, cell74_check, cell75_check, cell76_check, cell77_check, cell78_check,
    cell79_check, cell80_check, cell81_check, cell82_check, cell83_check, cell84_check,
    cell85_check, cell86_check, cell87_check, cell88_check, cell89_check, cell90_check,
    cell91_check, cell92_check, cell93_check, cell94_check, cell95_check, cell96_check,
    cell97_check, cell98_check, cell99_check, cell100_check, cell101_check, cell102_check,
    cell103_check, cell104_check, cell105_check, cell106_check, cell107_check, cell108_check,
    cell109_check, cell110_check, cell111_check, cell112_check, cell113_check, cell114_check,
    cell115_check, cell116_check, cell117_check, cell118_check, cell119_check, cell120_check,
    cell121_check, cell122_check, cell123_check, cell124_check, cell125_check, cell126_check,
    cell127_check, cell128_check, cell129_check, cell130_check]

theorem cells_valid : ∀ cell ∈ cells, cell.certificate.ValidClosed 4 := by
  intro cell hCell
  have hChecks := (List.all_eq_true.mp cells_check) cell hCell
  exact (ExplicitPotential.CertificateData.checkClosed_eq_true_iff _ _).mp hChecks

theorem tree_check :
    tree.check splitForms farkasReceipts cells base = true := by
  simp only [tree, CompactCellTree.check_split, Bool.and_true, splitForm0, splitForm1, splitForm2,
    splitForm3, splitForm4, splitForm5, splitForm6, splitForm7, splitForm8, splitForm9, splitForm10,
    splitForm11, splitForm12, splitForm13, splitForm14, splitForm15, splitForm16, splitForm17,
    splitForm18, splitForm19, treePart0_check, treePart1_check, treePart2_check, treePart3_check,
    treePart4_check, treePart5_check, treePart6_check, treePart7_check, treePart8_check,
    treePart9_check, treePart10_check, treePart11_check, treePart12_check, treePart13_check,
    treePart14_check, treePart15_check, treePart16_check, treePart17_check, treePart18_check,
    treePart19_check, treePart20_check, treePart21_check, treePart22_check, treePart23_check,
    treePart24_check, treePart25_check, treePart26_check, treePart27_check, treePart28_check,
    treePart29_check, treePart30_check, treePart31_check, treePart32_check, treePart33_check,
    treePart34_check, treePart35_check, treePart36_check, treePart37_check, treePart38_check,
    treePart39_check, treePart40_check, treePart41_check, treePart42_check, treePart43_check,
    treePart44_check, treePart45_check, treePart46_check, treePart47_check, treePart48_check,
    treePart49_check, treePart50_check, treePart51_check, treePart52_check, treePart53_check,
    treePart54_check, treePart55_check, treePart56_check, treePart57_check, treePart58_check,
    treePart59_check, treePart60_check, treePart61_check, treePart62_check, treePart63_check,
    treePart64_check, treePart65_check, treePart66_check, treePart67_check, treePart68_check,
    treePart69_check]

theorem base_holds (length : Fin 12 → ℕ) :
    ExplicitPotential.FormsHold base (lengthPoint length) := by
  intro form hForm
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hForm
  rcases hForm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp [aff,
    _root_.Utilities.Certificate.AffineCover.AffineForm.Holds,
    _root_.Utilities.Certificate.AffineCover.AffineForm.eval,
    lengthPoint, Fin.sum_univ_succ]

theorem closedConstruction :
    ClosedSubdivisionDharConstruction row14Core (by norm_num) :=
  closedConstruction_of_compactCellTree (by norm_num) row14_connected
    cells base splitForms farkasReceipts tree base_holds cells_valid tree_check

end AtanasovRanganathan.GenusFiveRow14FixedCover
