/-
Copyright (c) 2026 Nathan Pflueger and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger and Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow03FixedCoverData
public import LeanPool.BrillNoetherGraphs.LowGenus.CodedCellReplay

/-!
# Shared endpoint row codes for the row-03 closed cover

Each code names an affine form. Lean checks the endpoint forms once for every witness,
then verifies each cell's row hints by comparing codes in its cone.
-/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow03CoverCodes

open Utilities.Certificate
open ExplicitPotential (AnchorWitness)
open AffineCover (AffineForm allFinFold allFinFold_eq allFin_eq_true_iff)
open GenusFiveClosedCover GenusFiveCoreAtlas GenusFiveRow03FixedCover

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
   aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1],
   aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
   aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
   aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
   aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1],
   aff [0, 0, -1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
   aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
   aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
   aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
   aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
   aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1],
   aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1],
   aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
   aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 0, 0],
   aff [0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
   aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
   aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
   aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
   aff [0, 0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1],
   aff [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
   aff [0, 0, 0, -1, 0, 0, 0, -1, -1, 1, 0, 0, 0],
   aff [0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 1],
   aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   aff [0, 0, 0, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0],
   aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0],
   aff [0, 0, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0, 0],
   aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
   aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0],
   aff [0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0, 0, 0],
   aff [0, 0, 0, -1, 0, 0, 0, -1, 1, 1, 0, 0, 0],
   aff [0, 0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0, 0]]

/-- Nonzero endpoint codes for each witness, indexed by position in its hint row. -/
def rowEndpointCodes : List (List (ℕ × ℕ)) :=
  [[],
   [(14, 6), (15, 13), (16, 14), (17, 15)],
   [(10, 8), (11, 16), (12, 15), (13, 14)],
   [(16, 7), (17, 15)],
   [(12, 9), (13, 14)],
   [(0, 17), (1, 18), (2, 18), (3, 19), (12, 20), (13, 21)],
   [(4, 22), (5, 8), (6, 8), (7, 23), (12, 9), (13, 14)],
   [(0, 24), (1, 12), (2, 12), (3, 25), (12, 20), (13, 21)],
   [(4, 26), (5, 4), (12, 9), (13, 14), (14, 4), (15, 27)],
   [(0, 28), (1, 2), (10, 25), (11, 29), (12, 20), (13, 21)],
   [(0, 28), (1, 2), (12, 30), (13, 31), (22, 2), (23, 32)],
   [(0, 28), (1, 2), (10, 33), (11, 32), (12, 20), (13, 21)],
   [(0, 28), (1, 2), (12, 34), (13, 35), (22, 36), (23, 37)],
   [(6, 3), (7, 38), (12, 9), (13, 14), (14, 3), (15, 39)],
   [(0, 28), (1, 2), (12, 40), (13, 31), (22, 2), (23, 32)],
   [(2, 1), (3, 41), (10, 24), (11, 42), (12, 20), (13, 21)],
   [(0, 28), (1, 2), (10, 25), (11, 32), (12, 20), (13, 21)],
   [(2, 1), (3, 41), (12, 43), (13, 44), (22, 1), (23, 45)],
   [(2, 1), (3, 41), (10, 46), (11, 45), (12, 20), (13, 21)],
   [(2, 1), (3, 41), (12, 47), (13, 48), (22, 49), (23, 50)],
   [(18, 51), (19, 52), (20, 51), (21, 52), (22, 13), (23, 16)],
   [(0, 53), (1, 14), (2, 14), (3, 40), (22, 14), (23, 54)],
   [(0, 28), (1, 2), (10, 40), (11, 55), (22, 14), (23, 54)],
   [(0, 56), (1, 57), (2, 57), (3, 58), (22, 14), (23, 54)],
   [(2, 1), (3, 41), (10, 53), (11, 59), (22, 14), (23, 54)],
   [(2, 1), (3, 41), (10, 60), (11, 44), (22, 14), (23, 54)],
   [(2, 1), (3, 41), (12, 43), (13, 44), (22, 24), (23, 45)],
   [(0, 28), (1, 2), (10, 61), (11, 31), (22, 14), (23, 54)],
   [(2, 1), (3, 41), (18, 53), (19, 44), (20, 53), (21, 44), (22, 1), (23, 45)],
   [(0, 62), (1, 6), (2, 6), (3, 63), (16, 7), (17, 15)],
   [(2, 1), (3, 41), (10, 1), (11, 64), (16, 7), (17, 15)],
   [(0, 28), (1, 2), (10, 2), (11, 65), (16, 7), (17, 15)],
   [(4, 66), (5, 67), (6, 67), (7, 68), (16, 69), (17, 70)],
   [(4, 71), (5, 12), (6, 12), (7, 72), (16, 69), (17, 70)],
   [(4, 26), (5, 4), (14, 72), (15, 73), (16, 69), (17, 70)],
   [(4, 26), (5, 4), (16, 74), (17, 75), (22, 76), (23, 4)],
   [(4, 26), (5, 4), (14, 77), (15, 76), (16, 69), (17, 70)],
   [(4, 26), (5, 4), (16, 78), (17, 79), (22, 80), (23, 81)],
   [(6, 3), (7, 38), (14, 71), (15, 82), (16, 69), (17, 70)],
   [(6, 3), (7, 38), (16, 83), (17, 84), (22, 85), (23, 3)],
   [(6, 3), (7, 38), (14, 86), (15, 85), (16, 69), (17, 70)],
   [(4, 26), (5, 4), (14, 87), (15, 75), (22, 88), (23, 15)],
   [(4, 26), (5, 4), (16, 74), (17, 75), (22, 76), (23, 72)],
   [(6, 3), (7, 38), (16, 89), (17, 90), (22, 91), (23, 92)],
   [(4, 93), (5, 94), (6, 94), (7, 95), (22, 88), (23, 15)],
   [(4, 96), (5, 15), (6, 15), (7, 97), (22, 88), (23, 15)],
   [(4, 26), (5, 4), (14, 97), (15, 98), (22, 88), (23, 15)],
   [(6, 3), (7, 38), (14, 96), (15, 99), (22, 88), (23, 15)],
   [(6, 3), (7, 38), (14, 100), (15, 84), (22, 88), (23, 15)],
   [(6, 3), (7, 38), (16, 83), (17, 84), (22, 85), (23, 71)]]

private def rowWitnessLookup (index : ℕ) : AnchorWitness 12 8 12 :=
  witnesses.getD index defaultWitness

/-- Check the row codes of a consecutive group of witnesses. -/
private noncomputable def checkEndpointCodeRange {vertices edges : ℕ}
    (core : ExplicitPotential.Core vertices edges)
    (anchor : Fin vertices) (witness : ℕ → AnchorWitness edges vertices edges)
    (dictionary : List (AffineForm edges)) (table : List (List (ℕ × ℕ)))
    (start count : ℕ) : Bool :=
  (List.range' start count).all (checkWitnessEndpointCodes core anchor witness dictionary table)

/-- Check disjoint witness ranges separately to limit the kernel reduction cache. -/
private theorem checkEndpointCodes_of_ranges {vertices edges : ℕ}
    {core : ExplicitPotential.Core vertices edges}
    {anchor : Fin vertices} {witness : ℕ → AnchorWitness edges vertices edges}
    {dictionary : List (AffineForm edges)} {table : List (List (ℕ × ℕ))}
    {cut : ℕ}
    (prefixChecked : checkEndpointCodeRange core anchor witness dictionary table 0 cut = true)
    (suffixChecked : checkEndpointCodeRange core anchor witness dictionary table
      cut (table.length - cut) = true) :
    checkEndpointCodes core anchor witness dictionary table = true := by
  unfold checkEndpointCodes
  rw [allFinFold_eq, allFin_eq_true_iff]
  intro index
  by_cases before : index.val < cut
  · exact List.all_eq_true.mp prefixChecked index.val
      (List.mem_range'.mpr ⟨index.val, before, by simp⟩)
  · have within : index.val ∈ List.range' cut (table.length - cut) := by
      apply List.mem_range'.mpr
      exact ⟨index.val - cut, by omega, by omega⟩
    exact List.all_eq_true.mp suffixChecked index.val within

private theorem checkEndpointCodeRange_of_short
    {start count : ℕ}
    (checked : (List.range' start count).all
      (checkWitnessEndpointCodesShort row03Core 0 rowWitnessLookup rowCodeDictionary
        (expandEndpointCodes 12 rowEndpointCodes)) = true) :
    checkEndpointCodeRange row03Core 0 rowWitnessLookup rowCodeDictionary
      (expandEndpointCodes 12 rowEndpointCodes) start count = true := by
  apply List.all_eq_true.mpr
  intro index member
  exact checkWitnessEndpointCodes_of_short (List.all_eq_true.mp checked index member)

private theorem firstEndpointCodesCheckedWithOppositeSlopes :
    (List.range' 0 25).all
      (checkWitnessEndpointCodesShort row03Core 0 rowWitnessLookup rowCodeDictionary
        (expandEndpointCodes 12 rowEndpointCodes)) = true := by
  decide +kernel

private theorem firstEndpointCodesChecked :
    checkEndpointCodeRange row03Core 0 rowWitnessLookup rowCodeDictionary
      (expandEndpointCodes 12 rowEndpointCodes) 0 25 = true := by
  as_aux_lemma =>
    exact checkEndpointCodeRange_of_short firstEndpointCodesCheckedWithOppositeSlopes

private theorem remainingEndpointCodesCheckedWithOppositeSlopes :
    (List.range' 25 ((expandEndpointCodes 12 rowEndpointCodes).length - 25)).all
      (checkWitnessEndpointCodesShort row03Core 0 rowWitnessLookup rowCodeDictionary
        (expandEndpointCodes 12 rowEndpointCodes)) = true := by
  decide +kernel

private theorem remainingEndpointCodesChecked :
    checkEndpointCodeRange row03Core 0 rowWitnessLookup rowCodeDictionary
      (expandEndpointCodes 12 rowEndpointCodes) 25
      ((expandEndpointCodes 12 rowEndpointCodes).length - 25) = true := by
  as_aux_lemma =>
    exact checkEndpointCodeRange_of_short remainingEndpointCodesCheckedWithOppositeSlopes

private theorem rowEndpointCodesChecked :
    checkEndpointCodes row03Core 0 rowWitnessLookup rowCodeDictionary
      (expandEndpointCodes 12 rowEndpointCodes) = true := by
  as_aux_lemma =>
    exact checkEndpointCodes_of_ranges firstEndpointCodesChecked remainingEndpointCodesChecked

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

private theorem rowLoopless (edge : Fin 12) : row03Core.tail edge ≠ row03Core.head edge := by
  fin_cases edge <;> decide

private theorem rowDegree : (∑ vertex : Fin 8, rowDivisor vertex) = 4 := by
  decide

/-- Verify row-03 cell hints through the shared dictionary and checked endpoint table. -/
theorem checkRowsUsingWitnessCodes (selection extraRows : List ℕ) {hints : List (List ℕ)}
    (checked : checkSparseCodedCell 8 12 rowEndpointCodes selection extraRows hints = true) :
    ExplicitPotential.CertificateData.checkClosedRows
      (codedCell row03Core rowDivisor (fun index => witnesses.getD index defaultWitness)
        rowCodeDictionary selection (List.range' 1 12 ++ extraRows)).certificate 4 hints = true :=
  ExplicitPotential.CertificateData.checkClosedRows_of_checkClosedRowsAtHints
    (@checkClosedRowsAtHints_of_codes 8 12 row03Core rowDivisor 4 0 rowWitnessLookup
      rowCodeDictionary (expandEndpointCodes 12 rowEndpointCodes) selection
      (List.range' 1 12 ++ extraRows) hints
      rowLoopless rowDegree rowSegmentCode rowEndpointCodesChecked
        (checkCodedCell_of_sparse checked))

/-- Verify the row's cell hints by scanning each witness's endpoints in order. -/
theorem checkRowsUsingOrderedWitnessCodes (cell : CoordinateCell row03Core)
    (selection extraRows : List ℕ) {hints : List (List ℕ)}
    (cell_eq : codedCell row03Core rowDivisor (fun index => witnesses.getD index defaultWitness)
      rowCodeDictionary selection (List.range' 1 12 ++ extraRows) = cell)
    (checked : checkOrderedCodedCell 8 12 rowEndpointCodes selection extraRows hints = true) :
    cell.certificate.checkClosedRows 4 hints = true := by
  rw [← cell_eq]
  exact checkRowsUsingWitnessCodes selection extraRows (checkSparseCodedCell_of_ordered checked)

end AtanasovRanganathan.GenusFiveRow03CoverCodes
