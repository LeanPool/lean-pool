/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module

public import LeanPool.BrillNoetherGraphs.Utilities.Subdivision.AffineCover
public import LeanPool.BrillNoetherGraphs.Utilities.Foundations.ChunkedLookup

/-!
# Sparse Farkas receipts for the row-04 closed cover

These passive row multipliers are replayed by the corresponding fixed-cover module.
The ordered blocks and their concatenation retain the global receipt indices used by its tree.
-/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow04FixedCover

open Utilities

/-- Farkas receipt block 0 for the row-04 tree, providing global indices 0 through 127. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts0Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 0, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 22, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts0Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 10, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 23, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts0Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 19, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 20, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 23, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts0Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 20, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 23, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 25, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts0 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts0Part0 ++
  farkasReceipts0Part1 ++
  farkasReceipts0Part2 ++
  farkasReceipts0Part3


/-- Farkas receipt block 1 for the row-04 tree, providing global indices 128 through 255. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts1Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 22, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 20, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 20, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 26, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts1Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 0, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 20, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 28, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts1Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 2, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 20, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 11, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 27, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts1Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 30, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts1 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts1Part0 ++
  farkasReceipts1Part1 ++
  farkasReceipts1Part2 ++
  farkasReceipts1Part3


/-- Farkas receipt block 2 for the row-04 tree, providing global indices 256 through 383. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts2Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 10, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 27, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 32, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts2Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 27, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 2 }, { row := 31, weight := 1 }, { row := 33, weight := 3 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 31, weight := 2 }, { row := 33, weight := 3 }] },
    { terms :=
        [{ row := 32, weight := 1 }, { row := 33, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts2Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 22, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 29, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 27, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 24, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 11, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 28, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 24, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 24, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 31, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts2Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 9, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 24, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 24, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 24, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 24, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 24, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 24, weight := 1 },
          { row := 33, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts2 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts2Part0 ++
  farkasReceipts2Part1 ++
  farkasReceipts2Part2 ++
  farkasReceipts2Part3


/-- Farkas receipt block 3 for the row-04 tree, providing global indices 384 through 511. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts3Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 31, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 24, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 24, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 24, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 24, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 24, weight := 1 },
          { row := 34, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts3Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 32, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 24, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 24, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 20, weight := 1 }, { row := 24, weight := 1 },
          { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 24, weight := 2 }, { row := 25, weight := 2 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 25, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 25, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 25, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 26, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 34, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts3Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 26, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 18, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 26, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 31, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 34, weight := 1 }, { row := 35, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts3Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 14, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 25, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 23, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 24, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 22, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 22, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 25, weight := 1 }, { row := 26, weight := 2 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 22, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 2 }, { row := 23, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 23, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 22, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 30, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts3 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts3Part0 ++
  farkasReceipts3Part1 ++
  farkasReceipts3Part2 ++
  farkasReceipts3Part3


/-- Farkas receipt block 4 for the row-04 tree, providing global indices 512 through 639. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts4Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 20, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 27, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 28, weight := 1 }, { row := 31, weight := 2 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 30, weight := 2 }, { row := 31, weight := 3 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 28, weight := 1 }, { row := 32, weight := 2 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 28, weight := 2 }, { row := 29, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 2 }, { row := 29, weight := 1 }, { row := 31, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 2 }, { row := 29, weight := 1 }, { row := 33, weight := 3 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts4Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 29, weight := 2 }, { row := 33, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 28, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 27, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }, { row := 28, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 23, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 26, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts4Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 28, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 28, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 28, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 28, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 29, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 29, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 33, weight := 1 }, { row := 35, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 27, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }, { row := 29, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 27, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 25, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts4Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 29, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 2 }] },
    { terms :=
        [{ row := 26, weight := 2 }, { row := 33, weight := 1 }, { row := 35, weight := 3 }] },
    { terms :=
        [{ row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 33, weight := 2 }, { row := 35, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 26, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }, { row := 30, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 26, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 2 }, { row := 16, weight := 2 }, { row := 18, weight := 1 },
          { row := 19, weight := 2 }, { row := 29, weight := 1 }, { row := 30, weight := 2 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 30, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 30, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 2 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 36, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts4 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts4Part0 ++
  farkasReceipts4Part1 ++
  farkasReceipts4Part2 ++
  farkasReceipts4Part3


/-- Farkas receipt block 5 for the row-04 tree, providing global indices 640 through 767. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts5Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 2, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 11, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 2 }, { row := 34, weight := 1 }, { row := 36, weight := 3 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 34, weight := 2 }, { row := 36, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 35, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 2 }, { row := 6, weight := 1 }, { row := 15, weight := 1 },
          { row := 16, weight := 2 }, { row := 19, weight := 2 }, { row := 27, weight := 1 },
          { row := 29, weight := 1 }, { row := 30, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 3 }, { row := 6, weight := 1 }, { row := 16, weight := 3 },
          { row := 19, weight := 3 }, { row := 27, weight := 1 }, { row := 30, weight := 1 },
          { row := 31, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 32, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts5Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 21, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }, { row := 31, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 27, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 24, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 19, weight := 1 }, { row := 20, weight := 1 },
          { row := 24, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 24, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 2 }, { row := 19, weight := 2 }, { row := 20, weight := 2 },
          { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 25, weight := 1 }, { row := 30, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 25, weight := 1 }, { row := 31, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 25, weight := 1 }, { row := 32, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }, { row := 25, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 16, weight := 2 }, { row := 19, weight := 2 },
          { row := 20, weight := 2 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 19, weight := 1 }, { row := 20, weight := 1 },
          { row := 22, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 25, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 25, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 25, weight := 1 }, { row := 29, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts5Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 21, weight := 1 }, { row := 22, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 19, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 19, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 33, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 35, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 37, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts5Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 29, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 36, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 33, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 40, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts5 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts5Part0 ++
  farkasReceipts5Part1 ++
  farkasReceipts5Part2 ++
  farkasReceipts5Part3


/-- Farkas receipt block 6 for the row-04 tree, providing global indices 768 through 895. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts6Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 2, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 33, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 38, weight := 1 }, { row := 40, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 39, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 36, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 34, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 34, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 34, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 36, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 34, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 34, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts6Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 2, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 35, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 35, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 36, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 38, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts6Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 15, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 35, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 37, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 35, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 35, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 35, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 40, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 42, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts6Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 2, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 35, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 35, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 35, weight := 1 }, { row := 40, weight := 1 }, { row := 42, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 41, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 29, weight := 1 },
          { row := 31, weight := 1 }, { row := 40, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 29, weight := 1 },
          { row := 31, weight := 1 }, { row := 38, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 36, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 36, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 38, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 36, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 36, weight := 1 }, { row := 39, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts6 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts6Part0 ++
  farkasReceipts6Part1 ++
  farkasReceipts6Part2 ++
  farkasReceipts6Part3


/-- Farkas receipt block 7 for the row-04 tree, providing global indices 896 through 1023. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts7Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 15, weight := 1 }, { row := 35, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 18, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 18, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 16, weight := 2 }, { row := 37, weight := 2 },
          { row := 38, weight := 2 }, { row := 39, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 36, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 37, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 37, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 36, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 37, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 28, weight := 1 }, { row := 37, weight := 1 },
          { row := 38, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 16, weight := 1 }, { row := 28, weight := 1 },
          { row := 37, weight := 1 }, { row := 38, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 37, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 37, weight := 1 },
          { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 36, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 37, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 40, weight := 1 }, { row := 42, weight := 2 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 42, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts7Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 8, weight := 1 }, { row := 37, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 37, weight := 1 },
          { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 38, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 39, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 39, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 40, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 40, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 41, weight := 1 }, { row := 43, weight := 2 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts7Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 42, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 38, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 42, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 43, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 45, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts7Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 4, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 38, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 42, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 43, weight := 1 }, { row := 45, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 44, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 31, weight := 1 },
          { row := 42, weight := 1 }, { row := 43, weight := 1 }, { row := 44, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 42, weight := 1 }, { row := 45, weight := 2 }] },
    { terms :=
        [{ row := 43, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 46, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts7 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts7Part0 ++
  farkasReceipts7Part1 ++
  farkasReceipts7Part2 ++
  farkasReceipts7Part3


/-- Farkas receipt block 8 for the row-04 tree, providing global indices 1024 through 1151. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts8Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 4, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 28, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 38, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 42, weight := 1 }, { row := 46, weight := 2 }] },
    { terms :=
        [{ row := 43, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 38, weight := 1 }, { row := 44, weight := 1 }, { row := 46, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 45, weight := 1 }, { row := 46, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 40, weight := 1 }, { row := 45, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }, { row := 43, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 38, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 39, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 39, weight := 1 }, { row := 42, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 38, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }, { row := 38, weight := 1 },
          { row := 40, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts8Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 8, weight := 1 }, { row := 38, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 38, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 39, weight := 1 }, { row := 41, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }, { row := 38, weight := 1 },
          { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 38, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 36, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 25, weight := 1 },
          { row := 28, weight := 1 }, { row := 38, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 25, weight := 1 },
          { row := 28, weight := 1 }, { row := 36, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 19, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 19, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 35, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts8Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 30, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 32, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 35, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 36, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 32, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 32, weight := 1 }, { row := 37, weight := 1 }, { row := 40, weight := 2 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 32, weight := 2 }, { row := 39, weight := 1 }, { row := 41, weight := 3 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 17, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 32, weight := 1 }, { row := 39, weight := 2 }, { row := 41, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 41, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 37, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 35, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 32, weight := 1 }, { row := 34, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts8Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 30, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 35, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 11, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 21, weight := 1 }, { row := 36, weight := 1 },
          { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 32, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 25, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 25, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 19, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 19, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 30, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 30, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 30, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 30, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 30, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 17, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 },
          { row := 27, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts8 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts8Part0 ++
  farkasReceipts8Part1 ++
  farkasReceipts8Part2 ++
  farkasReceipts8Part3


/-- Farkas receipt block 9 for the row-04 tree, providing global indices 1152 through 1279. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts9Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 12, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 },
          { row := 30, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 31, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 31, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 },
          { row := 30, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 },
          { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 },
          { row := 31, weight := 1 }, { row := 32, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 16, weight := 2 }, { row := 22, weight := 2 },
          { row := 34, weight := 2 }, { row := 35, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 },
          { row := 34, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 },
          { row := 34, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 2 }, { row := 22, weight := 2 }, { row := 27, weight := 1 },
          { row := 34, weight := 2 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 16, weight := 2 }, { row := 22, weight := 2 },
          { row := 27, weight := 1 }, { row := 34, weight := 2 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 32, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 32, weight := 1 }, { row := 37, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 2 }, { row := 36, weight := 1 }, { row := 38, weight := 3 }] },
    { terms :=
        [{ row := 33, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 38, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts9Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 36, weight := 2 }, { row := 38, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 32, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 19, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 19, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 32, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 31, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 27, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 27, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 23, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 11, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 22, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 35, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts9Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 34, weight := 1 }, { row := 37, weight := 2 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 2 }, { row := 36, weight := 1 }, { row := 38, weight := 3 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 36, weight := 2 }, { row := 38, weight := 3 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 34, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 11, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 8, weight := 1 }, { row := 17, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 33, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 29, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 11, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 31, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 33, weight := 1 }, { row := 36, weight := 2 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 36, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts9Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 13, weight := 1 }, { row := 33, weight := 2 }, { row := 34, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 2 }, { row := 34, weight := 1 }, { row := 37, weight := 3 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 28, weight := 1 }, { row := 34, weight := 2 }, { row := 37, weight := 3 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 33, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 28, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 28, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 29, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 29, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 29, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 29, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 29, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 11, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 2 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 2, weight := 1 }, { row := 11, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 29, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 29, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 29, weight := 1 },
          { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 30, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 30, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 31, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 30, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 26, weight := 1 }, { row := 27, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts9 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts9Part0 ++
  farkasReceipts9Part1 ++
  farkasReceipts9Part2 ++
  farkasReceipts9Part3


/-- Farkas receipt block 10 for the row-04 tree, providing global indices 1280 through 1407.
Each receipt specifies a positive integer combination of active affine rows for a cell
constraint or a contradiction. -/
def farkasReceipts10Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 18, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 23, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 30, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 30, weight := 1 },
          { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 30, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 30, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 30, weight := 1 },
          { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 33, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 34, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 33, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 26, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 31, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 31, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 32, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 37, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts10Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 14, weight := 1 }, { row := 32, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 32, weight := 1 }, { row := 36, weight := 1 }, { row := 38, weight := 2 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 30, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 23, weight := 1 }, { row := 32, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 29, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 29, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 29, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 },
          { row := 26, weight := 1 }, { row := 29, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 29, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 32, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 30, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 },
          { row := 26, weight := 1 }, { row := 35, weight := 1 }, { row := 36, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts10Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 },
          { row := 26, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 27, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 2 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 27, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 28, weight := 1 }, { row := 33, weight := 2 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 28, weight := 1 }, { row := 34, weight := 2 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 32, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 28, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 24, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 18, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 3, weight := 1 }, { row := 17, weight := 1 },
          { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 40, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts10Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 2, weight := 1 }, { row := 21, weight := 1 }, { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 12, weight := 1 }, { row := 21, weight := 1 },
          { row := 40, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 33, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 11, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 10, weight := 1 }, { row := 11, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 2 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 9, weight := 1 }, { row := 11, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 23, weight := 1 }, { row := 34, weight := 1 },
          { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 30, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 21, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 24, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 24, weight := 1 },
          { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 21, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 },
          { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 24, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 21, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 },
          { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 },
          { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 25, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 29, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 29, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 30, weight := 1 }, { row := 33, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts10 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts10Part0 ++
  farkasReceipts10Part1 ++
  farkasReceipts10Part2 ++
  farkasReceipts10Part3


/-- Farkas receipt block 11 for the row-04 tree, providing global indices 1408 through 1497.
Each receipt specifies a positive integer combination of active affine rows for a cell
constraint or a contradiction. -/
def farkasReceipts11Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 14, weight := 1 }, { row := 30, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 30, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 35, weight := 1 }, { row := 37, weight := 2 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 },
          { row := 22, weight := 1 }, { row := 35, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 },
          { row := 22, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 31, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 31, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 },
          { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 29, weight := 1 }, { row := 33, weight := 1 }, { row := 37, weight := 2 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 },
          { row := 25, weight := 1 }, { row := 36, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 },
          { row := 25, weight := 1 }, { row := 33, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 23, weight := 1 }, { row := 33, weight := 1 },
          { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 29, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 25, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 },
          { row := 22, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 24, weight := 1 },
          { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 },
          { row := 23, weight := 1 }, { row := 24, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 15, weight := 1 }, { row := 24, weight := 1 },
          { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 23, weight := 1 },
          { row := 24, weight := 1 }, { row := 28, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 28, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 25, weight := 1 }, { row := 30, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts11Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 6, weight := 1 }, { row := 16, weight := 2 }, { row := 21, weight := 2 },
          { row := 25, weight := 1 }, { row := 27, weight := 2 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 25, weight := 1 },
          { row := 27, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 25, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 27, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 25, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 },
          { row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 25, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 },
          { row := 22, weight := 1 }, { row := 29, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 29, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 },
          { row := 27, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 22, weight := 1 },
          { row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 2 }, { row := 16, weight := 2 }, { row := 18, weight := 1 },
          { row := 25, weight := 2 }, { row := 30, weight := 1 }, { row := 31, weight := 2 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 16, weight := 1 }, { row := 25, weight := 1 },
          { row := 31, weight := 1 }, { row := 33, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 31, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 31, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 31, weight := 1 }, { row := 36, weight := 1 }, { row := 38, weight := 2 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 },
          { row := 25, weight := 1 }, { row := 36, weight := 1 }, { row := 37, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 },
          { row := 25, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 32, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 32, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 31, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 22, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 32, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 33, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 36, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts11Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 15, weight := 1 }, { row := 33, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 34, weight := 1 }, { row := 35, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 34, weight := 1 }, { row := 36, weight := 2 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 34, weight := 1 }, { row := 38, weight := 2 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 27, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 2 }, { row := 37, weight := 1 }, { row := 39, weight := 3 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 30, weight := 1 }, { row := 37, weight := 2 }, { row := 39, weight := 3 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 39, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 34, weight := 1 }, { row := 38, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 33, weight := 1 }, { row := 36, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }, { row := 34, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 25, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 18, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 16, weight := 1 }, { row := 24, weight := 1 },
          { row := 29, weight := 1 }, { row := 30, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 },
          { row := 24, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 22, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 16, weight := 2 }, { row := 22, weight := 2 },
          { row := 25, weight := 1 }, { row := 27, weight := 2 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 22, weight := 1 }, { row := 25, weight := 1 },
          { row := 27, weight := 1 }, { row := 29, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 22, weight := 1 }, { row := 30, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 27, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 22, weight := 1 },
          { row := 27, weight := 1 }, { row := 28, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 },
          { row := 27, weight := 1 }, { row := 29, weight := 1 }, { row := 31, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts11 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts11Part0 ++
  farkasReceipts11Part1 ++
  farkasReceipts11Part2


/-- The complete table of 1498 row-04 Farkas receipts, concatenated in the global order
referenced by decision-tree leaves. -/
def farkasReceipts : List Certificate.AffineCover.FarkasData :=
  farkasReceipts0 ++ farkasReceipts1 ++ farkasReceipts2 ++ farkasReceipts3 ++ farkasReceipts4 ++
  farkasReceipts5 ++ farkasReceipts6 ++ farkasReceipts7 ++ farkasReceipts8 ++ farkasReceipts9 ++
  farkasReceipts10 ++ farkasReceipts11

/-- Existing receipt blocks with their checked sizes, avoiding repeated prefix traversal. -/
def farkasReceiptChunks : List (ℕ × List Certificate.AffineCover.FarkasData) :=
  [(128, farkasReceipts0),
   (128, farkasReceipts1),
   (128, farkasReceipts2),
   (128, farkasReceipts3),
   (128, farkasReceipts4),
   (128, farkasReceipts5),
   (128, farkasReceipts6),
   (128, farkasReceipts7),
   (128, farkasReceipts8),
   (128, farkasReceipts9),
   (128, farkasReceipts10),
   (90, farkasReceipts11)]

private theorem farkasReceiptChunks_sizes :
    ∀ chunk ∈ farkasReceiptChunks, chunk.1 = chunk.2.length := by
  intro chunk hMem
  simp only [farkasReceiptChunks, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Block lookup keeps the original table, order, and out-of-range default. -/
def farkasReceiptLookup (index : ℕ) : Certificate.AffineCover.FarkasData :=
  List.lookupChunks farkasReceiptChunks index { terms := [] }

theorem farkasReceiptLookup_eq_getD (index : ℕ) :
    farkasReceiptLookup index = farkasReceipts.getD index { terms := [] } := by
  have hTable : farkasReceiptChunks.flatMap Prod.snd = farkasReceipts := by
    simp only [farkasReceiptChunks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, farkasReceipts]
  have hLookup := List.lookupChunks_eq_getD_flatMap farkasReceiptChunks
    farkasReceiptChunks_sizes index { terms := [] }
  rw [hTable] at hLookup
  exact hLookup

end AtanasovRanganathan.GenusFiveRow04FixedCover
