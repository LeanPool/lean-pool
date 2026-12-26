/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module

public import LeanPool.BrillNoetherGraphs.Utilities.Subdivision.AffineCover
public import LeanPool.BrillNoetherGraphs.Utilities.Foundations.ChunkedLookup

/-!
# Sparse Farkas receipts for the row-14 closed cover

These passive row multipliers are replayed by the corresponding fixed-cover module.
The ordered blocks and their concatenation retain the global receipt indices used by its tree.
-/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow14FixedCover

open Utilities

/-- Farkas receipt block 0 for the row-14 tree, providing global indices 0 through 127. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts0Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 0, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 2, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 3, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 4, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 5, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 6, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 7, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 8, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 20, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts0Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 15, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 18, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 20, weight := 1 }] },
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
        [{ row := 15, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts0Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 14, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }] },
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
        [{ row := 9, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 18, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 }] },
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
        [{ row := 7, weight := 1 }, { row := 23, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts0Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 8, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 9, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 10, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 11, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 15, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 3, weight := 1 }, { row := 7, weight := 1 },
          { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 23, weight := 1 }] },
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
        [{ row := 15, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 24, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts0 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts0Part0 ++
  farkasReceipts0Part1 ++
  farkasReceipts0Part2 ++
  farkasReceipts0Part3


/-- Farkas receipt block 1 for the row-14 tree, providing global indices 128 through 255. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts1Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 17, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 7, weight := 1 },
          { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 16, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 3, weight := 1 }, { row := 7, weight := 1 },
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
        [{ row := 15, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 7, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 23, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 24, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts1Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 22, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 23, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 3, weight := 1 }, { row := 7, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 25, weight := 1 }] },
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
        [{ row := 15, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 22, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 7, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts1Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 0, weight := 1 }, { row := 16, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 19, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 15, weight := 1 }, { row := 18, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 16, weight := 1 }, { row := 17, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 16, weight := 1 }, { row := 18, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 23, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 20, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 17, weight := 1 }, { row := 18, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 19, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 3, weight := 1 }, { row := 6, weight := 1 },
          { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 3, weight := 1 }, { row := 6, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 6, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 6, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 },
          { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 1, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 },
          { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 },
          { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 25, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts1Part3 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 1, weight := 1 }, { row := 3, weight := 1 }, { row := 6, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 19, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 6, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 1, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 3, weight := 1 }, { row := 6, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 24, weight := 1 }] },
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
        [{ row := 11, weight := 1 }, { row := 27, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts1 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts1Part0 ++
  farkasReceipts1Part1 ++
  farkasReceipts1Part2 ++
  farkasReceipts1Part3


/-- Farkas receipt block 2 for the row-14 tree, providing global indices 256 through 346. Each
receipt specifies a positive integer combination of active affine rows for a cell constraint or
a contradiction. -/
def farkasReceipts2Part0 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 17, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 25, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 26, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 24, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 2, weight := 1 }, { row := 6, weight := 1 },
          { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 23, weight := 1 }, { row := 27, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 15, weight := 1 }, { row := 18, weight := 1 },
          { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 15, weight := 1 }, { row := 18, weight := 1 },
          { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 19, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 15, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 14, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 18, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 18, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 16, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 17, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 18, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 18, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 21, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 16, weight := 1 }, { row := 18, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts2Part1 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 0, weight := 1 }, { row := 18, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 15, weight := 1 }, { row := 18, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 16, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 20, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 19, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 18, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 23, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 21, weight := 1 }, { row := 24, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 22, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 16, weight := 1 }, { row := 17, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 17, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 17, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 15, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 18, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 16, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 19, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 15, weight := 1 }, { row := 17, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 },
          { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 1, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 },
          { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 },
          { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 },
          { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 },
          { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 17, weight := 1 }, { row := 19, weight := 1 },
          { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 19, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 19, weight := 1 }, { row := 22, weight := 1 }] },  ]
/-- Farkas receipt data. -/
def farkasReceipts2Part2 : List Certificate.AffineCover.FarkasData :=
  [
    { terms :=
        [{ row := 18, weight := 1 }, { row := 19, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 18, weight := 1 }, { row := 19, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 },
          { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 17, weight := 1 }, { row := 18, weight := 1 },
          { row := 26, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 15, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 17, weight := 1 }, { row := 19, weight := 1 },
          { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 15, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 17, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 0, weight := 1 }, { row := 19, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 15, weight := 1 }, { row := 22, weight := 1 }] },
    { terms :=
        [{ row := 13, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 18, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 17, weight := 1 }, { row := 19, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 17, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 17, weight := 1 }, { row := 23, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 17, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 18, weight := 1 }, { row := 20, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 18, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 1, weight := 1 }, { row := 19, weight := 1 }, { row := 21, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 18, weight := 1 }, { row := 24, weight := 1 }] },
    { terms :=
        [{ row := 12, weight := 1 }, { row := 18, weight := 1 }, { row := 25, weight := 1 }] },
    { terms :=
        [{ row := 14, weight := 1 }, { row := 16, weight := 1 }, { row := 17, weight := 1 }] }
    ]

/-- Farkas receipt data. -/
def farkasReceipts2 : List Certificate.AffineCover.FarkasData :=
  farkasReceipts2Part0 ++
  farkasReceipts2Part1 ++
  farkasReceipts2Part2


/-- The complete table of 347 row-14 Farkas receipts, concatenated in the global order
referenced by decision-tree leaves. -/
def farkasReceipts : List Certificate.AffineCover.FarkasData :=
  farkasReceipts0 ++ farkasReceipts1 ++ farkasReceipts2

/-- Existing receipt blocks with their checked sizes, avoiding repeated prefix traversal. -/
def farkasReceiptChunks : List (ℕ × List Certificate.AffineCover.FarkasData) :=
  [(128, farkasReceipts0),
   (128, farkasReceipts1),
   (91, farkasReceipts2)]

private theorem farkasReceiptChunks_sizes :
    ∀ chunk ∈ farkasReceiptChunks, chunk.1 = chunk.2.length := by
  intro chunk hMem
  simp only [farkasReceiptChunks, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl <;> rfl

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

/-- Receipt lookup with shared prefixes inside the existing blocks. -/
def farkasReceiptBlockedLookup (index : ℕ) : Certificate.AffineCover.FarkasData :=
  List.lookupChunksByBlock farkasReceiptChunks index { terms := [] }

theorem farkasReceiptBlockedLookup_eq : farkasReceiptBlockedLookup = farkasReceiptLookup := by
  funext index
  exact List.lookupChunksByBlock_eq farkasReceiptChunks index { terms := [] }

end AtanasovRanganathan.GenusFiveRow14FixedCover
