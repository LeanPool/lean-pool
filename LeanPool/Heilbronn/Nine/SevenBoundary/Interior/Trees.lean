/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk0
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk1
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk2
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk3
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk4
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk5
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk6
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk7
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk8
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk9
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk10
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk11
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk12
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk13
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk14
public import LeanPool.Heilbronn.Nine.SevenBoundary.Interior.Trees.Chunk15

/-! # Seven-boundary interior cover: all cases

The trees of the 334 cases (4 single-point, 330 pairs), collected from the chunks
`Heilbronn.Nine.SevenInterior.Trees.ChunkN`, each checked there by the kernel. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Nine.SevenInterior.Trees

open Cover Model

/-- All the cases with their trees. -/
noncomputable def allCases : List (List ℕ × Cover.Tree Split) :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9
      ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15

theorem allCases_ok : ∀ p ∈ allCases, checkTree (spec p.1) [] p.2 = true := by
  intro p hp
  have h : allCases.all (fun p => checkTree (spec p.1) [] p.2) = true := by
    simp only [allCases, List.all_append, chunk0_ok, chunk1_ok, chunk2_ok, chunk3_ok, chunk4_ok,
        chunk5_ok, chunk6_ok, chunk7_ok, chunk8_ok, chunk9_ok, chunk10_ok, chunk11_ok, chunk12_ok,
        chunk13_ok, chunk14_ok, chunk15_ok, Bool.and_self]
  exact List.all_eq_true.1 h p hp

/-- The cases covered. -/
def caseKeys : List (List ℕ) := [[38], [40], [43], [47], [6, 7], [6, 8], [6, 11], [6, 12],
    [6, 14], [6, 15], [6, 16], [6, 17], [6, 22], [6, 25], [6, 26], [6, 27], [6, 28], [6, 31],
    [6, 32], [6, 33], [6, 34], [6, 35], [6, 36], [6, 39], [6, 44], [6, 45], [6, 46], [6, 48],
    [6, 49], [6, 50], [6, 55], [7, 10], [7, 13], [7, 22], [7, 23], [7, 24], [7, 28], [7, 29],
    [7, 30], [7, 39], [7, 41], [7, 42], [7, 55], [8, 10], [8, 13], [8, 22], [8, 23], [8, 24],
    [8, 28], [8, 29], [8, 30], [8, 39], [8, 41], [8, 42], [8, 55], [10, 11], [10, 12], [10, 14],
    [10, 15], [10, 16], [10, 17], [10, 22], [10, 25], [10, 26], [10, 27], [10, 28], [10, 31],
    [10, 32], [10, 33], [10, 34], [10, 35], [10, 36], [10, 39], [10, 44], [10, 45], [10, 46],
    [10, 48], [10, 49], [10, 50], [10, 55], [11, 13], [11, 22], [11, 23], [11, 24], [11, 28],
    [11, 29], [11, 30], [11, 39], [11, 41], [11, 42], [11, 55], [12, 13], [12, 22], [12, 23],
    [12, 24], [12, 28], [12, 29], [12, 30], [12, 39], [12, 41], [12, 42], [12, 55], [13, 14],
    [13, 15], [13, 16], [13, 17], [13, 22], [13, 25], [13, 26], [13, 27], [13, 28], [13, 31],
    [13, 32], [13, 33], [13, 34], [13, 35], [13, 36], [13, 39], [13, 44], [13, 45], [13, 46],
    [13, 48], [13, 49], [13, 50], [13, 55], [14, 22], [14, 23], [14, 24], [14, 28], [14, 29],
    [14, 30], [14, 39], [14, 41], [14, 42], [14, 55], [15, 22], [15, 23], [15, 24], [15, 28],
    [15, 29], [15, 30], [15, 39], [15, 41], [15, 42], [15, 55], [16, 22], [16, 23], [16, 24],
    [16, 28], [16, 29], [16, 30], [16, 39], [16, 41], [16, 42], [17, 22], [17, 23], [17, 24],
    [17, 28],
    [17, 29],
    [17, 30],
    [17, 39],
    [17, 41],
    [17, 42],
    [22, 23],
    [22, 24],
    [22, 25],
    [22, 26],
    [22, 27],
    [22, 29],
    [22, 30],
    [22, 31],
    [22, 32],
    [22, 33],
    [22, 34],
    [22, 35],
    [22, 36],
    [22, 41],
    [22, 42],
    [22, 45],
    [22, 46],
    [22, 48],
    [22, 49],
    [22, 50],
    [22, 55],
    [23, 25],
    [23, 26],
    [23, 27],
    [23, 28],
    [23, 31],
    [23, 32],
    [23, 33],
    [23, 34],
    [23, 35],
    [23, 36],
    [23, 39],
    [23, 44],
    [23, 45],
    [23, 46],
    [23, 48],
    [23, 49],
    [23, 50],
    [23, 55],
    [24, 25],
    [24, 26],
    [24, 27],
    [24, 28],
    [24, 31],
    [24, 32],
    [24, 33],
    [24, 34],
    [24, 35],
    [24, 36],
    [24, 44],
    [24, 45],
    [24, 46],
    [24, 48],
    [24, 49],
    [24, 50],
    [24, 55],
    [25, 28],
    [25, 29],
    [25, 30],
    [25, 39],
    [25, 41],
    [25, 42],
    [25, 55],
    [26, 28],
    [26, 29],
    [26, 30],
    [26, 39],
    [26, 41],
    [26, 42],
    [26, 55],
    [27, 28],
    [27, 29],
    [27, 30],
    [27, 39],
    [27, 41],
    [27, 42],
    [27, 55],
    [28, 29],
    [28, 30],
    [28, 31],
    [28, 32],
    [28, 33],
    [28, 34],
    [28, 35],
    [28, 36],
    [28, 41],
    [28, 42],
    [28, 44],
    [28, 45],
    [28, 46],
    [28, 48],
    [28, 49],
    [28, 50],
    [28, 55],
    [29, 31],
    [29, 32],
    [29, 33],
    [29, 34],
    [29, 35],
    [29, 36],
    [29, 39],
    [29, 44],
    [29, 45],
    [29, 46],
    [29, 48],
    [29, 49],
    [29, 50],
    [29, 55],
    [30, 31],
    [30, 32],
    [30, 33],
    [30, 34],
    [30, 35],
    [30, 36],
    [30, 39],
    [30, 44],
    [30, 45],
    [30, 46],
    [30, 48],
    [30, 49],
    [30, 50],
    [30, 55],
    [31, 39],
    [31, 41],
    [31, 42],
    [31, 55],
    [32, 39],
    [32, 41],
    [32, 42],
    [32, 55],
    [33, 39],
    [33, 41],
    [33, 42],
    [33, 55],
    [34, 39],
    [34, 41],
    [34, 42],
    [35, 39],
    [35, 41],
    [35, 42],
    [36, 39],
    [36, 41],
    [36, 42],
    [39, 41],
    [39, 42],
    [39, 44],
    [39, 45],
    [39, 46],
    [39, 48],
    [39, 49],
    [39, 50],
    [39, 55],
    [41, 44],
    [41, 45],
    [41, 46],
    [41, 48],
    [41, 49],
    [41, 50],
    [41, 55],
    [42, 44],
    [42, 45],
    [42, 46],
    [42, 48],
    [42, 49],
    [42, 50],
    [42, 55],
    [44, 55],
    [45, 55],
    [46, 55],
    [22, 44],
    [24, 39]]

theorem caseKeys_eq : allCases.map Prod.fst = caseKeys := by decide +kernel

end Heilbronn.Nine.SevenInterior.Trees
