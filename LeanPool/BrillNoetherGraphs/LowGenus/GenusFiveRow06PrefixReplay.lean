/-
Copyright (c) 2026 Nathan Pflueger and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger, Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow06FixedCoverData
public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow06CoverReceipts
public import LeanPool.BrillNoetherGraphs.LowGenus.PairedCoverReplay

/-! Replay a block of row-06 subtrees independently of the cover assembly.
Each input lists the split indices and branch choices on the path to its subtree. -/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow06FixedCover.PrefixReplay

open Utilities
open Certificate ExplicitPotential
open Certificate.AffineCover
open GenusFiveCoreAtlas GenusFiveClosedCover GenusFiveRow06CoverBase

private def coneAt (index : ℕ) : List (ExplicitPotential.AffineForm 12) :=
  (cells.getDByBlock index
    { divisor := fun _ => 0
      witness := fun _ =>
        { alpha := fun _ => 0
          beta := fun _ => 0
          potential := fun _ => 0 }
      cone := [] }).cone

private theorem coneAt_eq (index : ℕ) : coneAt index = CellTree.coneAt cells index := by
  unfold coneAt CellTree.coneAt
  rw [List.getDByBlock_eq]

private theorem cells_count : 483 = cells.length := by
  decide +kernel

/-- Read the active rows along a path starting at the chamber's base rows. -/
def context (path : List (ℕ × Bool)) : List (ExplicitPotential.AffineForm 12) :=
  base ++ path.map fun (index, nonnegative) =>
    let form := splitForms.getD index 0
    if nonnegative then form else form.violation

private theorem checkPaired_of_kernel (tree : CompactCellTree)
    (active : List (ExplicitPotential.AffineForm 12))
    (checked : tree.checkKernelTree splitForms farkasReceiptBlockedLookup
      483 coneAt active = true) :
    tree.checkPaired splitForms farkasReceiptLookup cells active = true := by
  rw [← farkasReceiptBlockedLookup_eq]
  exact CompactCellTree.checkPaired_of_checkWithOpposites
    (CompactCellTree.checkKernelTree_eq tree splitForms farkasReceiptBlockedLookup
      cells active 483 coneAt cells_count coneAt_eq ▸ checked)

/-- Replay the receipt tree for row-06 subtree 20. -/
theorem treePart20_checked :
    treePart20.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 21. -/
theorem treePart21_checked :
    treePart21.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, true), (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 22. -/
theorem treePart22_checked :
    treePart22.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, true), (5, false), (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 23. -/
theorem treePart23_checked :
    treePart23.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, true), (5, false), (6, false), (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 24. -/
theorem treePart24_checked :
    treePart24.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, true), (5, false), (6, false), (7, false),
        (8, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 25. -/
theorem treePart25_checked :
    treePart25.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, true), (5, false), (6, false), (7, false),
        (8, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 26. -/
theorem treePart26_checked :
    treePart26.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 27. -/
theorem treePart27_checked :
    treePart27.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, true), (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 28. -/
theorem treePart28_checked :
    treePart28.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, true), (5, false),
        (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 29. -/
theorem treePart29_checked :
    treePart29.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, true), (5, false),
        (6, false), (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 30. -/
theorem treePart30_checked :
    treePart30.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, true), (5, false),
        (6, false), (7, false), (8, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 31. -/
theorem treePart31_checked :
    treePart31.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, true), (5, false),
        (6, false), (7, false), (8, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 32. -/
theorem treePart32_checked :
    treePart32.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, true),
        (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 33. -/
theorem treePart33_checked :
    treePart33.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, true),
        (5, false), (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 34. -/
theorem treePart34_checked :
    treePart34.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, true),
        (5, false), (6, false), (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 35. -/
theorem treePart35_checked :
    treePart35.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, true),
        (5, false), (6, false), (7, false), (14, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 36. -/
theorem treePart36_checked :
    treePart36.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, true),
        (5, false), (6, false), (7, false), (14, false), (15, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 37. -/
theorem treePart37_checked :
    treePart37.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, true),
        (5, false), (6, false), (7, false), (14, false), (15, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 38. -/
theorem treePart38_checked :
    treePart38.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, false),
        (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 39. -/
theorem treePart39_checked :
    treePart39.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, false),
        (5, false), (16, true), (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 40. -/
theorem treePart40_checked :
    treePart40.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, false),
        (5, false), (16, true), (6, false), (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 41. -/
theorem treePart41_checked :
    treePart41.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, false),
        (5, false), (16, true), (6, false), (7, false), (14, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 42. -/
theorem treePart42_checked :
    treePart42.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, false),
        (5, false), (16, true), (6, false), (7, false), (14, false),
        (15, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 43. -/
theorem treePart43_checked :
    treePart43.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, false),
        (5, false), (16, true), (6, false), (7, false), (14, false),
        (15, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 44. -/
theorem treePart44_checked :
    treePart44.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, true), (2, false), (3, false), (4, false),
        (9, false), (10, false), (11, false), (12, false), (13, false),
        (5, false), (16, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 45. -/
theorem treePart45_checked :
    treePart45.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, true), (4, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 46. -/
theorem treePart46_checked :
    treePart46.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, true), (4, false), (17, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 47. -/
theorem treePart47_checked :
    treePart47.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, true), (4, false), (17, false),
        (18, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 48. -/
theorem treePart48_checked :
    treePart48.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, true), (4, false), (17, false),
        (18, false), (19, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 49. -/
theorem treePart49_checked :
    treePart49.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, true), (4, false), (17, false),
        (18, false), (19, false), (20, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 50. -/
theorem treePart50_checked :
    treePart50.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, true), (4, false), (17, false),
        (18, false), (19, false), (20, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 51. -/
theorem treePart51_checked :
    treePart51.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, true), (17, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 52. -/
theorem treePart52_checked :
    treePart52.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, true), (17, false),
        (18, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 53. -/
theorem treePart53_checked :
    treePart53.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, true), (17, false),
        (18, false), (19, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 54. -/
theorem treePart54_checked :
    treePart54.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, true), (17, false),
        (18, false), (19, false), (20, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 55. -/
theorem treePart55_checked :
    treePart55.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, true), (17, false),
        (18, false), (19, false), (20, false), (21, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 56. -/
theorem treePart56_checked :
    treePart56.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, true), (17, false),
        (18, false), (19, false), (20, false), (21, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 57. -/
theorem treePart57_checked :
    treePart57.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 58. -/
theorem treePart58_checked :
    treePart58.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, true), (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 59. -/
theorem treePart59_checked :
    treePart59.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, true), (5, false), (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 60. -/
theorem treePart60_checked :
    treePart60.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, true), (5, false), (6, false), (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 61. -/
theorem treePart61_checked :
    treePart61.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, true), (5, false), (6, false), (7, false), (8, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 62. -/
theorem treePart62_checked :
    treePart62.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, true), (5, false), (6, false), (7, false), (8, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 63. -/
theorem treePart63_checked :
    treePart63.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 64. -/
theorem treePart64_checked :
    treePart64.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, true), (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 65. -/
theorem treePart65_checked :
    treePart65.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, true), (5, false), (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 66. -/
theorem treePart66_checked :
    treePart66.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, true), (5, false), (6, false),
        (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 67. -/
theorem treePart67_checked :
    treePart67.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, true), (5, false), (6, false),
        (7, false), (8, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 68. -/
theorem treePart68_checked :
    treePart68.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, true), (5, false), (6, false),
        (7, false), (8, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 69. -/
theorem treePart69_checked :
    treePart69.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, true), (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 70. -/
theorem treePart70_checked :
    treePart70.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, true), (5, false),
        (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 71. -/
theorem treePart71_checked :
    treePart71.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, true), (5, false),
        (6, false), (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 72. -/
theorem treePart72_checked :
    treePart72.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, true), (5, false),
        (6, false), (7, false), (8, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 73. -/
theorem treePart73_checked :
    treePart73.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, true), (5, false),
        (6, false), (7, false), (8, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 74. -/
theorem treePart74_checked :
    treePart74.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, false), (5, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 75. -/
theorem treePart75_checked :
    treePart75.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, false), (5, false),
        (6, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 76. -/
theorem treePart76_checked :
    treePart76.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, false), (5, false),
        (6, false), (7, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 77. -/
theorem treePart77_checked :
    treePart77.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, false), (5, false),
        (6, false), (7, false), (22, true), (8, true)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 78. -/
theorem treePart78_checked :
    treePart78.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, false), (5, false),
        (6, false), (7, false), (22, true), (8, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

/-- Replay the receipt tree for row-06 subtree 79. -/
theorem treePart79_checked :
    treePart79.checkPaired splitForms farkasReceiptLookup cells
      (context [(0, true), (1, false), (3, false), (4, false), (17, false),
        (18, false), (19, false), (20, false), (21, false), (5, false),
        (6, false), (7, false), (22, false)]) = true := by
  apply checkPaired_of_kernel
  decide +kernel

end AtanasovRanganathan.GenusFiveRow06FixedCover.PrefixReplay
