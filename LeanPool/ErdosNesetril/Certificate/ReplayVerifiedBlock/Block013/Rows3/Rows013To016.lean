/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block001.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block013.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block009Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block013.Rows3.Rows013To014
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block013.Rows3.Row015

/-! Check a group of gluing witnesses for block 013. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block013



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨2, 1, 0, 0, #[2, 3]⟩], [(10, ⟨#[1, 0], #[1, 0]⟩)]),
  ([⟨3, 3, 0, 0, #[1, 3, 0]⟩], [(18, ⟨#[1, 0, 2], #[1, 0, 2]⟩)]),
  ([⟨3, 3, 0, 0, #[2, 2, 0]⟩], [(21, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩], [(89, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[2, 0, 2]⟩], [(35, ⟨#[0, 2, 1], #[0, 2, 1]⟩)]),
  ([⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩], [(97, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 3]⟩], [(32, ⟨#[2, 0, 1], #[1, 2, 0]⟩)]),
  ([⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩], [(95, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩)]),
  ([⟨3, 7, 0, 0, #[1, 3, 0]⟩], [(45, ⟨#[1, 0, 2], #[1, 0, 2]⟩)]),
  ([⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩], [(111, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 7, 0, 1, #[3, 0, 1]⟩], [(59, ⟨#[0, 2, 1], #[0, 2, 1]⟩)]),
  ([⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩], [(126, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩)]),
  ([⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩], [(147, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 7, 0, 1, #[1, 0, 3]⟩], [(54, ⟨#[2, 0, 1], #[1, 2, 0]⟩)]),
  ([⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩], [(156, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨2, 1, 0, 0, #[2, 3]⟩], [(10, ⟨#[0, 1], #[0, 1]⟩)]),
  ([⟨3, 3, 0, 0, #[2, 2, 0]⟩], [(21, ⟨#[1, 0, 2], #[1, 0, 2]⟩)]),
  ([⟨4, 7, 0, 0, #[1, 2, 0, 0]⟩], [(66, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩)]),
  ([⟨3, 3, 0, 1, #[2, 0, 2]⟩], [(35, ⟨#[2, 0, 1], #[1, 2, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 016. -/
def Row016From000Column (j : Fin 35) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row016From000Check : ∀ j : Fin 35,
    16 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000[j.val]?.getD ([], [])).2 (Row016From000[j.val]?.getD ([], [])).1 = true := by
  apply forallFin_of_slices
  intro slice
  fin_cases slice
  · refine Fin.addCases (m := 8) (n := 8) ?_ ?_
    · decide +kernel
    · decide +kernel
  · refine Fin.addCases (m := 8) (n := 8) ?_ ?_
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem Row016From000OK (j : Fin 35) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row016From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block013
