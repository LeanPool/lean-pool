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

/-! Check a group of gluing witnesses for block 013. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block013



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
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
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨4, 7, 0, 1, #[1, 0, 0, 2]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 2]⟩], [(78, ⟨#[0, 3, 2, 1], #[0, 3, 2,
    1]⟩), (121, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩)]),
  ([⟨5, 29, 2, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 185, 4, 5, #[1, 1, 0,
    0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩], [(299, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩),
    (383, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (500, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩),
    (593, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩)]),
  ([⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩], [(103, ⟨#[1, 0, 2, 3], #[1, 0,
    2, 3]⟩), (194, ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩)]),
  ([⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[1, 0, 0, 1, 0]⟩, ⟨5, 185, 3, 4, #[1, 1, 0,
    0, 0]⟩, ⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩], [(304, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩),
    (394, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (495, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩),
    (599, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩)]),
  ([⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, ⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩], [(147, ⟨#[0, 1, 3, 2], #[0, 1,
    3, 2]⟩), (235, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩)]),
  ([⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 1, #[1, 0, 1,
    0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩], [(323, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩),
    (421, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (565, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩),
    (631, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩)]),
  ([⟨4, 15, 0, 2, #[2, 0, 1, 0]⟩, ⟨4, 31, 0, 1, #[2, 0, 0, 1]⟩], [(146, ⟨#[0, 2, 3, 1], #[0, 3,
    1, 2]⟩), (213, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩)]),
  ([⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 1, #[1, 0, 0,
    0, 1]⟩, ⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩], [(322, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩),
    (405, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (564, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩),
    (628, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩)]),
  ([⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 3, #[1, 0, 0,
    1, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩], [(337, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩),
    (425, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (569, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩),
    (635, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩)]),
  ([⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩, ⟨4, 31, 1, 4, #[0, 2, 1, 0]⟩], [(174, ⟨#[0, 2, 3, 1], #[0, 3,
    1, 2]⟩), (253, ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩)]),
  ([⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 5, #[1, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 7, #[1, 0, 0,
    1, 0]⟩, ⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩], [(340, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩),
    (434, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (575, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩),
    (654, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 3]⟩], [(32, ⟨#[0, 2, 1], #[0, 2, 1]⟩)]),
  ([⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩], [(95, ⟨#[0, 1, 3, 2], #[0, 1,
    3, 2]⟩), (186, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩)]),
  ([⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 4, #[1, 0, 1,
    0, 0]⟩, ⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩], [(294, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩),
    (389, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (389, ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩),
    (456, ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩)]),
  ([⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩], [(103, ⟨#[0, 1, 3, 2], #[0, 1,
    3, 2]⟩), (194, ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩)])
]

/-- The block column at an offset from column 000 in row 020. -/
def Row020From000Column (j : Fin 35) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row020From000Check : ∀ j : Fin 35,
    20 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000[j.val]?.getD ([], [])).2 (Row020From000[j.val]?.getD ([], [])).1 = true := by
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

theorem Row020From000OK (j : Fin 35) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row020From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block013
