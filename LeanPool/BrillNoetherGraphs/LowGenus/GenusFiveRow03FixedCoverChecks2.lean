/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module

public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow03FixedCoverData
public import LeanPool.BrillNoetherGraphs.LowGenus.CompactCellTreeLookup
public import LeanPool.BrillNoetherGraphs.Utilities.Subdivision.IndexedClosedCheck
import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow03CoverCodes

/-! # Kernel replay batch 2 for the independent row-03 cover

A bounded batch keeps earlier reductions out of later kernel checks.
The original cover module retains its existing declarations and auxiliary proofs. -/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow03FixedCover

open Utilities
open Certificate ExplicitPotential
open Certificate.ExplicitPotential
open Certificate.AffineCover
open GenusFiveCoreAtlas GenusFiveClosedCover Configurations

open GenusFiveRow03CoverCodes

namespace ReplayChecks2

theorem cell48_check_indexed : cell48.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0,
     0, 0, 0, 0, 3, 18, 0, 0, 0, 0, 9, 16, 3, 19], [], [], [20, 16, 16, 14, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell48 [0, 0, 22, 13, 0, 0, 21, 4]
      [28, 40, 55, 14, 54, 38, 39, 53] rfl rfl

theorem cell49_check_indexed : cell49.certificate.checkClosedRows 4
    [[], [], [13, 14, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0,
     0, 0, 0, 0, 0, 3, 18, 0, 0, 0, 0, 9, 16, 3, 19], [], [], [20, 16, 16, 21, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell49 [0, 0, 23, 13, 0, 0, 21, 4]
      [56, 57, 58, 14, 54, 38, 39, 53, 40] rfl rfl

theorem cell50_check_indexed : cell50.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0,
     0, 0, 0, 0, 3, 18, 0, 0, 0, 0, 9, 16, 3, 19], [], [], [14, 16, 16, 20, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell50 [0, 0, 24, 13, 0, 0, 21, 4]
      [41, 53, 59, 14, 54, 38, 39, 40] rfl rfl

theorem cell51_check_indexed : cell51.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 0, 0, 3, 17, 0, 0, 0, 0, 9, 18, 3, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0,
     14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell51 [0, 0, 17, 13, 0, 0, 26, 4]
      [41, 43, 44, 45, 38, 14, 39, 24] rfl rfl

theorem cell52_check_indexed : cell52.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 0, 0, 3, 17, 0, 0, 0, 0, 9, 18, 3, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 20, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell52 [0, 0, 17, 13, 0, 0, 25, 4]
      [41, 43, 44, 45, 38, 14, 39, 60, 54] rfl rfl

theorem cell53_check_indexed : cell53.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0,
     0, 0, 0, 0, 3, 17, 0, 0, 0, 0, 9, 18, 3, 19], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 20, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell53 [0, 0, 10, 13, 0, 0, 27, 4]
      [28, 30, 31, 32, 38, 14, 39, 61, 54] rfl rfl

theorem cell54_check_indexed : cell54.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 0, 0, 3, 17, 0, 0, 0, 0, 9, 18, 3, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 20, 15, 20, 15, 1, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell54 [0, 0, 17, 13, 0, 0, 28, 4]
      [41, 43, 44, 45, 38, 14, 39, 53] rfl rfl

theorem cell55_check_indexed : cell55.certificate.checkClosedRows 4
    [[], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 13, 14, 15], [0, 0, 0, 0, 16, 8, 8, 17,
     0, 0, 0, 0, 9, 14], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 14]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell55 [0, 0, 1, 6, 0, 0, 3, 4]
      [13, 14, 15, 22, 23] rfl rfl

theorem cell56_check_indexed : cell56.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17], [0, 0, 0, 0, 18, 8, 8, 19, 0, 0, 0,
     0, 9, 20], [], [], [21, 12, 12, 14, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 9, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell56 [0, 0, 16, 6, 0, 0, 7, 4]
      [28, 25, 32, 20, 21, 22, 23, 14, 24] rfl rfl

theorem cell57_check_indexed : cell57.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17], [0, 0, 0, 0, 18, 8, 8, 19, 0, 0, 0,
     0, 9, 20], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 9, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell57 [0, 0, 16, 6, 0, 0, 16, 4]
      [28, 25, 32, 20, 21, 22, 23, 14] rfl rfl

theorem cell58_check_indexed : cell58.certificate.checkClosedRows 4
    [[], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 13, 14, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 9, 14, 4, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 14]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell58 [0, 0, 1, 8, 0, 0, 3, 4]
      [13, 14, 15, 26, 27] rfl rfl

theorem cell59_check_indexed : cell59.certificate.checkClosedRows 4
    [[], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 13, 14, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 9, 14, 3, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 14]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell59 [0, 0, 1, 13, 0, 0, 3, 4]
      [13, 14, 15, 38, 39] rfl rfl

theorem cell60_check_indexed : cell60.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0,
     0, 0, 0, 0, 3, 18, 0, 0, 0, 0, 9, 16, 3, 19], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21,
     22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell60 [0, 0, 22, 13, 0, 0, 11, 4]
      [28, 40, 55, 14, 54, 38, 39, 33, 32, 20, 21] rfl rfl

theorem cell61_check_indexed : cell61.certificate.checkClosedRows 4
    [[], [], [13, 14, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
     18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 9, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell61 [0, 0, 5, 2, 0, 0, 3, 4]
      [17, 18, 19, 20, 21, 16, 15, 14] rfl rfl

theorem cell62_check_indexed : cell62.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 8, 16, 15, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell62 [0, 0, 29, 2, 0, 0, 3, 4]
      [62, 63, 15, 16, 14] rfl rfl

theorem cell63_check_indexed : cell63.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 8, 16, 15, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell63 [0, 0, 30, 2, 0, 0, 3, 4]
      [41, 64, 15, 16, 14] rfl rfl

theorem cell64_check_indexed : cell64.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
     18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 19], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 9, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell64 [0, 0, 9, 2, 0, 0, 3, 4]
      [28, 25, 29, 20, 21, 16, 15, 14] rfl rfl

theorem cell65_check_indexed : cell65.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 8, 17, 18, 19], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 7, 18], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell65 [0, 0, 10, 2, 0, 0, 3, 4]
      [28, 30, 31, 32, 16, 15, 14] rfl rfl

theorem cell66_check_indexed : cell66.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 8, 16, 15, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell66 [0, 0, 31, 2, 0, 0, 3, 4]
      [28, 65, 15, 16, 14] rfl rfl

theorem cell67_check_indexed : cell67.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 17, 17,
     18, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 21, 12, 12, 22, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell67 [0, 0, 29, 32, 0, 0, 3, 33]
      [62, 63, 15, 66, 67, 68, 69, 70, 71, 72] rfl rfl

theorem cell68_check_indexed : cell68.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 17, 17,
     18, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 21, 12, 12, 22, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell68 [0, 0, 31, 32, 0, 0, 3, 33]
      [28, 65, 15, 66, 67, 68, 69, 70, 71, 72] rfl rfl

theorem cell69_check_indexed : cell69.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 17, 18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 21, 12, 12, 17, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell69 [0, 0, 29, 34, 0, 0, 3, 33]
      [62, 63, 15, 26, 72, 73, 69, 70, 71] rfl rfl

theorem cell70_check_indexed : cell70.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 20, 19, 21, 22]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell70 [0, 0, 29, 35, 0, 0, 3, 36]
      [62, 63, 15, 26, 74, 75, 76, 77, 69, 70] rfl rfl

theorem cell71_check_indexed : cell71.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0,
     22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell71 [0, 0, 29, 35, 0, 0, 3, 37]
      [62, 63, 15, 26, 74, 75, 76, 78, 79, 80, 81] rfl rfl

end ReplayChecks2

end AtanasovRanganathan.GenusFiveRow03FixedCover
