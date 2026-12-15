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

/-! # Kernel replay batch 1 for the independent row-03 cover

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

namespace ReplayChecks1

theorem cell24_check_indexed : cell24.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0,
     0, 0, 17, 8, 8, 18, 0, 0, 0, 0, 9, 19], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell24 [0, 0, 10, 6, 0, 0, 14, 4]
      [28, 30, 31, 32, 22, 23, 14, 40] rfl rfl

theorem cell25_check_indexed : cell25.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 20, 16,
     21, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell25 [0, 0, 17, 8, 0, 0, 18, 4]
      [41, 43, 44, 45, 26, 14, 27, 46, 20, 21] rfl rfl

theorem cell26_check_indexed : cell26.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 20, 16,
     21, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell26 [0, 0, 10, 8, 0, 0, 16, 4]
      [28, 30, 31, 32, 26, 14, 27, 25, 20, 21] rfl rfl

theorem cell27_check_indexed : cell27.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     20, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell27 [0, 0, 10, 8, 0, 0, 14, 4]
      [28, 30, 31, 32, 26, 14, 27, 40] rfl rfl

theorem cell28_check_indexed : cell28.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 8, 8, 18, 0, 0, 0, 0, 9, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21,
     0, 0, 0, 0, 0, 0, 0, 0, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell28 [0, 0, 17, 6, 0, 0, 19, 4]
      [41, 43, 44, 45, 22, 23, 14, 47, 48, 49, 50] rfl rfl

theorem cell29_check_indexed : cell29.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0,
     20, 21, 0, 0, 0, 0, 0, 0, 0, 0, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell29 [0, 0, 17, 8, 0, 0, 19, 4]
      [41, 43, 44, 45, 26, 14, 27, 47, 48, 49, 50] rfl rfl

theorem cell30_check_indexed : cell30.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 0, 0, 3, 17, 0, 0, 0, 0, 9, 18, 3, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0,
     20, 21, 0, 0, 0, 0, 0, 0, 0, 0, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell30 [0, 0, 17, 13, 0, 0, 19, 4]
      [41, 43, 44, 45, 38, 14, 39, 47, 48, 49, 50] rfl rfl

theorem cell31_check_indexed : cell31.certificate.checkClosedRows 4
    [[], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 13, 14, 15, 16], [0,
     0, 0, 0, 17, 8, 8, 18, 0, 0, 0, 0, 9, 19], [], [], [20, 19, 19, 21, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell31 [0, 0, 20, 6, 0, 0, 21, 4]
      [51, 52, 13, 16, 22, 23, 14, 53, 40, 54] rfl rfl

theorem cell32_check_indexed : cell32.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0,
     0, 0, 18, 8, 8, 19, 0, 0, 0, 0, 9, 16], [], [], [20, 16, 16, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell32 [0, 0, 22, 6, 0, 0, 21, 4]
      [28, 40, 55, 14, 54, 22, 23, 53] rfl rfl

theorem cell33_check_indexed : cell33.certificate.checkClosedRows 4
    [[], [], [13, 14, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0,
     0, 0, 0, 18, 8, 8, 19, 0, 0, 0, 0, 9, 16], [], [], [20, 16, 16, 21, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell33 [0, 0, 23, 6, 0, 0, 21, 4]
      [56, 57, 58, 14, 54, 22, 23, 53, 40] rfl rfl

theorem cell34_check_indexed : cell34.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0,
     0, 0, 18, 8, 8, 19, 0, 0, 0, 0, 9, 16], [], [], [14, 16, 16, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell34 [0, 0, 24, 6, 0, 0, 21, 4]
      [41, 53, 59, 14, 54, 22, 23, 40] rfl rfl

theorem cell35_check_indexed : cell35.certificate.checkClosedRows 4
    [[], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 13, 14, 15, 16], [0,
     0, 0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [20, 18, 18, 21, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell35 [0, 0, 20, 8, 0, 0, 21, 4]
      [51, 52, 13, 16, 26, 14, 27, 53, 40, 54] rfl rfl

theorem cell36_check_indexed : cell36.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0,
     0, 0, 18, 4, 0, 0, 0, 0, 0, 0, 9, 16, 4, 19], [], [], [20, 16, 16, 14, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell36 [0, 0, 22, 8, 0, 0, 21, 4]
      [28, 40, 55, 14, 54, 26, 27, 53] rfl rfl

theorem cell37_check_indexed : cell37.certificate.checkClosedRows 4
    [[], [], [13, 14, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0,
     0, 0, 0, 18, 4, 0, 0, 0, 0, 0, 0, 9, 16, 4, 19], [], [], [20, 16, 16, 21, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell37 [0, 0, 23, 8, 0, 0, 21, 4]
      [56, 57, 58, 14, 54, 26, 27, 53, 40] rfl rfl

theorem cell38_check_indexed : cell38.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0,
     0, 0, 18, 4, 0, 0, 0, 0, 0, 0, 9, 16, 4, 19], [], [], [14, 16, 16, 20, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 16]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell38 [0, 0, 24, 8, 0, 0, 21, 4]
      [41, 53, 59, 14, 54, 26, 27, 40] rfl rfl

theorem cell39_check_indexed : cell39.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 8, 8, 18, 0, 0, 0, 0, 9, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 20, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 19, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell39 [0, 0, 17, 6, 0, 0, 25, 4]
      [41, 43, 44, 45, 22, 23, 14, 60, 54] rfl rfl

theorem cell40_check_indexed : cell40.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0,
     14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 20, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell40 [0, 0, 17, 8, 0, 0, 26, 4]
      [41, 43, 44, 45, 26, 14, 27, 24] rfl rfl

theorem cell41_check_indexed : cell41.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 20, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell41 [0, 0, 17, 8, 0, 0, 25, 4]
      [41, 43, 44, 45, 26, 14, 27, 60, 54] rfl rfl

theorem cell42_check_indexed : cell42.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0,
     0, 0, 17, 8, 8, 18, 0, 0, 0, 0, 9, 19], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 20, 15, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 19, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell42 [0, 0, 10, 6, 0, 0, 27, 4]
      [28, 30, 31, 32, 22, 23, 14, 61, 54] rfl rfl

theorem cell43_check_indexed : cell43.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 20, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell43 [0, 0, 10, 8, 0, 0, 27, 4]
      [28, 30, 31, 32, 26, 14, 27, 61, 54] rfl rfl

theorem cell44_check_indexed : cell44.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 8, 8, 18, 0, 0, 0, 0, 9, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15,
     0, 0, 0, 0, 0, 0, 0, 0, 20, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell44 [0, 0, 17, 6, 0, 0, 26, 4]
      [41, 43, 44, 45, 22, 23, 14, 24] rfl rfl

theorem cell45_check_indexed : cell45.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 8, 8, 18, 0, 0, 0, 0, 9, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 20, 15, 20, 15, 1, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell45 [0, 0, 17, 6, 0, 0, 28, 4]
      [41, 43, 44, 45, 22, 23, 14, 53] rfl rfl

theorem cell46_check_indexed : cell46.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16], [0, 0,
     0, 0, 17, 4, 0, 0, 0, 0, 0, 0, 9, 18, 4, 19], [], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 20, 15, 20, 15, 1, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell46 [0, 0, 17, 8, 0, 0, 28, 4]
      [41, 43, 44, 45, 26, 14, 27, 53] rfl rfl

theorem cell47_check_indexed : cell47.certificate.checkClosedRows 4
    [[], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 13, 14, 15, 16], [0,
     0, 0, 0, 0, 0, 3, 17, 0, 0, 0, 0, 9, 18, 3, 19], [], [], [20, 18, 18, 21, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell47 [0, 0, 20, 13, 0, 0, 21, 4]
      [51, 52, 13, 16, 38, 14, 39, 53, 40, 54] rfl rfl

end ReplayChecks1

end AtanasovRanganathan.GenusFiveRow03FixedCover
