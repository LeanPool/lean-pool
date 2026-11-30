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

/-! # Kernel replay batch 3 for the independent row-03 cover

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

namespace ReplayChecks3

theorem cell72_check_indexed : cell72.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 17, 18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 21, 12, 12, 17, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 34, 0, 0, 3, 33]
      [28, 65, 15, 26, 72, 73, 69, 70, 71] (by rfl)

theorem cell73_check_indexed : cell73.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 20, 19, 21, 22]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 35, 0, 0, 3, 36]
      [28, 65, 15, 26, 74, 75, 76, 77, 69, 70] (by rfl)

theorem cell74_check_indexed : cell74.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0,
     22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 35, 0, 0, 3, 37]
      [28, 65, 15, 26, 74, 75, 76, 78, 79, 80, 81] (by rfl)

theorem cell75_check_indexed : cell75.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 17, 18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 17, 12, 12, 21, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 29, 38, 0, 0, 3, 33]
      [62, 63, 15, 38, 71, 82, 69, 70, 72] (by rfl)

theorem cell76_check_indexed : cell76.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 17, 18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 17, 12, 12, 21, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 38, 0, 0, 3, 33]
      [28, 65, 15, 38, 71, 82, 69, 70, 72] (by rfl)

theorem cell77_check_indexed : cell77.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 3], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 20, 19, 21, 22]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 29, 39, 0, 0, 3, 40]
      [62, 63, 15, 38, 83, 84, 85, 86, 69, 70] (by rfl)

theorem cell78_check_indexed : cell78.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 20, 18, 0, 0, 0, 0, 0, 0,
     21, 15]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 29, 35, 0, 0, 3, 41]
      [62, 63, 15, 26, 74, 75, 76, 87, 88] (by rfl)

theorem cell79_check_indexed : cell79.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0,
     19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 29, 35, 0, 0, 3, 42]
      [62, 63, 15, 26, 74, 75, 76, 72] (by rfl)

theorem cell80_check_indexed : cell80.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 3], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0,
     22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 29, 39, 0, 0, 3, 43]
      [62, 63, 15, 38, 83, 84, 85, 89, 90, 91, 92] (by rfl)

theorem cell81_check_indexed : cell81.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 3], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 20, 19, 21, 22]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 39, 0, 0, 3, 40]
      [28, 65, 15, 38, 83, 84, 85, 86, 69, 70] (by rfl)

theorem cell82_check_indexed : cell82.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0,
     19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 35, 0, 0, 3, 42]
      [28, 65, 15, 26, 74, 75, 76, 72] (by rfl)

theorem cell83_check_indexed : cell83.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 3], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0,
     22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 39, 0, 0, 3, 43]
      [28, 65, 15, 38, 83, 84, 85, 89, 90, 91, 92] (by rfl)

theorem cell84_check_indexed : cell84.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 17, 17,
     18, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 21, 12, 12, 22, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 32, 0, 0, 3, 33]
      [41, 64, 15, 66, 67, 68, 69, 70, 71, 72] (by rfl)

theorem cell85_check_indexed : cell85.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 17, 18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 21, 12, 12, 17, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 34, 0, 0, 3, 33]
      [41, 64, 15, 26, 72, 73, 69, 70, 71] (by rfl)

theorem cell86_check_indexed : cell86.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 20, 19, 21, 22]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 35, 0, 0, 3, 36]
      [41, 64, 15, 26, 74, 75, 76, 77, 69, 70] (by rfl)

theorem cell87_check_indexed : cell87.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0,
     22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 35, 0, 0, 3, 37]
      [41, 64, 15, 26, 74, 75, 76, 78, 79, 80, 81] (by rfl)

theorem cell88_check_indexed : cell88.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 17, 18, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     7, 15], [0, 0, 0, 0, 17, 12, 12, 21, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 38, 0, 0, 3, 33]
      [41, 64, 15, 38, 71, 82, 69, 70, 72] (by rfl)

theorem cell89_check_indexed : cell89.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 3], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 20, 19, 21, 22]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 39, 0, 0, 3, 40]
      [41, 64, 15, 38, 83, 84, 85, 86, 69, 70] (by rfl)

theorem cell90_check_indexed : cell90.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 4], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0,
     19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 35, 0, 0, 3, 42]
      [41, 64, 15, 26, 74, 75, 76, 72] (by rfl)

theorem cell91_check_indexed : cell91.certificate.checkClosedRows 4
    [[], [], [0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 19, 3], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 0, 0, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0,
     22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 30, 39, 0, 0, 3, 43]
      [41, 64, 15, 38, 83, 84, 85, 89, 90, 91, 92] (by rfl)

theorem cell92_check_indexed : cell92.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 17, 17,
     18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 15], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 20, 15, 15, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 19, 15]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 29, 44, 0, 0, 3, 45]
      [62, 63, 15, 93, 94, 95, 88, 96, 97] (by rfl)

theorem cell93_check_indexed : cell93.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 17, 17,
     18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 15], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 20, 15, 15, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 19, 15]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 44, 0, 0, 3, 45]
      [28, 65, 15, 93, 94, 95, 88, 96, 97] (by rfl)

theorem cell94_check_indexed : cell94.certificate.checkClosedRows 4
    [[], [], [13, 6, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 19, 15], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 20, 15, 15, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 19, 15]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 29, 46, 0, 0, 3, 45]
      [62, 63, 15, 26, 97, 98, 88, 96] (by rfl)

theorem cell95_check_indexed : cell95.certificate.checkClosedRows 4
    [[], [], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 16, 4, 0, 0,
     0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 19, 15], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 7, 15], [0, 0, 0, 0, 20, 15, 15, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 19, 15]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingWitnessCodes [0, 0, 31, 46, 0, 0, 3, 45]
      [28, 65, 15, 26, 97, 98, 88, 96] (by rfl)

end ReplayChecks3

end AtanasovRanganathan.GenusFiveRow03FixedCover
