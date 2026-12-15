/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module


public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow04CoverBase
import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow04CoverCodes

/-! **Independent generated check.** This module provides an additional generated proof of row 04
and is not imported by the main `LowGenus` root.

Generated cell chunk 0 of 2 for the AR row-04 chamber cover
(cells 0-97).  Split across modules because the kernel cost of
replaying a cell is cumulative within one Lean process. -/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow04CoverCells0

open Utilities

open Certificate ExplicitPotential
open Certificate.ExplicitPotential
open Certificate.AffineCover
open GenusFiveCoreAtlas GenusFiveClosedCover Configurations
open GenusFiveRow04CoverBase GenusFiveRow04CoverCodes

/-- Closed-cover cell 0 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 3, 0, 0, 4]`; `cell0_check` verifies its
explicit-potential certificate. -/
def cell0 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 3, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell0_check_indexed : cell0.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 21, 22, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell0 [0, 1, 0, 2, 3, 0, 0, 4]
      [13, 14, 15, 16, 17, 18, 19, 20, 21, 22] rfl rfl

theorem cell0_check :
    cell0.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 3, 0, 0, 4] witnessGeometryChecked (by decide))
      cell0_check_indexed

/-- Closed-cover cell 1 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 3, 0, 0, 5]`; `cell1_check` verifies its
explicit-potential certificate. -/
def cell1 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 3, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1]] }

private theorem cell1_check_indexed : cell1.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 7, 0, 0, 0, 0, 10, 18, 22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell1 [0, 1, 0, 2, 3, 0, 0, 5]
      [13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25] rfl rfl

theorem cell1_check :
    cell1.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 3, 0, 0, 5] witnessGeometryChecked (by decide))
      cell1_check_indexed

/-- Closed-cover cell 2 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 3, 0, 0, 6]`; `cell2_check` verifies its
explicit-potential certificate. -/
def cell2 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 3, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell2_check_indexed : cell2.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 7, 22, 23, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell2 [0, 1, 0, 2, 3, 0, 0, 6]
      [13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26] rfl rfl

theorem cell2_check :
    cell2.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 3, 0, 0, 6] witnessGeometryChecked (by decide))
      cell2_check_indexed

/-- Closed-cover cell 3 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 3, 0, 0, 7]`; `cell3_check` verifies its
explicit-potential certificate. -/
def cell3 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 3, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell3_check_indexed : cell3.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 21, 22, 23, 22, 0, 0, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell3 [0, 1, 0, 2, 3, 0, 0, 7]
      [13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 29] rfl rfl

theorem cell3_check :
    cell3.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 3, 0, 0, 7] witnessGeometryChecked (by decide))
      cell3_check_indexed

/-- Closed-cover cell 4 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 8, 0, 0, 4]`; `cell4_check` verifies its
explicit-potential certificate. -/
def cell4 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 8, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell4_check_indexed : cell4.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 4, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 23, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell4 [0, 1, 0, 2, 8, 0, 0, 4]
      [13, 14, 15, 16, 17, 18, 30, 31, 32, 21, 22] rfl rfl

theorem cell4_check :
    cell4.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 8, 0, 0, 4] witnessGeometryChecked (by decide))
      cell4_check_indexed

/-- Closed-cover cell 5 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 9, 0, 0, 4]`; `cell5_check` verifies its
explicit-potential certificate. -/
def cell5 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 9, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell5_check_indexed : cell5.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 19, 20, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 22, 23, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell5 [0, 1, 0, 2, 9, 0, 0, 4]
      [13, 14, 15, 16, 17, 18, 33, 32, 30, 21, 22] rfl rfl

theorem cell5_check :
    cell5.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 9, 0, 0, 4] witnessGeometryChecked (by decide))
      cell5_check_indexed

/-- Closed-cover cell 6 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 10, 0, 0, 4]`; `cell6_check` verifies its
explicit-potential certificate. -/
def cell6 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 10, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell6_check_indexed : cell6.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 19, 20, 19, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 22, 23, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell6 [0, 1, 0, 2, 10, 0, 0, 4]
      [13, 14, 15, 16, 17, 18, 34, 35, 36, 21, 22] rfl rfl

theorem cell6_check :
    cell6.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 10, 0, 0, 4] witnessGeometryChecked (by decide))
      cell6_check_indexed

/-- Closed-cover cell 7 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 8, 0, 0, 5]`; `cell7_check` verifies its
explicit-potential certificate. -/
def cell7 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 8, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell7_check_indexed : cell7.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 4, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 7, 0, 0, 0, 0, 10, 18, 23,
     24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell7 [0, 1, 0, 2, 8, 0, 0, 5]
      [13, 14, 15, 16, 17, 18, 30, 31, 32, 23, 24, 25] rfl rfl

theorem cell7_check :
    cell7.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 8, 0, 0, 5] witnessGeometryChecked (by decide))
      cell7_check_indexed

/-- Closed-cover cell 8 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 8, 0, 0, 6]`; `cell8_check` verifies its
explicit-potential certificate. -/
def cell8 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 8, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell8_check_indexed : cell8.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 4, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 7, 23, 24, 0, 0, 10, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell8 [0, 1, 0, 2, 8, 0, 0, 6]
      [13, 14, 15, 16, 17, 18, 30, 31, 32, 23, 24, 26] rfl rfl

theorem cell8_check :
    cell8.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 8, 0, 0, 6] witnessGeometryChecked (by decide))
      cell8_check_indexed

/-- Closed-cover cell 9 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 8, 0, 0, 7]`; `cell9_check` verifies its
explicit-potential certificate. -/
def cell9 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 8, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell9_check_indexed : cell9.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 0, 0, 4, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 23, 24, 23, 0, 0, 0, 0, 10, 18]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell9 [0, 1, 0, 2, 8, 0, 0, 7]
      [13, 14, 15, 16, 17, 18, 30, 31, 32, 27, 28, 29] rfl rfl

theorem cell9_check :
    cell9.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 8, 0, 0, 7] witnessGeometryChecked (by decide))
      cell9_check_indexed

/-- Closed-cover cell 10 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 9, 0, 0, 5]`; `cell10_check` verifies its
explicit-potential certificate. -/
def cell10 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 9, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell10_check_indexed : cell10.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 19, 20, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 22, 7, 0, 0, 0, 0, 10, 18, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell10 [0, 1, 0, 2, 9, 0, 0, 5]
      [13, 14, 15, 16, 17, 18, 33, 32, 30, 23, 24, 25] rfl rfl

theorem cell10_check :
    cell10.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 9, 0, 0, 5] witnessGeometryChecked (by decide))
      cell10_check_indexed

/-- Closed-cover cell 11 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 9, 0, 0, 6]`; `cell11_check` verifies its
explicit-potential certificate. -/
def cell11 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 9, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell11_check_indexed : cell11.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 19, 20, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 22, 7, 23, 24, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell11 [0, 1, 0, 2, 9, 0, 0, 6]
      [13, 14, 15, 16, 17, 18, 33, 32, 30, 23, 24, 26] rfl rfl

theorem cell11_check :
    cell11.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 9, 0, 0, 6] witnessGeometryChecked (by decide))
      cell11_check_indexed

/-- Closed-cover cell 12 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 9, 0, 0, 7]`; `cell12_check` verifies its
explicit-potential certificate. -/
def cell12 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 9, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell12_check_indexed : cell12.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 19, 20, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 22, 23, 24, 23, 0, 0, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell12 [0, 1, 0, 2, 9, 0, 0, 7]
      [13, 14, 15, 16, 17, 18, 33, 32, 30, 27, 28, 29] rfl rfl

theorem cell12_check :
    cell12.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 9, 0, 0, 7] witnessGeometryChecked (by decide))
      cell12_check_indexed

/-- Closed-cover cell 13 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 10, 0, 0, 5]`; `cell13_check` verifies its
explicit-potential certificate. -/
def cell13 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 10, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell13_check_indexed : cell13.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 19, 20, 19, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 22, 7, 0, 0, 0, 0, 10, 18, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell13 [0, 1, 0, 2, 10, 0, 0, 5]
      [13, 14, 15, 16, 17, 18, 34, 35, 36, 23, 24, 25] rfl rfl

theorem cell13_check :
    cell13.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 10, 0, 0, 5] witnessGeometryChecked (by decide))
      cell13_check_indexed

/-- Closed-cover cell 14 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 10, 0, 0, 6]`; `cell14_check` verifies its
explicit-potential certificate. -/
def cell14 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 10, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell14_check_indexed : cell14.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 19, 20, 19, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 22, 7, 23, 24, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell14 [0, 1, 0, 2, 10, 0, 0, 6]
      [13, 14, 15, 16, 17, 18, 34, 35, 36, 23, 24, 26] rfl rfl

theorem cell14_check :
    cell14.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 10, 0, 0, 6] witnessGeometryChecked (by decide))
      cell14_check_indexed

/-- Closed-cover cell 15 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 2, 10, 0, 0, 7]`; `cell15_check` verifies its
explicit-potential certificate. -/
def cell15 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 2, 10, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell15_check_indexed : cell15.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [0, 0, 13, 1, 0, 0, 19, 20, 19, 21], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 22, 23, 24, 23, 0, 0, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell15 [0, 1, 0, 2, 10, 0, 0, 7]
      [13, 14, 15, 16, 17, 18, 34, 35, 36, 27, 28, 29] rfl rfl

theorem cell15_check :
    cell15.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 2, 10, 0, 0, 7] witnessGeometryChecked (by decide))
      cell15_check_indexed

/-- Closed-cover cell 16 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 11, 0, 2, 12, 0, 0, 4]`; `cell16_check` verifies its
explicit-potential certificate. -/
def cell16 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 11, 0, 2, 12, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell16_check_indexed : cell16.certificate.checkClosedRows 4
    [[], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 0, 0, 10, 18], [13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 21, 22, 0, 0, 0, 0, 0, 0, 0, 0, 10, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell16 [0, 11, 0, 2, 12, 0, 0, 4]
      [37, 38, 39, 16, 17, 18, 40, 41, 21, 22] rfl rfl

theorem cell16_check :
    cell16.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 11, 0, 2, 12, 0, 0, 4] witnessGeometryChecked (by decide))
      cell16_check_indexed

/-- Closed-cover cell 17 for the fixed row-04 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 2, 8, 0, 0, 4]`; `cell17_check` verifies its
explicit-potential certificate. -/
def cell17 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 2, 8, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell17_check_indexed : cell17.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20,
     21, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell17 [0, 8, 0, 2, 8, 0, 0, 4]
      [13, 30, 31, 32, 16, 17, 18, 21, 22] rfl rfl

theorem cell17_check :
    cell17.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 2, 8, 0, 0, 4] witnessGeometryChecked (by decide))
      cell17_check_indexed

/-- Closed-cover cell 18 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 13, 0, 2, 14, 0, 0, 4]`; `cell18_check` verifies its
explicit-potential certificate. -/
def cell18 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 13, 0, 2, 14, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell18_check_indexed : cell18.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 14, 15, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [14, 20, 21, 20, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 22, 23, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell18 [0, 13, 0, 2, 14, 0, 0, 4]
      [13, 31, 42, 30, 16, 17, 18, 43, 44, 21, 22] rfl rfl

theorem cell18_check :
    cell18.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 13, 0, 2, 14, 0, 0, 4] witnessGeometryChecked (by decide))
      cell18_check_indexed

/-- Closed-cover cell 19 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 15, 0, 2, 8, 0, 0, 4]`; `cell19_check` verifies its
explicit-potential certificate. -/
def cell19 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 15, 0, 2, 8, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell19_check_indexed : cell19.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22,
     23, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell19 [0, 15, 0, 2, 8, 0, 0, 4]
      [13, 30, 45, 42, 16, 17, 18, 31, 32, 21, 22] rfl rfl

theorem cell19_check :
    cell19.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 0, 2, 8, 0, 0, 4] witnessGeometryChecked (by decide))
      cell19_check_indexed

/-- Closed-cover cell 20 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 16, 0, 2, 9, 0, 0, 4]`; `cell20_check` verifies its
explicit-potential certificate. -/
def cell20 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 16, 0, 2, 9, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell20_check_indexed : cell20.certificate.checkClosedRows 4
    [[], [0, 0, 13, 14, 15, 16, 0, 0, 4, 17], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 19, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 20], [0, 0, 13, 1, 15, 16, 0, 0, 4, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 21, 22, 0, 0, 0, 0, 0, 0, 0, 0, 10, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell20 [0, 16, 0, 2, 9, 0, 0, 4]
      [13, 37, 33, 32, 30, 16, 17, 18, 21, 22] rfl rfl

theorem cell20_check :
    cell20.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 16, 0, 2, 9, 0, 0, 4] witnessGeometryChecked (by decide))
      cell20_check_indexed

/-- Closed-cover cell 21 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 18, 0, 0, 4]`; `cell21_check` verifies its
explicit-potential certificate. -/
def cell21 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 18, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 2, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell21_check_indexed : cell21.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 20, 21, 15, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 23, 24, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell21 [0, 17, 0, 2, 18, 0, 0, 4]
      [13, 46, 32, 47, 16, 17, 18, 37, 48, 30, 21, 22] rfl rfl

theorem cell21_check :
    cell21.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 18, 0, 0, 4] witnessGeometryChecked (by decide))
      cell21_check_indexed

/-- Closed-cover cell 22 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 10, 0, 0, 4]`; `cell22_check` verifies its
explicit-potential certificate. -/
def cell22 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 10, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
      1]] }

private theorem cell22_check_indexed : cell22.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 23, 24, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell22 [0, 17, 0, 2, 10, 0, 0, 4]
      [13, 46, 32, 47, 16, 17, 18, 34, 35, 36, 21, 22] rfl rfl

theorem cell22_check :
    cell22.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 10, 0, 0, 4] witnessGeometryChecked (by decide))
      cell22_check_indexed

/-- Closed-cover cell 23 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 19, 0, 2, 14, 0, 0, 4]`; `cell23_check` verifies its
explicit-potential certificate. -/
def cell23 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 19, 0, 2, 14, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell23_check_indexed : cell23.certificate.checkClosedRows 4
    [[], [13, 14, 15, 14, 0, 0, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [20, 21, 22, 21, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 23, 24, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell23 [0, 19, 0, 2, 14, 0, 0, 4]
      [45, 49, 50, 30, 16, 17, 18, 31, 43, 44, 21, 22] rfl rfl

theorem cell23_check :
    cell23.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 19, 0, 2, 14, 0, 0, 4] witnessGeometryChecked (by decide))
      cell23_check_indexed

/-- Closed-cover cell 24 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 20, 0, 2, 14, 0, 0, 4]`; `cell24_check` verifies its
explicit-potential certificate. -/
def cell24 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 20, 0, 2, 14, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, -1, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell24_check_indexed : cell24.certificate.checkClosedRows 4
    [[], [13, 2, 0, 0, 14, 15, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [20, 21, 14, 21, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 22, 23, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell24 [0, 20, 0, 2, 14, 0, 0, 4]
      [37, 44, 51, 30, 16, 17, 18, 31, 43, 21, 22] rfl rfl

theorem cell24_check :
    cell24.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 20, 0, 2, 14, 0, 0, 4] witnessGeometryChecked (by decide))
      cell24_check_indexed

/-- Closed-cover cell 25 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 15, 0, 2, 8, 0, 0, 5]`; `cell25_check` verifies its
explicit-potential certificate. -/
def cell25 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 15, 0, 2, 8, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0,
      0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell25_check_indexed : cell25.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 22, 7, 0, 0, 0, 0, 10, 19, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell25 [0, 15, 0, 2, 8, 0, 0, 5]
      [13, 30, 45, 42, 16, 17, 18, 31, 32, 23, 24, 25] rfl rfl

theorem cell25_check :
    cell25.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 0, 2, 8, 0, 0, 5] witnessGeometryChecked (by decide))
      cell25_check_indexed

/-- Closed-cover cell 26 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 15, 0, 2, 8, 0, 0, 6]`; `cell26_check` verifies its
explicit-potential certificate. -/
def cell26 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 15, 0, 2, 8, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0,
      0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell26_check_indexed : cell26.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 22, 7, 23, 24, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell26 [0, 15, 0, 2, 8, 0, 0, 6]
      [13, 30, 45, 42, 16, 17, 18, 31, 32, 23, 24, 26] rfl rfl

theorem cell26_check :
    cell26.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 0, 2, 8, 0, 0, 6] witnessGeometryChecked (by decide))
      cell26_check_indexed

/-- Closed-cover cell 27 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 15, 0, 2, 8, 0, 0, 7]`; `cell27_check` verifies its
explicit-potential certificate. -/
def cell27 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 15, 0, 2, 8, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell27_check_indexed : cell27.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     22, 23, 24, 23, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell27 [0, 15, 0, 2, 8, 0, 0, 7]
      [13, 30, 45, 42, 16, 17, 18, 31, 32, 27, 28, 29] rfl rfl

theorem cell27_check :
    cell27.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 0, 2, 8, 0, 0, 7] witnessGeometryChecked (by decide))
      cell27_check_indexed

/-- Closed-cover cell 28 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 15, 0, 2, 14, 0, 0, 5]`; `cell28_check` verifies its
explicit-potential certificate. -/
def cell28 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 15, 0, 2, 14, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1]] }

private theorem cell28_check_indexed : cell28.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [20, 21, 22, 21, 0, 0, 0, 0,
     4, 14], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 0, 0, 0, 0, 10, 19, 24,
     25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell28 [0, 15, 0, 2, 14, 0, 0, 5]
      [13, 30, 45, 42, 16, 17, 18, 31, 43, 44, 23, 24, 25] rfl rfl

theorem cell28_check :
    cell28.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 0, 2, 14, 0, 0, 5] witnessGeometryChecked (by decide))
      cell28_check_indexed

/-- Closed-cover cell 29 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 15, 0, 2, 14, 0, 0, 6]`; `cell29_check` verifies its
explicit-potential certificate. -/
def cell29 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 15, 0, 2, 14, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell29_check_indexed : cell29.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [20, 21, 22, 21, 0, 0, 0, 0,
     4, 14], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 24, 25, 0, 0, 10, 19]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell29 [0, 15, 0, 2, 14, 0, 0, 6]
      [13, 30, 45, 42, 16, 17, 18, 31, 43, 44, 23, 24, 26] rfl rfl

theorem cell29_check :
    cell29.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 0, 2, 14, 0, 0, 6] witnessGeometryChecked (by decide))
      cell29_check_indexed

/-- Closed-cover cell 30 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 15, 0, 2, 14, 0, 0, 7]`; `cell30_check` verifies its
explicit-potential certificate. -/
def cell30 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 15, 0, 2, 14, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell30_check_indexed : cell30.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [20, 21, 22, 21, 0, 0, 0, 0,
     4, 14], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 24, 25, 24, 0, 0, 0, 0, 10, 19]]
     = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell30 [0, 15, 0, 2, 14, 0, 0, 7]
      [13, 30, 45, 42, 16, 17, 18, 31, 43, 44, 27, 28, 29] rfl rfl

theorem cell30_check :
    cell30.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 15, 0, 2, 14, 0, 0, 7] witnessGeometryChecked (by decide))
      cell30_check_indexed

/-- Closed-cover cell 31 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 19, 0, 2, 14, 0, 0, 5]`; `cell31_check` verifies its
explicit-potential certificate. -/
def cell31 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 19, 0, 2, 14, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1]] }

private theorem cell31_check_indexed : cell31.certificate.checkClosedRows 4
    [[], [13, 14, 15, 14, 0, 0, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [20, 21, 22, 21, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 7, 0, 0, 0, 0, 10, 19, 24, 25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell31 [0, 19, 0, 2, 14, 0, 0, 5]
      [45, 49, 50, 30, 16, 17, 18, 31, 43, 44, 23, 24, 25] rfl rfl

theorem cell31_check :
    cell31.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 19, 0, 2, 14, 0, 0, 5] witnessGeometryChecked (by decide))
      cell31_check_indexed

/-- Closed-cover cell 32 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 19, 0, 2, 14, 0, 0, 6]`; `cell32_check` verifies its
explicit-potential certificate. -/
def cell32 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 19, 0, 2, 14, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell32_check_indexed : cell32.certificate.checkClosedRows 4
    [[], [13, 14, 15, 14, 0, 0, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [20, 21, 22, 21, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 7, 24, 25, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell32 [0, 19, 0, 2, 14, 0, 0, 6]
      [45, 49, 50, 30, 16, 17, 18, 31, 43, 44, 23, 24, 26] rfl rfl

theorem cell32_check :
    cell32.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 19, 0, 2, 14, 0, 0, 6] witnessGeometryChecked (by decide))
      cell32_check_indexed

/-- Closed-cover cell 33 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 19, 0, 2, 14, 0, 0, 7]`; `cell33_check` verifies its
explicit-potential certificate. -/
def cell33 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 19, 0, 2, 14, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell33_check_indexed : cell33.certificate.checkClosedRows 4
    [[], [13, 14, 15, 14, 0, 0, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [20, 21, 22, 21, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 23, 24, 25, 24, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell33 [0, 19, 0, 2, 14, 0, 0, 7]
      [45, 49, 50, 30, 16, 17, 18, 31, 43, 44, 27, 28, 29] rfl rfl

theorem cell33_check :
    cell33.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 19, 0, 2, 14, 0, 0, 7] witnessGeometryChecked (by decide))
      cell33_check_indexed

/-- Closed-cover cell 34 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 2, 8, 0, 0, 5]`; `cell34_check` verifies its
explicit-potential certificate. -/
def cell34 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 2, 8, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell34_check_indexed : cell34.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 20, 7, 0, 0, 0, 0, 10, 19, 21, 22]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell34 [0, 8, 0, 2, 8, 0, 0, 5]
      [13, 30, 31, 32, 16, 17, 18, 23, 24, 25] rfl rfl

theorem cell34_check :
    cell34.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 2, 8, 0, 0, 5] witnessGeometryChecked (by decide))
      cell34_check_indexed

/-- Closed-cover cell 35 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 2, 8, 0, 0, 6]`; `cell35_check` verifies its
explicit-potential certificate. -/
def cell35 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 2, 8, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell35_check_indexed : cell35.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 20, 7, 21, 22, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell35 [0, 8, 0, 2, 8, 0, 0, 6]
      [13, 30, 31, 32, 16, 17, 18, 23, 24, 26] rfl rfl

theorem cell35_check :
    cell35.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 2, 8, 0, 0, 6] witnessGeometryChecked (by decide))
      cell35_check_indexed

/-- Closed-cover cell 36 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 2, 8, 0, 0, 7]`; `cell36_check` verifies its
explicit-potential certificate. -/
def cell36 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 2, 8, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell36_check_indexed : cell36.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4,
     14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     20, 21, 22, 21, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell36 [0, 8, 0, 2, 8, 0, 0, 7]
      [13, 30, 31, 32, 16, 17, 18, 27, 28, 29] rfl rfl

theorem cell36_check :
    cell36.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 2, 8, 0, 0, 7] witnessGeometryChecked (by decide))
      cell36_check_indexed

/-- Closed-cover cell 37 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 13, 0, 2, 14, 0, 0, 5]`; `cell37_check` verifies its
explicit-potential certificate. -/
def cell37 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 13, 0, 2, 14, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell37_check_indexed : cell37.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 14, 15, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [14, 20, 21, 20, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 22, 7, 0, 0, 0, 0, 10, 19, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell37 [0, 13, 0, 2, 14, 0, 0, 5]
      [13, 31, 42, 30, 16, 17, 18, 43, 44, 23, 24, 25] rfl rfl

theorem cell37_check :
    cell37.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 13, 0, 2, 14, 0, 0, 5] witnessGeometryChecked (by decide))
      cell37_check_indexed

/-- Closed-cover cell 38 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 13, 0, 2, 14, 0, 0, 6]`; `cell38_check` verifies its
explicit-potential certificate. -/
def cell38 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 13, 0, 2, 14, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell38_check_indexed : cell38.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 14, 15, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [14, 20, 21, 20, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 22, 7, 23, 24, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell38 [0, 13, 0, 2, 14, 0, 0, 6]
      [13, 31, 42, 30, 16, 17, 18, 43, 44, 23, 24, 26] rfl rfl

theorem cell38_check :
    cell38.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 13, 0, 2, 14, 0, 0, 6] witnessGeometryChecked (by decide))
      cell38_check_indexed

/-- Closed-cover cell 39 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 13, 0, 2, 14, 0, 0, 7]`; `cell39_check` verifies its
explicit-potential certificate. -/
def cell39 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 13, 0, 2, 14, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell39_check_indexed : cell39.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 14, 15, 0, 0, 4, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [14, 20, 21, 20, 0, 0, 0, 0, 4, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 22, 23, 24, 23, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell39 [0, 13, 0, 2, 14, 0, 0, 7]
      [13, 31, 42, 30, 16, 17, 18, 43, 44, 27, 28, 29] rfl rfl

theorem cell39_check :
    cell39.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 13, 0, 2, 14, 0, 0, 7] witnessGeometryChecked (by decide))
      cell39_check_indexed

/-- Closed-cover cell 40 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 16, 0, 2, 9, 0, 0, 5]`; `cell40_check` verifies its
explicit-potential certificate. -/
def cell40 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 16, 0, 2, 9, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1]] }

private theorem cell40_check_indexed : cell40.certificate.checkClosedRows 4
    [[], [0, 0, 13, 14, 15, 16, 0, 0, 4, 17], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 19, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 20], [0, 0, 13, 1, 15, 16, 0, 0, 4, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 21, 7, 0, 0, 0, 0, 10, 20, 22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell40 [0, 16, 0, 2, 9, 0, 0, 5]
      [13, 37, 33, 32, 30, 16, 17, 18, 23, 24, 25] rfl rfl

theorem cell40_check :
    cell40.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 16, 0, 2, 9, 0, 0, 5] witnessGeometryChecked (by decide))
      cell40_check_indexed

/-- Closed-cover cell 41 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 16, 0, 2, 9, 0, 0, 6]`; `cell41_check` verifies its
explicit-potential certificate. -/
def cell41 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 16, 0, 2, 9, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell41_check_indexed : cell41.certificate.checkClosedRows 4
    [[], [0, 0, 13, 14, 15, 16, 0, 0, 4, 17], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 19, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 20], [0, 0, 13, 1, 15, 16, 0, 0, 4, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 21, 7, 22, 23, 0, 0, 10, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell41 [0, 16, 0, 2, 9, 0, 0, 6]
      [13, 37, 33, 32, 30, 16, 17, 18, 23, 24, 26] rfl rfl

theorem cell41_check :
    cell41.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 16, 0, 2, 9, 0, 0, 6] witnessGeometryChecked (by decide))
      cell41_check_indexed

/-- Closed-cover cell 42 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 16, 0, 2, 9, 0, 0, 7]`; `cell42_check` verifies its
explicit-potential certificate. -/
def cell42 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 16, 0, 2, 9, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell42_check_indexed : cell42.certificate.checkClosedRows 4
    [[], [0, 0, 13, 14, 15, 16, 0, 0, 4, 17], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 19, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 20], [0, 0, 13, 1, 15, 16, 0, 0, 4, 17], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 21, 22, 23, 22, 0, 0, 0, 0, 10, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell42 [0, 16, 0, 2, 9, 0, 0, 7]
      [13, 37, 33, 32, 30, 16, 17, 18, 27, 28, 29] rfl rfl

theorem cell42_check :
    cell42.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 16, 0, 2, 9, 0, 0, 7] witnessGeometryChecked (by decide))
      cell42_check_indexed

/-- Closed-cover cell 43 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 18, 0, 0, 5]`; `cell43_check` verifies its
explicit-potential certificate. -/
def cell43 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 18, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 2, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1]] }

private theorem cell43_check_indexed : cell43.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 20, 21, 15, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 7, 0, 0, 0, 0, 10, 19, 24, 25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell43 [0, 17, 0, 2, 18, 0, 0, 5]
      [13, 46, 32, 47, 16, 17, 18, 37, 48, 30, 23, 24, 25] rfl rfl

theorem cell43_check :
    cell43.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 18, 0, 0, 5] witnessGeometryChecked (by decide))
      cell43_check_indexed

/-- Closed-cover cell 44 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 10, 0, 0, 5]`; `cell44_check` verifies its
explicit-potential certificate. -/
def cell44 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 10, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1]] }

private theorem cell44_check_indexed : cell44.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 7, 0, 0, 0, 0, 10, 19, 24, 25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell44 [0, 17, 0, 2, 10, 0, 0, 5]
      [13, 46, 32, 47, 16, 17, 18, 34, 35, 36, 23, 24, 25] rfl rfl

theorem cell44_check :
    cell44.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 10, 0, 0, 5] witnessGeometryChecked (by decide))
      cell44_check_indexed

/-- Closed-cover cell 45 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 18, 0, 0, 6]`; `cell45_check` verifies its
explicit-potential certificate. -/
def cell45 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 18, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 2, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell45_check_indexed : cell45.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 20, 21, 15, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 7, 24, 25, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell45 [0, 17, 0, 2, 18, 0, 0, 6]
      [13, 46, 32, 47, 16, 17, 18, 37, 48, 30, 23, 24, 26] rfl rfl

theorem cell45_check :
    cell45.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 18, 0, 0, 6] witnessGeometryChecked (by decide))
      cell45_check_indexed

/-- Closed-cover cell 46 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 10, 0, 0, 6]`; `cell46_check` verifies its
explicit-potential certificate. -/
def cell46 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 10, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell46_check_indexed : cell46.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 7, 24, 25, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell46 [0, 17, 0, 2, 10, 0, 0, 6]
      [13, 46, 32, 47, 16, 17, 18, 34, 35, 36, 23, 24, 26] rfl rfl

theorem cell46_check :
    cell46.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 10, 0, 0, 6] witnessGeometryChecked (by decide))
      cell46_check_indexed

/-- Closed-cover cell 47 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 18, 0, 0, 7]`; `cell47_check` verifies its
explicit-potential certificate. -/
def cell47 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 18, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 2, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell47_check_indexed : cell47.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 20, 21, 15, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 23, 24, 25, 24, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell47 [0, 17, 0, 2, 18, 0, 0, 7]
      [13, 46, 32, 47, 16, 17, 18, 37, 48, 30, 27, 28, 29] rfl rfl

theorem cell47_check :
    cell47.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 18, 0, 0, 7] witnessGeometryChecked (by decide))
      cell47_check_indexed

/-- Closed-cover cell 48 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 10, 0, 0, 7]`; `cell48_check` verifies its
explicit-potential certificate. -/
def cell48 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 10, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1,
      0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell48_check_indexed : cell48.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 23, 24, 25, 24, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell48 [0, 17, 0, 2, 10, 0, 0, 7]
      [13, 46, 32, 47, 16, 17, 18, 34, 35, 36, 27, 28, 29] rfl rfl

theorem cell48_check :
    cell48.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 10, 0, 0, 7] witnessGeometryChecked (by decide))
      cell48_check_indexed

/-- Closed-cover cell 49 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 9, 0, 0, 4]`; `cell49_check` verifies its
explicit-potential certificate. -/
def cell49 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 9, 0, 0, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1]] }

private theorem cell49_check_indexed : cell49.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 20, 15, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 22, 23, 0, 0, 0, 0, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell49 [0, 17, 0, 2, 9, 0, 0, 4]
      [13, 46, 32, 47, 16, 17, 18, 33, 30, 21, 22] rfl rfl

theorem cell49_check :
    cell49.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 9, 0, 0, 4] witnessGeometryChecked (by decide))
      cell49_check_indexed

/-- Closed-cover cell 50 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 9, 0, 0, 5]`; `cell50_check` verifies its
explicit-potential certificate. -/
def cell50 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 9, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell50_check_indexed : cell50.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 20, 15, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 22, 7, 0, 0, 0, 0, 10, 19, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell50 [0, 17, 0, 2, 9, 0, 0, 5]
      [13, 46, 32, 47, 16, 17, 18, 33, 30, 23, 24, 25] rfl rfl

theorem cell50_check :
    cell50.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 9, 0, 0, 5] witnessGeometryChecked (by decide))
      cell50_check_indexed

/-- Closed-cover cell 51 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 9, 0, 0, 6]`; `cell51_check` verifies its
explicit-potential certificate. -/
def cell51 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 9, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell51_check_indexed : cell51.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 20, 15, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 22, 7, 23, 24, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell51 [0, 17, 0, 2, 9, 0, 0, 6]
      [13, 46, 32, 47, 16, 17, 18, 33, 30, 23, 24, 26] rfl rfl

theorem cell51_check :
    cell51.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 9, 0, 0, 6] witnessGeometryChecked (by decide))
      cell51_check_indexed

/-- Closed-cover cell 52 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 17, 0, 2, 9, 0, 0, 7]`; `cell52_check` verifies its
explicit-potential certificate. -/
def cell52 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 17, 0, 2, 9, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell52_check_indexed : cell52.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 14, 15, 14, 16], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0,
     0, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 20, 15, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 22, 23, 24, 23, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell52 [0, 17, 0, 2, 9, 0, 0, 7]
      [13, 46, 32, 47, 16, 17, 18, 33, 30, 27, 28, 29] rfl rfl

theorem cell52_check :
    cell52.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 17, 0, 2, 9, 0, 0, 7] witnessGeometryChecked (by decide))
      cell52_check_indexed

/-- Closed-cover cell 53 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 21, 3, 0, 0, 22]`; `cell53_check` verifies its
explicit-potential certificate. -/
def cell53 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 21, 3, 0, 0, 22] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
      aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1]] }

private theorem cell53_check_indexed : cell53.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 11, 18], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 19, 20], [], [], [0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 21, 22, 0, 0, 0, 0, 0, 0, 11, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell53 [0, 1, 0, 21, 3, 0, 0, 22]
      [13, 14, 15, 52, 53, 54, 19, 20, 55, 56] rfl rfl

theorem cell53_check :
    cell53.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 21, 3, 0, 0, 22] witnessGeometryChecked (by decide))
      cell53_check_indexed

/-- Closed-cover cell 54 for the fixed row-04 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 5, 3, 0, 0, 5]`; `cell54_check` verifies its
explicit-potential certificate. -/
def cell54 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 5, 3, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1]] }

private theorem cell54_check_indexed : cell54.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0, 10, 17, 18, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell54 [0, 1, 0, 5, 3, 0, 0, 5]
      [13, 14, 15, 23, 18, 24, 25, 19, 20] rfl rfl

theorem cell54_check :
    cell54.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 5, 3, 0, 0, 5] witnessGeometryChecked (by decide))
      cell54_check_indexed

/-- Closed-cover cell 55 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 23, 3, 0, 0, 24]`; `cell55_check` verifies its
explicit-potential certificate. -/
def cell55 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 23, 3, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell55_check_indexed : cell55.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 22, 18, 22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell55 [0, 1, 0, 23, 3, 0, 0, 24]
      [13, 14, 15, 23, 57, 25, 18, 19, 20, 58, 59] rfl rfl

theorem cell55_check :
    cell55.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 23, 3, 0, 0, 24] witnessGeometryChecked (by decide))
      cell55_check_indexed

/-- Closed-cover cell 56 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 25, 3, 0, 0, 6]`; `cell56_check` verifies its
explicit-potential certificate. -/
def cell56 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 25, 3, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1]] }

private theorem cell56_check_indexed : cell56.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 19, 20], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 21, 22], [], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 17, 18, 0, 0, 10, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell56 [0, 1, 0, 25, 3, 0, 0, 6]
      [13, 14, 15, 23, 24, 26, 54, 18, 19, 20] rfl rfl

theorem cell56_check :
    cell56.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 25, 3, 0, 0, 6] witnessGeometryChecked (by decide))
      cell56_check_indexed

/-- Closed-cover cell 57 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 26, 3, 0, 0, 5]`; `cell57_check` verifies its
explicit-potential certificate. -/
def cell57 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 26, 3, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1]] }

private theorem cell57_check_indexed : cell57.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0, 10, 17, 22, 23]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell57 [0, 1, 0, 26, 3, 0, 0, 5]
      [13, 14, 15, 23, 18, 57, 60, 19, 20, 24, 25] rfl rfl

theorem cell57_check :
    cell57.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 26, 3, 0, 0, 5] witnessGeometryChecked (by decide))
      cell57_check_indexed

/-- Closed-cover cell 58 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 3, 0, 0, 28]`; `cell58_check` verifies its
explicit-potential certificate. -/
def cell58 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 3, 0, 0, 28] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 2, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]] }

private theorem cell58_check_indexed : cell58.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 7, 16, 23, 0, 0, 24, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell58 [0, 1, 0, 27, 3, 0, 0, 28]
      [13, 14, 15, 24, 61, 62, 18, 19, 20, 23, 63, 54] rfl rfl

theorem cell58_check :
    cell58.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 3, 0, 0, 28] witnessGeometryChecked (by decide))
      cell58_check_indexed

/-- Closed-cover cell 59 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 3, 0, 0, 7]`; `cell59_check` verifies its
explicit-potential certificate. -/
def cell59 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 3, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0,
      -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0,
      -1]] }

private theorem cell59_check_indexed : cell59.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 22, 23, 24, 23, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell59 [0, 1, 0, 27, 3, 0, 0, 7]
      [13, 14, 15, 24, 61, 62, 18, 19, 20, 27, 28, 29] rfl rfl

theorem cell59_check :
    cell59.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 3, 0, 0, 7] witnessGeometryChecked (by decide))
      cell59_check_indexed

/-- Closed-cover cell 60 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 29, 3, 0, 0, 24]`; `cell60_check` verifies its
explicit-potential certificate. -/
def cell60 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 29, 3, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 1, 1], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1,
      1]] }

private theorem cell60_check_indexed : cell60.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 17, 18, 17, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 22, 23, 22, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell60 [0, 1, 0, 29, 3, 0, 0, 24]
      [13, 14, 15, 23, 64, 60, 65, 19, 20, 58, 25, 59] rfl rfl

theorem cell60_check :
    cell60.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 29, 3, 0, 0, 24] witnessGeometryChecked (by decide))
      cell60_check_indexed

/-- Closed-cover cell 61 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 26, 3, 0, 0, 24]`; `cell61_check` verifies its
explicit-potential certificate. -/
def cell61 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 26, 3, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1,
      1]] }

private theorem cell61_check_indexed : cell61.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 22, 23, 22, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell61 [0, 1, 0, 26, 3, 0, 0, 24]
      [13, 14, 15, 23, 18, 57, 60, 19, 20, 58, 25, 59] rfl rfl

theorem cell61_check :
    cell61.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 26, 3, 0, 0, 24] witnessGeometryChecked (by decide))
      cell61_check_indexed

/-- Closed-cover cell 62 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 3, 0, 0, 6]`; `cell62_check` verifies its
explicit-potential certificate. -/
def cell62 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 3, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell62_check_indexed : cell62.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 20, 21], [], [], [0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 7, 16, 23, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell62 [0, 1, 0, 27, 3, 0, 0, 6]
      [13, 14, 15, 24, 61, 62, 18, 19, 20, 23, 26] rfl rfl

theorem cell62_check :
    cell62.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 3, 0, 0, 6] witnessGeometryChecked (by decide))
      cell62_check_indexed

/-- Closed-cover cell 63 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 21, 8, 0, 0, 22]`; `cell63_check` verifies its
explicit-potential certificate. -/
def cell63 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 21, 8, 0, 0, 22] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1,
      -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1]] }

private theorem cell63_check_indexed : cell63.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 11, 18], [0, 0, 13, 1, 0, 0, 0, 0, 4, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20,
     21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 23, 0, 0, 0, 0, 0, 0, 11, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell63 [0, 1, 0, 21, 8, 0, 0, 22]
      [13, 14, 15, 52, 53, 54, 30, 31, 32, 55, 56] rfl rfl

theorem cell63_check :
    cell63.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 21, 8, 0, 0, 22] witnessGeometryChecked (by decide))
      cell63_check_indexed

/-- Closed-cover cell 64 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 26, 8, 0, 0, 5]`; `cell64_check` verifies its
explicit-potential certificate. -/
def cell64 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 26, 8, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell64_check_indexed : cell64.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0,
     10, 17, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell64 [0, 1, 0, 26, 8, 0, 0, 5]
      [13, 14, 15, 23, 18, 57, 60, 30, 31, 32, 24, 25] rfl rfl

theorem cell64_check :
    cell64.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 26, 8, 0, 0, 5] witnessGeometryChecked (by decide))
      cell64_check_indexed

/-- Closed-cover cell 65 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 26, 8, 0, 0, 24]`; `cell65_check` verifies its
explicit-potential certificate. -/
def cell65 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 26, 8, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell65_check_indexed : cell65.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 23, 24,
     23, 25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell65 [0, 1, 0, 26, 8, 0, 0, 24]
      [13, 14, 15, 23, 18, 57, 60, 30, 31, 32, 58, 25, 59] rfl rfl

theorem cell65_check :
    cell65.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 26, 8, 0, 0, 24] witnessGeometryChecked (by decide))
      cell65_check_indexed

/-- Closed-cover cell 66 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 5, 8, 0, 0, 5]`; `cell66_check` verifies its
explicit-potential certificate. -/
def cell66 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 5, 8, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0,
      -1]] }

private theorem cell66_check_indexed : cell66.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0,
     10, 17, 18, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell66 [0, 1, 0, 5, 8, 0, 0, 5]
      [13, 14, 15, 23, 18, 24, 25, 30, 31, 32] rfl rfl

theorem cell66_check :
    cell66.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 5, 8, 0, 0, 5] witnessGeometryChecked (by decide))
      cell66_check_indexed

/-- Closed-cover cell 67 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 25, 8, 0, 0, 6]`; `cell67_check` verifies its
explicit-potential certificate. -/
def cell67 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 25, 8, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1]] }

private theorem cell67_check_indexed : cell67.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 19, 20], [0, 0, 13, 1, 0, 0, 0, 0, 4, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 22, 23], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 17, 18, 0, 0, 10,
     20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell67 [0, 1, 0, 25, 8, 0, 0, 6]
      [13, 14, 15, 23, 24, 26, 54, 18, 30, 31, 32] rfl rfl

theorem cell67_check :
    cell67.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 25, 8, 0, 0, 6] witnessGeometryChecked (by decide))
      cell67_check_indexed

/-- Closed-cover cell 68 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 8, 0, 0, 28]`; `cell68_check` verifies its
explicit-potential certificate. -/
def cell68 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 8, 0, 0, 28] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 2, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]] }

private theorem cell68_check_indexed : cell68.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 16, 24, 0, 0, 25,
     19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell68 [0, 1, 0, 27, 8, 0, 0, 28]
      [13, 14, 15, 24, 61, 62, 18, 30, 31, 32, 23, 63, 54] rfl rfl

theorem cell68_check :
    cell68.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 8, 0, 0, 28] witnessGeometryChecked (by decide))
      cell68_check_indexed

/-- Closed-cover cell 69 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 8, 0, 0, 7]`; `cell69_check` verifies its
explicit-potential certificate. -/
def cell69 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 8, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell69_check_indexed : cell69.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 24, 25, 24, 0, 0, 0, 0, 10,
     19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell69 [0, 1, 0, 27, 8, 0, 0, 7]
      [13, 14, 15, 24, 61, 62, 18, 30, 31, 32, 27, 28, 29] rfl rfl

theorem cell69_check :
    cell69.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 8, 0, 0, 7] witnessGeometryChecked (by decide))
      cell69_check_indexed

/-- Closed-cover cell 70 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 23, 8, 0, 0, 24]`; `cell70_check` verifies its
explicit-potential certificate. -/
def cell70 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 23, 8, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell70_check_indexed : cell70.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 23, 18, 23,
     24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell70 [0, 1, 0, 23, 8, 0, 0, 24]
      [13, 14, 15, 23, 57, 25, 18, 30, 31, 32, 58, 59] rfl rfl

theorem cell70_check :
    cell70.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 23, 8, 0, 0, 24] witnessGeometryChecked (by decide))
      cell70_check_indexed

/-- Closed-cover cell 71 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 29, 8, 0, 0, 24]`; `cell71_check` verifies its
explicit-potential certificate. -/
def cell71 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 29, 8, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 1, 1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell71_check_indexed : cell71.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 17, 18, 17, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 23, 24, 23,
     25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell71 [0, 1, 0, 29, 8, 0, 0, 24]
      [13, 14, 15, 23, 64, 60, 65, 30, 31, 32, 58, 25, 59] rfl rfl

theorem cell71_check :
    cell71.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 29, 8, 0, 0, 24] witnessGeometryChecked (by decide))
      cell71_check_indexed

/-- Closed-cover cell 72 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 21, 9, 0, 0, 22]`; `cell72_check` verifies its
explicit-potential certificate. -/
def cell72 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 21, 9, 0, 0, 22] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1]] }

private theorem cell72_check_indexed : cell72.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 11, 18], [0, 0, 13, 1, 19, 20, 0, 0, 4, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 22, 23, 0, 0, 0, 0, 0, 0, 11, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell72 [0, 1, 0, 21, 9, 0, 0, 22]
      [13, 14, 15, 52, 53, 54, 33, 32, 30, 55, 56] rfl rfl

theorem cell72_check :
    cell72.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 21, 9, 0, 0, 22] witnessGeometryChecked (by decide))
      cell72_check_indexed

/-- Closed-cover cell 73 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 5, 9, 0, 0, 5]`; `cell73_check` verifies its
explicit-potential certificate. -/
def cell73 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 5, 9, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0]] }

private theorem cell73_check_indexed : cell73.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 20, 21, 0, 0, 4, 22], [], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0, 10, 17, 18, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell73 [0, 1, 0, 5, 9, 0, 0, 5]
      [13, 14, 15, 23, 18, 24, 25, 33, 32, 30] rfl rfl

theorem cell73_check :
    cell73.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 5, 9, 0, 0, 5] witnessGeometryChecked (by decide))
      cell73_check_indexed

/-- Closed-cover cell 74 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 23, 9, 0, 0, 24]`; `cell74_check` verifies its
explicit-potential certificate. -/
def cell74 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 23, 9, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell74_check_indexed : cell74.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 10, 19], [0, 0, 13, 1, 20, 21, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 23, 18, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell74 [0, 1, 0, 23, 9, 0, 0, 24]
      [13, 14, 15, 23, 57, 25, 18, 33, 32, 30, 58, 59] rfl rfl

theorem cell74_check :
    cell74.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 23, 9, 0, 0, 24] witnessGeometryChecked (by decide))
      cell74_check_indexed

/-- Closed-cover cell 75 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 26, 9, 0, 0, 5]`; `cell75_check` verifies its
explicit-potential certificate. -/
def cell75 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 26, 9, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell75_check_indexed : cell75.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 20, 21, 0, 0, 4, 22], [], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0, 10, 17, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell75 [0, 1, 0, 26, 9, 0, 0, 5]
      [13, 14, 15, 23, 18, 57, 60, 33, 32, 30, 24, 25] rfl rfl

theorem cell75_check :
    cell75.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 26, 9, 0, 0, 5] witnessGeometryChecked (by decide))
      cell75_check_indexed

/-- Closed-cover cell 76 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 25, 9, 0, 0, 6]`; `cell76_check` verifies its
explicit-potential certificate. -/
def cell76 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 25, 9, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0]] }

private theorem cell76_check_indexed : cell76.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 19, 20], [0, 0, 13, 1, 21, 22, 0, 0, 4, 23], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 17, 18, 0, 0, 10, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell76 [0, 1, 0, 25, 9, 0, 0, 6]
      [13, 14, 15, 23, 24, 26, 54, 18, 33, 32, 30] rfl rfl

theorem cell76_check :
    cell76.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 25, 9, 0, 0, 6] witnessGeometryChecked (by decide))
      cell76_check_indexed

/-- Closed-cover cell 77 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 9, 0, 0, 28]`; `cell77_check` verifies its
explicit-potential certificate. -/
def cell77 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 9, 0, 0, 28] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 2, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]] }

private theorem cell77_check_indexed : cell77.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 20, 21, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 16, 24, 0, 0, 25, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell77 [0, 1, 0, 27, 9, 0, 0, 28]
      [13, 14, 15, 24, 61, 62, 18, 33, 32, 30, 23, 63, 54] rfl rfl

theorem cell77_check :
    cell77.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 9, 0, 0, 28] witnessGeometryChecked (by decide))
      cell77_check_indexed

/-- Closed-cover cell 78 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 9, 0, 0, 7]`; `cell78_check` verifies its
explicit-potential certificate. -/
def cell78 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 9, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell78_check_indexed : cell78.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 20, 21, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 24, 25, 24, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell78 [0, 1, 0, 27, 9, 0, 0, 7]
      [13, 14, 15, 24, 61, 62, 18, 33, 32, 30, 27, 28, 29] rfl rfl

theorem cell78_check :
    cell78.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 9, 0, 0, 7] witnessGeometryChecked (by decide))
      cell78_check_indexed

/-- Closed-cover cell 79 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 29, 9, 0, 0, 24]`; `cell79_check` verifies its
explicit-potential certificate. -/
def cell79 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 29, 9, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 1, 1], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0,
      1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell79_check_indexed : cell79.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 17, 18, 17, 19], [0, 0, 13, 1, 20, 21, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 23, 24, 23, 25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell79 [0, 1, 0, 29, 9, 0, 0, 24]
      [13, 14, 15, 23, 64, 60, 65, 33, 32, 30, 58, 25, 59] rfl rfl

theorem cell79_check :
    cell79.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 29, 9, 0, 0, 24] witnessGeometryChecked (by decide))
      cell79_check_indexed

/-- Closed-cover cell 80 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 21, 10, 0, 0, 22]`; `cell80_check` verifies
its explicit-potential certificate. -/
def cell80 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 21, 10, 0, 0, 22] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
      aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1,
      -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1]] }

private theorem cell80_check_indexed : cell80.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17, 0, 0,
     0, 0, 0, 0, 11, 18], [0, 0, 13, 1, 0, 0, 19, 20, 19, 21], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 22, 23, 0, 0, 0, 0, 0, 0, 11, 18]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell80 [0, 1, 0, 21, 10, 0, 0, 22]
      [13, 14, 15, 52, 53, 54, 34, 35, 36, 55, 56] rfl rfl

theorem cell80_check :
    cell80.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 21, 10, 0, 0, 22] witnessGeometryChecked (by decide))
      cell80_check_indexed

/-- Closed-cover cell 81 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 5, 10, 0, 0, 5]`; `cell81_check` verifies its
explicit-potential certificate. -/
def cell81 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 5, 10, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1]] }

private theorem cell81_check_indexed : cell81.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0, 10, 17, 18, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell81 [0, 1, 0, 5, 10, 0, 0, 5]
      [13, 14, 15, 23, 18, 24, 25, 34, 35, 36] rfl rfl

theorem cell81_check :
    cell81.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 5, 10, 0, 0, 5] witnessGeometryChecked (by decide))
      cell81_check_indexed

/-- Closed-cover cell 82 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 23, 10, 0, 0, 24]`; `cell82_check` verifies
its explicit-potential certificate. -/
def cell82 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 23, 10, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1,
      1]] }

private theorem cell82_check_indexed : cell82.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 23, 18, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell82 [0, 1, 0, 23, 10, 0, 0, 24]
      [13, 14, 15, 23, 57, 25, 18, 34, 35, 36, 58, 59] rfl rfl

theorem cell82_check :
    cell82.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 23, 10, 0, 0, 24] witnessGeometryChecked (by decide))
      cell82_check_indexed

/-- Closed-cover cell 83 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 26, 10, 0, 0, 5]`; `cell83_check` verifies its
explicit-potential certificate. -/
def cell83 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 26, 10, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1,
      0, 1]] }

private theorem cell83_check_indexed : cell83.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 0, 0, 10, 17, 18, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 0, 0, 10, 17, 23, 24]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell83 [0, 1, 0, 26, 10, 0, 0, 5]
      [13, 14, 15, 23, 18, 57, 60, 34, 35, 36, 24, 25] rfl rfl

theorem cell83_check :
    cell83.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 26, 10, 0, 0, 5] witnessGeometryChecked (by decide))
      cell83_check_indexed

/-- Closed-cover cell 84 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 25, 10, 0, 0, 6]`; `cell84_check` verifies its
explicit-potential certificate. -/
def cell84 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 25, 10, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, -1]] }

private theorem cell84_check_indexed : cell84.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 17, 18, 0, 0, 19, 20], [0, 0, 13, 1, 0, 0, 21, 22, 21, 23], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 17, 18, 0, 0, 10, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell84 [0, 1, 0, 25, 10, 0, 0, 6]
      [13, 14, 15, 23, 24, 26, 54, 18, 34, 35, 36] rfl rfl

theorem cell84_check :
    cell84.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 25, 10, 0, 0, 6] witnessGeometryChecked (by decide))
      cell84_check_indexed

/-- Closed-cover cell 85 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 10, 0, 0, 28]`; `cell85_check` verifies
its explicit-potential certificate. -/
def cell85 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 10, 0, 0, 28] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 2, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]] }

private theorem cell85_check_indexed : cell85.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 16, 24, 0, 0, 25, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell85 [0, 1, 0, 27, 10, 0, 0, 28]
      [13, 14, 15, 24, 61, 62, 18, 34, 35, 36, 23, 63, 54] rfl rfl

theorem cell85_check :
    cell85.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 10, 0, 0, 28] witnessGeometryChecked (by decide))
      cell85_check_indexed

/-- Closed-cover cell 86 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 10, 0, 0, 7]`; `cell86_check` verifies its
explicit-potential certificate. -/
def cell86 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 10, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1,
      0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell86_check_indexed : cell86.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 23, 24, 25, 24, 0, 0, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell86 [0, 1, 0, 27, 10, 0, 0, 7]
      [13, 14, 15, 24, 61, 62, 18, 34, 35, 36, 27, 28, 29] rfl rfl

theorem cell86_check :
    cell86.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 10, 0, 0, 7] witnessGeometryChecked (by decide))
      cell86_check_indexed

/-- Closed-cover cell 87 for the fixed row-04 divisor, with 25 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 29, 10, 0, 0, 24]`; `cell87_check` verifies
its explicit-potential certificate. -/
def cell87 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 29, 10, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 1, 1], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell87_check_indexed : cell87.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     16, 7, 0, 0, 17, 18, 17, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 16, 7, 0, 0, 23, 24, 23, 25]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell87 [0, 1, 0, 29, 10, 0, 0, 24]
      [13, 14, 15, 23, 64, 60, 65, 34, 35, 36, 58, 25, 59] rfl rfl

theorem cell87_check :
    cell87.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 29, 10, 0, 0, 24] witnessGeometryChecked (by decide))
      cell87_check_indexed

/-- Closed-cover cell 88 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 8, 0, 0, 6]`; `cell88_check` verifies its
explicit-potential certificate. -/
def cell88 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 8, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell88_check_indexed : cell88.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 21, 22], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 16, 24, 0, 0, 10,
     19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell88 [0, 1, 0, 27, 8, 0, 0, 6]
      [13, 14, 15, 24, 61, 62, 18, 30, 31, 32, 23, 26] rfl rfl

theorem cell88_check :
    cell88.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 8, 0, 0, 6] witnessGeometryChecked (by decide))
      cell88_check_indexed

/-- Closed-cover cell 89 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 9, 0, 0, 6]`; `cell89_check` verifies its
explicit-potential certificate. -/
def cell89 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 9, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1]] }

private theorem cell89_check_indexed : cell89.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 20, 21, 0, 0, 4, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 16, 24, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell89 [0, 1, 0, 27, 9, 0, 0, 6]
      [13, 14, 15, 24, 61, 62, 18, 33, 32, 30, 23, 26] rfl rfl

theorem cell89_check :
    cell89.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 9, 0, 0, 6] witnessGeometryChecked (by decide))
      cell89_check_indexed

/-- Closed-cover cell 90 for the fixed row-04 divisor, with 24 affine cone constraints. Anchors
zero through seven use witness indices `[0, 1, 0, 27, 10, 0, 0, 6]`; `cell90_check` verifies its
explicit-potential certificate. -/
def cell90 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 1, 0, 27, 10, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], aff [0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0,
      -1], aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0,
      1]] }

private theorem cell90_check_indexed : cell90.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 0, 0, 14, 15], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 17,
     18, 17, 0, 0, 0, 0, 10, 19], [0, 0, 13, 1, 0, 0, 20, 21, 20, 22], [], [], [0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 23, 7, 16, 24, 0, 0, 10, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell90 [0, 1, 0, 27, 10, 0, 0, 6]
      [13, 14, 15, 24, 61, 62, 18, 34, 35, 36, 23, 26] rfl rfl

theorem cell90_check :
    cell90.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 1, 0, 27, 10, 0, 0, 6] witnessGeometryChecked (by decide))
      cell90_check_indexed

/-- Closed-cover cell 91 for the fixed row-04 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 21, 8, 0, 0, 22]`; `cell91_check` verifies its
explicit-potential certificate. -/
def cell91 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 21, 8, 0, 0, 22] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1]] }

private theorem cell91_check_indexed : cell91.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 0, 0, 0, 0, 0, 0, 11, 19], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21,
     0, 0, 0, 0, 0, 0, 11, 19]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell91 [0, 8, 0, 21, 8, 0, 0, 22]
      [13, 30, 31, 32, 52, 53, 54, 55, 56] rfl rfl

theorem cell91_check :
    cell91.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 21, 8, 0, 0, 22] witnessGeometryChecked (by decide))
      cell91_check_indexed

/-- Closed-cover cell 92 for the fixed row-04 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 5, 8, 0, 0, 5]`; `cell92_check` verifies its
explicit-potential certificate. -/
def cell92 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 5, 8, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell92_check_indexed : cell92.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 7, 0, 0, 0, 0, 10, 18, 19, 20], [0, 0, 13, 1, 0, 0,
     0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 17, 7, 0, 0, 0, 0, 10, 18, 19, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell92 [0, 8, 0, 5, 8, 0, 0, 5]
      [13, 30, 31, 32, 23, 18, 24, 25] rfl rfl

theorem cell92_check :
    cell92.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 5, 8, 0, 0, 5] witnessGeometryChecked (by decide))
      cell92_check_indexed

/-- Closed-cover cell 93 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 26, 8, 0, 0, 5]`; `cell93_check` verifies its
explicit-potential certificate. -/
def cell93 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 26, 8, 0, 0, 5] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0,
      1], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0,
      1]] }

private theorem cell93_check_indexed : cell93.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 7, 0, 0, 0, 0, 10, 18, 19, 20], [0, 0, 13, 1, 0, 0,
     0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 17, 7, 0, 0, 0, 0, 10, 18, 21, 22]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell93 [0, 8, 0, 26, 8, 0, 0, 5]
      [13, 30, 31, 32, 23, 18, 57, 60, 24, 25] rfl rfl

theorem cell93_check :
    cell93.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 26, 8, 0, 0, 5] witnessGeometryChecked (by decide))
      cell93_check_indexed

/-- Closed-cover cell 94 for the fixed row-04 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 25, 8, 0, 0, 6]`; `cell94_check` verifies its
explicit-potential certificate. -/
def cell94 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 25, 8, 0, 0, 6] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0]] }

private theorem cell94_check_indexed : cell94.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 7, 18, 19, 0, 0, 20, 21], [0, 0, 13, 1, 0, 0, 0, 0,
     4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 17, 7, 18, 19, 0, 0, 10, 21]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell94 [0, 8, 0, 25, 8, 0, 0, 6]
      [13, 30, 31, 32, 23, 24, 26, 54, 18] rfl rfl

theorem cell94_check :
    cell94.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 25, 8, 0, 0, 6] witnessGeometryChecked (by decide))
      cell94_check_indexed

/-- Closed-cover cell 95 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 27, 8, 0, 0, 28]`; `cell95_check` verifies its
explicit-potential certificate. -/
def cell95 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 27, 8, 0, 0, 28] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 2, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]] }

private theorem cell95_check_indexed : cell95.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 19, 18, 0, 0, 0, 0, 10, 20], [0, 0, 13, 1, 0, 0, 0, 0,
     4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 21, 7, 17, 22, 0, 0, 23, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell95 [0, 8, 0, 27, 8, 0, 0, 28]
      [13, 30, 31, 32, 24, 61, 62, 18, 23, 63, 54] rfl rfl

theorem cell95_check :
    cell95.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 27, 8, 0, 0, 28] witnessGeometryChecked (by decide))
      cell95_check_indexed

/-- Closed-cover cell 96 for the fixed row-04 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 27, 8, 0, 0, 7]`; `cell96_check` verifies its
explicit-potential certificate. -/
def cell96 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 27, 8, 0, 0, 7] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, -1]] }

private theorem cell96_check_indexed : cell96.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 18, 19, 18, 0, 0, 0, 0, 10, 20], [0, 0, 13, 1, 0, 0, 0, 0,
     4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 21, 22, 23, 22, 0, 0, 0, 0, 10, 20]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell96 [0, 8, 0, 27, 8, 0, 0, 7]
      [13, 30, 31, 32, 24, 61, 62, 18, 27, 28, 29] rfl rfl

theorem cell96_check :
    cell96.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 27, 8, 0, 0, 7] witnessGeometryChecked (by decide))
      cell96_check_indexed

/-- Closed-cover cell 97 for the fixed row-04 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 8, 0, 23, 8, 0, 0, 24]`; `cell97_check` verifies its
explicit-potential certificate. -/
def cell97 : CoordinateCell row04Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 8, 0, 23, 8, 0, 0, 24] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
      aff [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]] }

private theorem cell97_check_indexed : cell97.certificate.checkClosedRows 4
    [[], [0, 0, 13, 1, 0, 0, 0, 0, 4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 7, 18, 19, 0, 0, 10, 20], [0, 0, 13, 1, 0, 0, 0, 0,
     4, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 17, 7, 0, 0, 21, 19, 21, 22]] = true := by
  as_aux_lemma =>
    exact checkRowsUsingOrderedWitnessCodes cell97 [0, 8, 0, 23, 8, 0, 0, 24]
      [13, 30, 31, 32, 23, 57, 25, 18, 58, 59] rfl rfl

theorem cell97_check :
    cell97.certificate.checkClosed 4 = true := by
  as_aux_lemma =>
    exact CertificateData.checkClosedRows_sound _ _ _
      (CertificateData.checkWitnessSelection row04Core rowDivisor witnesses defaultWitness
        witnessGeometryRows [0, 8, 0, 23, 8, 0, 0, 24] witnessGeometryChecked (by decide))
      cell97_check_indexed

/-- The ordered row-04 closed-cover cell block with global indices 0 through 97, used when
assembling the full 195-cell cover. -/
def chunk : List (CoordinateCell row04Core) :=
  [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9, cell10, cell11, cell12,
  cell13, cell14, cell15, cell16, cell17, cell18, cell19, cell20, cell21, cell22, cell23, cell24,
  cell25, cell26, cell27, cell28, cell29, cell30, cell31, cell32, cell33, cell34, cell35, cell36,
  cell37, cell38, cell39, cell40, cell41, cell42, cell43, cell44, cell45, cell46, cell47, cell48,
  cell49, cell50, cell51, cell52, cell53, cell54, cell55, cell56, cell57, cell58, cell59, cell60,
  cell61, cell62, cell63, cell64, cell65, cell66, cell67, cell68, cell69, cell70, cell71, cell72,
  cell73, cell74, cell75, cell76, cell77, cell78, cell79, cell80, cell81, cell82, cell83, cell84,
  cell85, cell86, cell87, cell88, cell89, cell90, cell91, cell92, cell93, cell94, cell95, cell96,
  cell97]

theorem chunk_check :
    chunk.all (fun cell => cell.certificate.checkClosed 4) = true := by
  simp [chunk, cell0_check, cell1_check, cell2_check, cell3_check, cell4_check, cell5_check,
    cell6_check, cell7_check, cell8_check, cell9_check, cell10_check, cell11_check, cell12_check,
    cell13_check, cell14_check, cell15_check, cell16_check, cell17_check, cell18_check,
    cell19_check, cell20_check, cell21_check, cell22_check, cell23_check, cell24_check,
    cell25_check, cell26_check, cell27_check, cell28_check, cell29_check, cell30_check,
    cell31_check, cell32_check, cell33_check, cell34_check, cell35_check, cell36_check,
    cell37_check, cell38_check, cell39_check, cell40_check, cell41_check, cell42_check,
    cell43_check, cell44_check, cell45_check, cell46_check, cell47_check, cell48_check,
    cell49_check, cell50_check, cell51_check, cell52_check, cell53_check, cell54_check,
    cell55_check, cell56_check, cell57_check, cell58_check, cell59_check, cell60_check,
    cell61_check, cell62_check, cell63_check, cell64_check, cell65_check, cell66_check,
    cell67_check, cell68_check, cell69_check, cell70_check, cell71_check, cell72_check,
    cell73_check, cell74_check, cell75_check, cell76_check, cell77_check, cell78_check,
    cell79_check, cell80_check, cell81_check, cell82_check, cell83_check, cell84_check,
    cell85_check, cell86_check, cell87_check, cell88_check, cell89_check, cell90_check,
    cell91_check, cell92_check, cell93_check, cell94_check, cell95_check, cell96_check,
    cell97_check]

end AtanasovRanganathan.GenusFiveRow04CoverCells0
