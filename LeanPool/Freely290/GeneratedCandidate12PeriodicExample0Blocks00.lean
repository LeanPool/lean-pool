/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12PeriodicExamplesCore

/-! # Generated candidate 12 periodic example 0 blocks 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 periodic example 0 block 000 entry in the finite verification table. -/
def candidate12PeriodicExample0Block000 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, -1, 0, 0], ![0, 0, -1, 0], ![2, 0, 0, 0],
    ![1, -1, -1, 0], ![0, 1, -1, 0], ![1, -2, 0, 0], ![3, -1, 0, 0], ![3, 0, 0, 0],
    ![0, -2, 0, -1], ![3, -2, 0, 0], ![0, -1, -2, 0], ![3, -1, -1, 0], ![4, -1, 0, 0],
    ![3, -2, -1, 0], ![4, 0, 0, 0], ![1, -3, -1, 0], ![3, -3, 0, 0], ![1, -3, 0, -1],
    ![4, -1, -1, 0], ![4, -2, -1, 0], ![5, -1, 0, 0], ![5, -2, 0, 0], ![0, 3, -1, 0],
    ![5, 0, 0, 0], ![4, -3, -1, 0], ![3, 0, -2, 0], ![5, -3, 0, 0], ![3, -4, 0, 0],
    ![4, 1, -1, 0], ![3, -4, -1, 0]]

theorem candidate12PeriodicExample0Block000_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 0
        candidate12PeriodicExample0Block000 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 001 entry in the finite verification table. -/
def candidate12PeriodicExample0Block001 : Fin 32 → (Fin 4 → ℤ) :=
  ![![6, -1, 0, 0], ![5, 0, -1, 0], ![3, 1, -2, 0], ![4, -4, -1, 0], ![6, 0, 0, 0],
    ![5, -4, 0, 0], ![4, -2, 0, -1], ![6, -2, -1, 0], ![6, -1, -1, 0], ![5, 1, -1, 0],
    ![6, -3, -1, 0], ![7, -2, 0, 0], ![7, -1, 0, 0], ![6, 0, -1, 0], ![7, -3, 0, 0],
    ![5, 0, -2, 0], ![4, -5, -1, 0], ![7, 0, 0, 0], ![5, -5, 0, 0], ![7, -2, -1, 0],
    ![6, -2, -2, 0], ![7, -4, 0, 0], ![6, 1, -1, 0], ![4, 0, -3, 0], ![8, -2, 0, 0],
    ![-3, 5, 2, -1], ![8, -1, 0, 0], ![7, 0, -1, 0], ![6, -5, -1, 0], ![5, -1, -3, 0],
    ![5, -5, -2, 0], ![3, -6, 0, 0]]

theorem candidate12PeriodicExample0Block001_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 1
        candidate12PeriodicExample0Block001 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 002 entry in the finite verification table. -/
def candidate12PeriodicExample0Block002 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, 0, 0, 0], ![8, -2, -1, 0], ![8, -3, -1, 0], ![5, -6, 0, 0], ![8, -1, -1, 0],
    ![7, 1, -1, 0], ![6, 1, -2, 0], ![9, -2, 0, 0], ![9, -3, 0, 0], ![3, -4, -4, 0],
    ![9, -1, 0, 0], ![8, 0, -1, 0], ![-4, 5, -3, 0], ![9, -4, 0, 0], ![3, 1, -4, 0],
    ![7, -6, 0, 0], ![8, -5, -1, 0], ![9, 0, 0, 0], ![0, 1, -5, 0], ![7, 2, -1, 0],
    ![6, 3, -1, 0], ![9, -1, -1, 0], ![9, -5, 0, 0], ![0, -4, -5, 0], ![10, -2, 0, 0],
    ![5, 4, -1, 0], ![3, -7, -2, 0], ![5, 2, -3, 0], ![10, -1, 0, 0], ![9, 0, -1, 0],
    ![6, -7, -1, 0], ![1, -6, -4, 0]]

theorem candidate12PeriodicExample0Block002_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 2
        candidate12PeriodicExample0Block002 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 003 entry in the finite verification table. -/
def candidate12PeriodicExample0Block003 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-2, 7, -1, 0], ![9, -2, -2, 0], ![7, -7, 0, 0], ![9, -6, 0, 0], ![10, 0, 0, 0],
    ![10, -4, -1, 0], ![9, -1, -2, 0], ![8, -4, -3, 0], ![10, -1, -1, 0], ![9, 1, -1, 0],
    ![11, -3, 0, 0], ![11, -2, 0, 0], ![10, -5, -1, 0], ![11, -4, 0, 0], ![8, -7, -1, 0],
    ![4, -8, -1, 0], ![11, -1, 0, 0], ![5, -8, 0, 0], ![10, -3, -2, 0], ![3, -8, -2, 0],
    ![11, -5, 0, 0], ![11, -3, -1, 0], ![3, -7, -4, 0], ![11, -2, -1, 0], ![8, 3, -1, 0],
    ![11, 0, 0, 0], ![10, -1, -2, 0], ![7, 4, -1, 0], ![9, 1, -2, 0], ![11, -1, -1, 0],
    ![12, -3, 0, 0], ![11, -6, 0, 0]]

theorem candidate12PeriodicExample0Block003_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 3
        candidate12PeriodicExample0Block003 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 004 entry in the finite verification table. -/
def candidate12PeriodicExample0Block004 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, -2, 0, 0], ![3, 6, -2, 0], ![6, 5, -1, 0], ![8, -8, -1, 0], ![10, 0, -2, 0],
    ![-3, -1, -7, 0], ![12, -1, 0, 0], ![11, 0, -1, 0], ![10, -3, -3, 0], ![9, -8, 0, 0],
    ![12, -3, -1, 0], ![12, -4, -1, 0], ![4, -9, -1, 0], ![12, -2, -1, 0],
    ![11, -7, 0, 0], ![10, 2, -1, 0], ![12, 0, 0, 0], ![8, 2, -3, 0], ![10, 1, -2, 0],
    ![-1, 8, -2, 0], ![13, -3, 0, 0], ![13, -4, 0, 0], ![-4, 9, -1, 0], ![13, -2, 0, 0],
    ![8, 0, -2, -1], ![12, -6, -1, 0], ![13, -5, 0, 0], ![11, 0, -2, 0], ![8, -9, -1, 0],
    ![10, 0, -3, 0], ![13, -1, 0, 0], ![12, 0, -1, 0]]

theorem candidate12PeriodicExample0Block004_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 4
        candidate12PeriodicExample0Block004 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 005 entry in the finite verification table. -/
def candidate12PeriodicExample0Block005 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, -2, -2, 0], ![11, -8, 0, 0], ![9, -9, 0, 0], ![13, -6, 0, 0], ![10, 3, -1, 0],
    ![13, -2, -1, 0], ![12, -7, -1, 0], ![11, 2, -1, 0], ![12, -1, -2, 0], ![13, 0, 0, 0],
    ![8, 5, -1, 0], ![6, 2, -5, 0], ![14, -3, 0, 0], ![13, -1, -1, 0], ![12, 1, -1, 0],
    ![5, -10, 0, 0], ![14, -2, 0, 0], ![5, -10, -2, 0], ![8, -9, -3, 0], ![7, -10, 0, 0],
    ![12, 0, -2, 0], ![11, 0, -3, 0], ![13, -5, -2, 0], ![12, -8, -1, 0], ![14, -1, 0, 0],
    ![13, 0, -1, 0], ![14, -3, -1, 0], ![9, 4, -2, 0], ![14, -5, -1, 0], ![11, 3, -1, 0],
    ![12, -2, 0, -1], ![9, -10, 0, 0]]

theorem candidate12PeriodicExample0Block005_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 5
        candidate12PeriodicExample0Block005 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 006 entry in the finite verification table. -/
def candidate12PeriodicExample0Block006 : Fin 32 → (Fin 4 → ℤ) :=
  ![![6, 7, -1, 0], ![13, -8, 0, 0], ![13, -1, -2, 0], ![14, -6, -1, 0], ![14, 0, 0, 0],
    ![15, -4, 0, 0], ![15, -3, 0, 0], ![9, 2, -4, 0], ![15, -5, 0, 0], ![13, 1, -1, 0],
    ![10, -9, -3, 0], ![15, -2, 0, 0], ![12, -9, -1, 0], ![-3, 10, -2, 0],
    ![14, -7, -1, 0], ![15, -6, 0, 0], ![12, -4, -4, 0], ![5, 8, -1, 0], ![6, -11, -1, 0],
    ![11, -10, 0, 0], ![15, -1, 0, 0], ![14, 0, -1, 0], ![13, -9, 0, 0], ![11, 4, -1, 0],
    ![12, 3, -1, 0], ![11, 2, -3, 0], ![15, -7, 0, 0], ![15, -2, -1, 0], ![-6, 11, -1, 0],
    ![13, 2, -1, 0], ![14, -1, -2, 0], ![7, -8, -6, 0]]

theorem candidate12PeriodicExample0Block006_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 6
        candidate12PeriodicExample0Block006 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 007 entry in the finite verification table. -/
def candidate12PeriodicExample0Block007 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -4, 0, 0], ![15, 0, 0, 0], ![16, -3, 0, 0], ![10, -10, -3, 0], ![6, 6, -1, -1],
    ![15, -1, -1, 0], ![14, 1, -1, 0], ![15, -4, -2, 0], ![16, -2, 0, 0], ![15, -8, 0, 0],
    ![10, -11, -1, 0], ![13, 0, -3, 0], ![8, 7, -1, 0], ![15, -6, -2, 0],
    ![10, -3, -6, 0], ![13, -10, 0, 0], ![16, -5, -1, 0], ![15, -2, -2, 0],
    ![16, -1, 0, 0], ![15, 0, -1, 0], ![14, -7, -3, 0], ![13, 3, -1, 0], ![15, -7, -2, 0],
    ![13, 1, 1, -1], ![10, 3, -4, 0], ![16, -2, -1, 0], ![14, -1, -3, 0], ![14, 2, -1, 0],
    ![15, -9, 0, 0], ![17, -4, 0, 0], ![17, -5, 0, 0], ![8, -12, -1, 0]]

theorem candidate12PeriodicExample0Block007_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 7
        candidate12PeriodicExample0Block007 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 008 entry in the finite verification table. -/
def candidate12PeriodicExample0Block008 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, 0, 0, 0], ![13, -10, -2, 0], ![12, -11, -1, 0], ![17, -6, 0, 0],
    ![16, -1, -1, 0], ![9, -12, 0, 0], ![-4, 11, -3, 0], ![17, -2, 0, 0],
    ![16, -3, -2, 0], ![14, 0, -3, 0], ![15, -4, 0, -1], ![16, -8, -1, 0],
    ![17, -7, 0, 0], ![17, -4, -1, 0], ![6, 9, -1, 0], ![8, -12, -3, 0], ![16, -2, -2, 0],
    ![17, -3, -1, 0], ![17, -1, 0, 0], ![15, -10, 0, 0], ![14, 3, -1, 0],
    ![11, -12, 0, 0], ![-2, 11, -3, 0], ![11, 6, -1, 0], ![4, 9, -3, 0], ![17, -8, 0, 0],
    ![0, 9, -5, 0], ![15, 2, -1, 0], ![18, -4, 0, 0], ![13, 1, -1, -1], ![15, 1, -2, 0],
    ![11, -12, -2, 0]]

theorem candidate12PeriodicExample0Block008_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 8
        candidate12PeriodicExample0Block008 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 009 entry in the finite verification table. -/
def candidate12PeriodicExample0Block009 : Fin 32 → (Fin 4 → ℤ) :=
  ![![18, -3, 0, 0], ![17, 0, 0, 0], ![14, -11, -1, 0], ![12, -12, -1, 0],
    ![6, -13, -1, 0], ![17, -1, -1, 0], ![16, 1, -1, 0], ![14, -10, -3, 0],
    ![18, -2, 0, 0], ![15, -10, -2, 0], ![17, -9, 0, 0], ![13, 4, -2, 0],
    ![18, -5, -1, 0], ![13, -12, 0, 0], ![15, -11, 0, 0], ![18, -6, -1, 0],
    ![11, -9, -6, 0], ![14, 4, -1, 0], ![18, -3, -1, 0], ![14, 2, -3, 0], ![18, -1, 0, 0],
    ![17, 0, -1, 0], ![18, -7, -1, 0], ![17, -8, -2, 0], ![-6, 11, -5, 0],
    ![13, -6, -6, 0], ![-4, 13, -1, 0], ![18, -2, -1, 0], ![19, -5, 0, 0],
    ![19, -4, 0, 0], ![8, 9, -1, 0], ![19, -6, 0, 0]]

theorem candidate12PeriodicExample0Block009_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 9
        candidate12PeriodicExample0Block009 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 010 entry in the finite verification table. -/
def candidate12PeriodicExample0Block010 : Fin 32 → (Fin 4 → ℤ) :=
  ![![4, 11, -1, 0], ![18, -8, -1, 0], ![19, -3, 0, 0], ![7, -4, -9, 0], ![18, 0, 0, 0],
    ![17, -3, -3, 0], ![19, -7, 0, 0], ![9, 8, -2, 0], ![18, -1, -1, 0], ![17, 1, -1, 0],
    ![16, -11, -1, 0], ![19, -2, 0, 0], ![14, 4, -2, 0], ![15, -12, 0, 0],
    ![14, 3, -3, 0], ![19, -4, -1, 0], ![18, -9, -1, 0], ![19, -8, 0, 0],
    ![13, -13, 0, 0], ![15, 4, -1, 0], ![18, -2, -2, 0], ![19, -3, -1, 0],
    ![8, -14, 1, -1], ![7, -14, 0, 0], ![19, -1, 0, 0], ![18, 0, -1, 0], ![10, 7, -3, 0],
    ![9, -14, 0, 0], ![12, 7, -1, 0], ![9, -14, -2, 0], ![20, -5, 0, 0], ![19, -2, -1, 0]]

theorem candidate12PeriodicExample0Block010_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 10
        candidate12PeriodicExample0Block010 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 011 entry in the finite verification table. -/
def candidate12PeriodicExample0Block011 : Fin 32 → (Fin 4 → ℤ) :=
  ![![20, -4, 0, 0], ![17, 2, -1, 0], ![0, 13, -1, 0], ![18, -10, -1, 0],
    ![14, -13, -1, 0], ![19, -6, -2, 0], ![20, -3, 0, 0], ![11, -14, 0, 0],
    ![18, -3, -3, 0], ![19, 0, 0, 0], ![19, -7, -2, 0], ![7, -14, -4, 0], ![6, 11, -1, 0],
    ![19, -1, -1, 0], ![18, 1, -1, 0], ![15, 4, -2, 0], ![20, -2, 0, 0], ![20, -6, -1, 0],
    ![12, 5, -4, 0], ![19, -10, 0, 0], ![18, 0, -2, 0], ![17, -12, 0, 0],
    ![20, -7, -1, 0], ![16, 4, -1, 0], ![12, 7, -2, 0], ![19, -2, -2, 0],
    ![20, -3, -1, 0], ![13, -14, 0, 0], ![2, 7, -8, 0], ![17, 3, -1, 0], ![20, -1, 0, 0],
    ![19, 0, -1, 0]]

theorem candidate12PeriodicExample0Block011_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 11
        candidate12PeriodicExample0Block011 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 012 entry in the finite verification table. -/
def candidate12PeriodicExample0Block012 : Fin 32 → (Fin 4 → ℤ) :=
  ![![19, -9, -2, 0], ![19, -5, -3, 0], ![21, -5, 0, 0], ![21, -6, 0, 0],
    ![18, -4, -4, 0], ![21, -4, 0, 0], ![8, -15, -1, 0], ![18, 2, -1, 0], ![21, -7, 0, 0],
    ![9, 10, -1, 0], ![19, -11, 0, 0], ![14, -14, -1, 0], ![21, -3, 0, 0],
    ![19, -3, -3, 0], ![10, -15, -1, 0], ![18, -3, -1, -1], ![20, 0, 0, 0],
    ![21, -8, 0, 0], ![15, 5, -2, 0], ![13, 6, -3, 0], ![20, -1, -1, 0], ![19, 1, -1, 0],
    ![17, -13, 0, 0], ![21, -2, 0, 0], ![-6, 15, -1, 0], ![21, -4, -1, 0],
    ![16, 5, -1, 0], ![15, 6, -1, 0], ![10, -15, -3, 0], ![17, 4, -1, 0], ![21, -9, 0, 0],
    ![17, 2, -3, 0]]

theorem candidate12PeriodicExample0Block012_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 12
        candidate12PeriodicExample0Block012 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 013 entry in the finite verification table. -/
def candidate12PeriodicExample0Block013 : Fin 32 → (Fin 4 → ℤ) :=
  ![![14, 7, -1, 0], ![21, -3, -1, 0], ![15, 4, 0, -1], ![5, 12, -2, 0], ![18, 3, -1, 0],
    ![19, -12, 0, 0], ![21, -1, 0, 0], ![20, 0, -1, 0], ![22, -5, 0, 0], ![13, 8, -1, 0],
    ![4, 13, -1, 0], ![20, -4, -3, 0], ![22, -4, 0, 0], ![21, -2, -1, 0],
    ![21, -5, -2, 0], ![21, -10, 0, 0], ![20, -1, -2, 0], ![18, -8, -5, 0],
    ![20, -11, -1, 0], ![21, -4, -2, 0], ![22, -3, 0, 0], ![15, 5, -3, 0],
    ![12, 9, -1, 0], ![21, -8, -2, 0], ![-2, 15, -1, 0], ![21, 0, 0, 0], ![20, -9, -3, 0],
    ![17, -14, 0, 0], ![22, -5, -1, 0], ![21, -1, -1, 0], ![20, 1, -1, 0],
    ![19, -12, -2, 0]]

theorem candidate12PeriodicExample0Block013_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 13
        candidate12PeriodicExample0Block013 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 014 entry in the finite verification table. -/
def candidate12PeriodicExample0Block014 : Fin 32 → (Fin 4 → ℤ) :=
  ![![22, -2, 0, 0], ![9, -16, 0, 0], ![15, -15, 0, 0], ![5, 12, -3, 0], ![21, -11, 0, 0],
    ![18, 4, -1, 0], ![17, -9, -6, 0], ![11, 10, -1, 0], ![20, -6, -4, 0],
    ![11, -16, 0, 0], ![22, -3, -1, 0], ![20, -12, -1, 0], ![14, -15, -3, 0],
    ![19, 3, -1, 0], ![15, -15, -2, 0], ![23, -6, 0, 0], ![22, -1, 0, 0], ![21, 0, -1, 0],
    ![23, -7, 0, 0], ![21, -4, -3, 0], ![0, 15, -1, 0], ![23, -4, 0, 0],
    ![16, -15, -1, 0], ![22, -2, -1, 0], ![15, -5, -8, 0], ![23, -8, 0, 0],
    ![6, 13, -1, 0], ![-9, 16, -2, 0], ![10, 11, -1, 0], ![21, -12, 0, 0],
    ![23, -3, 0, 0], ![22, -10, -1, 0]]

theorem candidate12PeriodicExample0Block014_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 14
        candidate12PeriodicExample0Block014 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 015 entry in the finite verification table. -/
def candidate12PeriodicExample0Block015 : Fin 32 → (Fin 4 → ℤ) :=
  ![![17, 5, -2, 0], ![13, -14, -6, 0], ![14, 7, -3, 0], ![23, -6, -1, 0], ![22, 0, 0, 0],
    ![23, -5, -1, 0], ![22, -3, -2, 0], ![19, -14, 0, 0], ![22, -1, -1, 0],
    ![21, 1, -1, 0], ![18, 5, -1, 0], ![23, -2, 0, 0], ![16, 7, -1, 0], ![-7, 14, -6, 0],
    ![16, -1, -7, 0], ![19, 4, -1, 0], ![16, -15, -3, 0], ![15, -16, 0, 0],
    ![22, -11, -1, 0], ![23, -10, 0, 0], ![8, -17, -1, 0], ![23, -3, -1, 0],
    ![6, 13, -2, 0], ![18, -14, -3, 0], ![24, -6, 0, 0], ![22, -8, -3, 0],
    ![24, -5, 0, 0], ![21, -12, -2, 0], ![23, -1, 0, 0], ![22, 0, -1, 0], ![14, 9, -1, 0],
    ![-3, 16, -2, 0]]

theorem candidate12PeriodicExample0Block015_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 15
        candidate12PeriodicExample0Block015 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 0 block 016 entry in the finite verification table. -/
def candidate12PeriodicExample0Block016 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -4, 0, 0], ![21, -4, -1, -1], ![22, -9, -3, 0], ![23, -2, -1, 0],
    ![12, -17, -1, 0], ![21, 2, -1, 0], ![23, -11, 0, 0], ![23, -4, -2, 0],
    ![21, 1, -2, 0], ![22, -12, -1, 0], ![24, -3, 0, 0], ![21, -10, -4, 0],
    ![23, -9, -2, 0], ![24, -6, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem candidate12PeriodicExample0Block016_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample0Matrix 525 16
        candidate12PeriodicExample0Block016 =
      true :=
  by decide +kernel

end Freely290
