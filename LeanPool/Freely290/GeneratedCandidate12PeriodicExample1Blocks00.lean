/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12PeriodicExamplesCore

/-! # Generated candidate 12 periodic example 1 blocks 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 periodic example 1 block 000 entry in the finite verification table. -/
def candidate12PeriodicExample1Block000 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, -1, 0, 0], ![0, 0, -1, 0], ![2, 0, 0, 0],
    ![1, -1, -1, 0], ![0, 1, -1, 0], ![1, -2, 0, 0], ![3, -1, 0, 0], ![3, 0, 0, 0],
    ![1, -2, 1, -1], ![3, -2, 0, 0], ![0, -1, -2, 0], ![3, -1, -1, 0], ![4, -1, 0, 0],
    ![3, -2, -1, 0], ![4, 0, 0, 0], ![1, -3, -1, 0], ![3, -3, 0, 0], ![2, -3, 1, -1],
    ![4, -1, -1, 0], ![4, -2, -1, 0], ![5, -1, 0, 0], ![5, -2, 0, 0], ![0, 3, -1, 0],
    ![5, 0, 0, 0], ![4, -3, -1, 0], ![3, 0, -2, 0], ![5, -3, 0, 0], ![3, -4, 0, 0],
    ![4, 1, -1, 0], ![3, -4, -1, 0]]

theorem candidate12PeriodicExample1Block000_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 0
        candidate12PeriodicExample1Block000 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 001 entry in the finite verification table. -/
def candidate12PeriodicExample1Block001 : Fin 32 → (Fin 4 → ℤ) :=
  ![![6, -1, 0, 0], ![5, 0, -1, 0], ![3, 1, -2, 0], ![4, -4, -1, 0], ![6, 0, 0, 0],
    ![5, -4, 0, 0], ![3, 2, 1, -1], ![6, -2, -1, 0], ![6, -1, -1, 0], ![5, 1, -1, 0],
    ![6, -3, -1, 0], ![7, -2, 0, 0], ![7, -1, 0, 0], ![6, 0, -1, 0], ![7, -3, 0, 0],
    ![5, 0, -2, 0], ![4, -5, -1, 0], ![7, 0, 0, 0], ![5, -5, 0, 0], ![7, -2, -1, 0],
    ![6, -2, -2, 0], ![7, -4, 0, 0], ![6, 1, -1, 0], ![4, 0, -3, 0], ![8, -2, 0, 0],
    ![6, -1, 0, -1], ![8, -1, 0, 0], ![7, 0, -1, 0], ![6, -5, -1, 0], ![5, -1, -3, 0],
    ![5, -5, -2, 0], ![3, -6, 0, 0]]

theorem candidate12PeriodicExample1Block001_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 1
        candidate12PeriodicExample1Block001 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 002 entry in the finite verification table. -/
def candidate12PeriodicExample1Block002 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, 0, 0, 0], ![8, -2, -1, 0], ![8, -3, -1, 0], ![5, -6, 0, 0], ![8, -1, -1, 0],
    ![7, 1, -1, 0], ![6, 1, -2, 0], ![9, -2, 0, 0], ![9, -3, 0, 0], ![3, -4, -4, 0],
    ![9, -1, 0, 0], ![8, 0, -1, 0], ![-4, 5, -3, 0], ![9, -4, 0, 0], ![3, 1, -4, 0],
    ![7, -6, 0, 0], ![8, -5, -1, 0], ![9, 0, 0, 0], ![0, 1, -5, 0], ![7, 2, -1, 0],
    ![6, 3, -1, 0], ![9, -1, -1, 0], ![9, -5, 0, 0], ![0, -4, -5, 0], ![10, -2, 0, 0],
    ![5, 4, -1, 0], ![3, -7, -2, 0], ![5, 2, -3, 0], ![10, -1, 0, 0], ![9, 0, -1, 0],
    ![6, -7, -1, 0], ![1, -6, -4, 0]]

theorem candidate12PeriodicExample1Block002_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 2
        candidate12PeriodicExample1Block002 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 003 entry in the finite verification table. -/
def candidate12PeriodicExample1Block003 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-2, 7, -1, 0], ![9, -2, -2, 0], ![7, -7, 0, 0], ![9, -6, 0, 0], ![10, 0, 0, 0],
    ![10, -4, -1, 0], ![9, -1, -2, 0], ![8, -4, -3, 0], ![10, -1, -1, 0], ![9, 1, -1, 0],
    ![11, -3, 0, 0], ![11, -2, 0, 0], ![10, -5, -1, 0], ![11, -4, 0, 0], ![8, -7, -1, 0],
    ![4, -8, -1, 0], ![11, -1, 0, 0], ![5, -8, 0, 0], ![10, -3, -2, 0], ![3, -8, -2, 0],
    ![11, -5, 0, 0], ![11, -3, -1, 0], ![3, -7, -4, 0], ![11, -2, -1, 0], ![8, 3, -1, 0],
    ![11, 0, 0, 0], ![10, -1, -2, 0], ![7, 4, -1, 0], ![9, 1, -2, 0], ![11, -1, -1, 0],
    ![12, -3, 0, 0], ![11, -6, 0, 0]]

theorem candidate12PeriodicExample1Block003_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 3
        candidate12PeriodicExample1Block003 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 004 entry in the finite verification table. -/
def candidate12PeriodicExample1Block004 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, -2, 0, 0], ![3, 6, -2, 0], ![6, 5, -1, 0], ![8, -8, -1, 0], ![10, 0, -2, 0],
    ![-3, -1, -7, 0], ![12, -1, 0, 0], ![11, 0, -1, 0], ![10, -3, -3, 0], ![9, -8, 0, 0],
    ![12, -3, -1, 0], ![12, -4, -1, 0], ![4, -9, -1, 0], ![12, -2, -1, 0],
    ![11, -7, 0, 0], ![10, 2, -1, 0], ![12, 0, 0, 0], ![8, 2, -3, 0], ![10, 1, -2, 0],
    ![-1, 8, -2, 0], ![13, -3, 0, 0], ![13, -4, 0, 0], ![-4, 9, -1, 0], ![13, -2, 0, 0],
    ![11, -1, 0, -1], ![12, -6, -1, 0], ![13, -5, 0, 0], ![11, 0, -2, 0], ![8, -9, -1, 0],
    ![10, 0, -3, 0], ![13, -1, 0, 0], ![12, 0, -1, 0]]

theorem candidate12PeriodicExample1Block004_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 4
        candidate12PeriodicExample1Block004 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 005 entry in the finite verification table. -/
def candidate12PeriodicExample1Block005 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, -2, -2, 0], ![11, -8, 0, 0], ![9, -9, 0, 0], ![13, -6, 0, 0], ![10, 3, -1, 0],
    ![13, -2, -1, 0], ![12, -7, -1, 0], ![11, 2, -1, 0], ![12, -1, -2, 0], ![13, 0, 0, 0],
    ![8, 5, -1, 0], ![6, 2, -5, 0], ![14, -3, 0, 0], ![13, -1, -1, 0], ![12, 1, -1, 0],
    ![5, -10, 0, 0], ![14, -2, 0, 0], ![5, -10, -2, 0], ![8, -9, -3, 0], ![7, -10, 0, 0],
    ![12, 0, -2, 0], ![11, 0, -3, 0], ![13, -5, -2, 0], ![12, -8, -1, 0], ![14, -1, 0, 0],
    ![13, 0, -1, 0], ![14, -3, -1, 0], ![9, 4, -2, 0], ![14, -5, -1, 0], ![11, 3, -1, 0],
    ![-5, 10, 1, -1], ![9, -10, 0, 0]]

theorem candidate12PeriodicExample1Block005_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 5
        candidate12PeriodicExample1Block005 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 006 entry in the finite verification table. -/
def candidate12PeriodicExample1Block006 : Fin 32 → (Fin 4 → ℤ) :=
  ![![6, 7, -1, 0], ![13, -8, 0, 0], ![13, -1, -2, 0], ![14, -6, -1, 0], ![14, 0, 0, 0],
    ![15, -4, 0, 0], ![15, -3, 0, 0], ![9, 2, -4, 0], ![15, -5, 0, 0], ![13, 1, -1, 0],
    ![10, -9, -3, 0], ![15, -2, 0, 0], ![12, -9, -1, 0], ![-3, 10, -2, 0],
    ![14, -7, -1, 0], ![15, -6, 0, 0], ![12, -4, -4, 0], ![5, 8, -1, 0], ![6, -11, -1, 0],
    ![11, -10, 0, 0], ![15, -1, 0, 0], ![14, 0, -1, 0], ![13, -9, 0, 0], ![11, 4, -1, 0],
    ![12, 3, -1, 0], ![11, 2, -3, 0], ![15, -7, 0, 0], ![15, -2, -1, 0], ![-6, 11, -1, 0],
    ![13, 2, -1, 0], ![14, -1, -2, 0], ![7, -8, -6, 0]]

theorem candidate12PeriodicExample1Block006_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 6
        candidate12PeriodicExample1Block006 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 007 entry in the finite verification table. -/
def candidate12PeriodicExample1Block007 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -4, 0, 0], ![15, 0, 0, 0], ![16, -3, 0, 0], ![10, -10, -3, 0], ![12, 2, 0, -1],
    ![15, -1, -1, 0], ![14, 1, -1, 0], ![15, -4, -2, 0], ![16, -2, 0, 0], ![15, -8, 0, 0],
    ![10, -11, -1, 0], ![13, 0, -3, 0], ![8, 7, -1, 0], ![15, -6, -2, 0],
    ![10, -3, -6, 0], ![13, -10, 0, 0], ![16, -5, -1, 0], ![15, -2, -2, 0],
    ![16, -1, 0, 0], ![15, 0, -1, 0], ![14, -7, -3, 0], ![13, 3, -1, 0], ![15, -7, -2, 0],
    ![14, 1, 1, -1], ![10, 3, -4, 0], ![16, -2, -1, 0], ![14, -1, -3, 0], ![14, 2, -1, 0],
    ![15, -9, 0, 0], ![17, -4, 0, 0], ![17, -5, 0, 0], ![8, -12, -1, 0]]

theorem candidate12PeriodicExample1Block007_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 7
        candidate12PeriodicExample1Block007 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 008 entry in the finite verification table. -/
def candidate12PeriodicExample1Block008 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, 0, 0, 0], ![13, -10, -2, 0], ![12, -11, -1, 0], ![17, -6, 0, 0],
    ![16, -1, -1, 0], ![9, -12, 0, 0], ![-4, 11, -3, 0], ![17, -2, 0, 0],
    ![16, -3, -2, 0], ![14, 0, -3, 0], ![14, -10, 2, -1], ![16, -8, -1, 0],
    ![17, -7, 0, 0], ![17, -4, -1, 0], ![6, 9, -1, 0], ![8, -12, -3, 0], ![16, -2, -2, 0],
    ![17, -3, -1, 0], ![17, -1, 0, 0], ![15, -10, 0, 0], ![14, 3, -1, 0],
    ![11, -12, 0, 0], ![-2, 11, -3, 0], ![11, 6, -1, 0], ![4, 9, -3, 0], ![17, -8, 0, 0],
    ![0, 9, -5, 0], ![15, 2, -1, 0], ![18, -4, 0, 0], ![6, -13, 0, -1], ![15, 1, -2, 0],
    ![11, -12, -2, 0]]

theorem candidate12PeriodicExample1Block008_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 8
        candidate12PeriodicExample1Block008 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 009 entry in the finite verification table. -/
def candidate12PeriodicExample1Block009 : Fin 32 → (Fin 4 → ℤ) :=
  ![![18, -3, 0, 0], ![17, 0, 0, 0], ![14, -11, -1, 0], ![12, -12, -1, 0],
    ![6, -13, -1, 0], ![17, -1, -1, 0], ![16, 1, -1, 0], ![14, -10, -3, 0],
    ![18, -2, 0, 0], ![15, -10, -2, 0], ![17, -9, 0, 0], ![13, 4, -2, 0],
    ![18, -5, -1, 0], ![13, -12, 0, 0], ![15, -11, 0, 0], ![18, -6, -1, 0],
    ![11, -9, -6, 0], ![14, 4, -1, 0], ![18, -3, -1, 0], ![14, 2, -3, 0], ![18, -1, 0, 0],
    ![17, 0, -1, 0], ![18, -7, -1, 0], ![17, -8, -2, 0], ![-6, 11, -5, 0],
    ![13, -6, -6, 0], ![-4, 13, -1, 0], ![18, -2, -1, 0], ![19, -5, 0, 0],
    ![19, -4, 0, 0], ![8, 9, -1, 0], ![19, -6, 0, 0]]

theorem candidate12PeriodicExample1Block009_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 9
        candidate12PeriodicExample1Block009 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 010 entry in the finite verification table. -/
def candidate12PeriodicExample1Block010 : Fin 32 → (Fin 4 → ℤ) :=
  ![![4, 11, -1, 0], ![18, -8, -1, 0], ![19, -3, 0, 0], ![7, -4, -9, 0], ![18, 0, 0, 0],
    ![17, -3, -3, 0], ![19, -7, 0, 0], ![9, 8, -2, 0], ![18, -1, -1, 0], ![17, 1, -1, 0],
    ![16, -11, -1, 0], ![19, -2, 0, 0], ![14, 4, -2, 0], ![15, -12, 0, 0],
    ![14, 3, -3, 0], ![19, -4, -1, 0], ![18, -9, -1, 0], ![19, -8, 0, 0],
    ![13, -13, 0, 0], ![15, 4, -1, 0], ![18, -2, -2, 0], ![19, -3, -1, 0],
    ![9, -14, 1, -1], ![7, -14, 0, 0], ![19, -1, 0, 0], ![18, 0, -1, 0], ![10, 7, -3, 0],
    ![9, -14, 0, 0], ![12, 7, -1, 0], ![9, -14, -2, 0], ![20, -5, 0, 0], ![19, -2, -1, 0]]

theorem candidate12PeriodicExample1Block010_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 10
        candidate12PeriodicExample1Block010 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 011 entry in the finite verification table. -/
def candidate12PeriodicExample1Block011 : Fin 32 → (Fin 4 → ℤ) :=
  ![![20, -4, 0, 0], ![17, 2, -1, 0], ![0, 13, -1, 0], ![18, -10, -1, 0],
    ![14, -13, -1, 0], ![19, -6, -2, 0], ![20, -3, 0, 0], ![11, -14, 0, 0],
    ![18, -3, -3, 0], ![19, 0, 0, 0], ![19, -7, -2, 0], ![7, -14, -4, 0], ![6, 11, -1, 0],
    ![19, -1, -1, 0], ![18, 1, -1, 0], ![15, 4, -2, 0], ![20, -2, 0, 0], ![20, -6, -1, 0],
    ![12, 5, -4, 0], ![19, -10, 0, 0], ![18, 0, -2, 0], ![17, -12, 0, 0],
    ![20, -7, -1, 0], ![16, 4, -1, 0], ![12, 7, -2, 0], ![19, -2, -2, 0],
    ![20, -3, -1, 0], ![13, -14, 0, 0], ![2, 7, -8, 0], ![17, 3, -1, 0], ![20, -1, 0, 0],
    ![19, 0, -1, 0]]

theorem candidate12PeriodicExample1Block011_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 11
        candidate12PeriodicExample1Block011 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 012 entry in the finite verification table. -/
def candidate12PeriodicExample1Block012 : Fin 32 → (Fin 4 → ℤ) :=
  ![![19, -9, -2, 0], ![19, -5, -3, 0], ![21, -5, 0, 0], ![21, -6, 0, 0],
    ![18, -4, -4, 0], ![21, -4, 0, 0], ![8, -15, -1, 0], ![18, 2, -1, 0], ![21, -7, 0, 0],
    ![9, 10, -1, 0], ![19, -11, 0, 0], ![14, -14, -1, 0], ![21, -3, 0, 0],
    ![19, -3, -3, 0], ![10, -15, -1, 0], ![18, -11, 0, -1], ![20, 0, 0, 0],
    ![21, -8, 0, 0], ![15, 5, -2, 0], ![13, 6, -3, 0], ![20, -1, -1, 0], ![19, 1, -1, 0],
    ![17, -13, 0, 0], ![21, -2, 0, 0], ![-6, 15, -1, 0], ![21, -4, -1, 0],
    ![16, 5, -1, 0], ![15, 6, -1, 0], ![10, -15, -3, 0], ![17, 4, -1, 0], ![21, -9, 0, 0],
    ![17, 2, -3, 0]]

theorem candidate12PeriodicExample1Block012_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 12
        candidate12PeriodicExample1Block012 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 013 entry in the finite verification table. -/
def candidate12PeriodicExample1Block013 : Fin 32 → (Fin 4 → ℤ) :=
  ![![14, 7, -1, 0], ![21, -3, -1, 0], ![14, -14, 4, -1], ![5, 12, -2, 0],
    ![18, 3, -1, 0], ![19, -12, 0, 0], ![21, -1, 0, 0], ![20, 0, -1, 0], ![22, -5, 0, 0],
    ![13, 8, -1, 0], ![4, 13, -1, 0], ![20, -4, -3, 0], ![22, -4, 0, 0], ![21, -2, -1, 0],
    ![21, -5, -2, 0], ![21, -10, 0, 0], ![20, -1, -2, 0], ![18, -8, -5, 0],
    ![20, -11, -1, 0], ![21, -4, -2, 0], ![22, -3, 0, 0], ![15, 5, -3, 0],
    ![12, 9, -1, 0], ![21, -8, -2, 0], ![-2, 15, -1, 0], ![21, 0, 0, 0], ![20, -9, -3, 0],
    ![17, -14, 0, 0], ![22, -5, -1, 0], ![21, -1, -1, 0], ![20, 1, -1, 0],
    ![19, -12, -2, 0]]

theorem candidate12PeriodicExample1Block013_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 13
        candidate12PeriodicExample1Block013 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 014 entry in the finite verification table. -/
def candidate12PeriodicExample1Block014 : Fin 32 → (Fin 4 → ℤ) :=
  ![![22, -2, 0, 0], ![9, -16, 0, 0], ![15, -15, 0, 0], ![5, 12, -3, 0], ![21, -11, 0, 0],
    ![18, 4, -1, 0], ![17, -9, -6, 0], ![11, 10, -1, 0], ![20, -6, -4, 0],
    ![11, -16, 0, 0], ![22, -3, -1, 0], ![20, -12, -1, 0], ![14, -15, -3, 0],
    ![19, 3, -1, 0], ![15, -15, -2, 0], ![23, -6, 0, 0], ![22, -1, 0, 0], ![21, 0, -1, 0],
    ![23, -7, 0, 0], ![21, -4, -3, 0], ![0, 15, -1, 0], ![23, -4, 0, 0],
    ![16, -15, -1, 0], ![22, -2, -1, 0], ![15, -5, -8, 0], ![23, -8, 0, 0],
    ![6, 13, -1, 0], ![-9, 16, -2, 0], ![10, 11, -1, 0], ![21, -12, 0, 0],
    ![23, -3, 0, 0], ![22, -10, -1, 0]]

theorem candidate12PeriodicExample1Block014_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 14
        candidate12PeriodicExample1Block014 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 015 entry in the finite verification table. -/
def candidate12PeriodicExample1Block015 : Fin 32 → (Fin 4 → ℤ) :=
  ![![17, 5, -2, 0], ![13, -14, -6, 0], ![14, 7, -3, 0], ![23, -6, -1, 0], ![22, 0, 0, 0],
    ![23, -5, -1, 0], ![22, -3, -2, 0], ![19, -14, 0, 0], ![22, -1, -1, 0],
    ![21, 1, -1, 0], ![18, 5, -1, 0], ![23, -2, 0, 0], ![16, 7, -1, 0], ![-7, 14, -6, 0],
    ![16, -1, -7, 0], ![19, 4, -1, 0], ![16, -15, -3, 0], ![15, -16, 0, 0],
    ![22, -11, -1, 0], ![23, -10, 0, 0], ![8, -17, -1, 0], ![23, -3, -1, 0],
    ![6, 13, -2, 0], ![18, -14, -3, 0], ![24, -6, 0, 0], ![22, -8, -3, 0],
    ![24, -5, 0, 0], ![21, -12, -2, 0], ![23, -1, 0, 0], ![22, 0, -1, 0], ![14, 9, -1, 0],
    ![-3, 16, -2, 0]]

theorem candidate12PeriodicExample1Block015_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 15
        candidate12PeriodicExample1Block015 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 016 entry in the finite verification table. -/
def candidate12PeriodicExample1Block016 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -4, 0, 0], ![21, 1, 1, -1], ![22, -9, -3, 0], ![23, -2, -1, 0],
    ![12, -17, -1, 0], ![21, 2, -1, 0], ![23, -11, 0, 0], ![23, -4, -2, 0],
    ![21, 1, -2, 0], ![22, -12, -1, 0], ![24, -3, 0, 0], ![21, -10, -4, 0],
    ![23, -9, -2, 0], ![24, -6, -1, 0], ![19, -15, 0, 0], ![19, 4, -2, 0],
    ![24, -5, -1, 0], ![23, 0, 0, 0], ![8, 13, -1, 0], ![24, -8, -1, 0], ![6, -17, -5, 0],
    ![23, -1, -1, 0], ![22, 1, -1, 0], ![24, -4, -1, 0], ![24, -2, 0, 0],
    ![23, -10, -2, 0], ![14, 5, -6, 0], ![21, -14, 0, 0], ![24, -9, -1, 0],
    ![23, -12, 0, 0], ![-4, 17, -1, 0], ![17, -16, -2, 0]]

theorem candidate12PeriodicExample1Block016_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 16
        candidate12PeriodicExample1Block016 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 017 entry in the finite verification table. -/
def candidate12PeriodicExample1Block017 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, 11, -1, 0], ![23, -2, -2, 0], ![24, -3, -1, 0], ![25, -6, 0, 0],
    ![25, -7, 0, 0], ![21, 3, -1, 0], ![25, -5, 0, 0], ![22, -13, 2, -1],
    ![24, -6, -2, 0], ![25, -8, 0, 0], ![24, -1, 0, 0], ![23, 0, -1, 0], ![24, -5, -2, 0],
    ![25, -4, 0, 0], ![20, -15, -1, 0], ![17, 6, -3, 0], ![8, 13, -2, 0],
    ![24, -2, -1, 0], ![25, -9, 0, 0], ![22, 2, -1, 0], ![16, -17, -1, 0],
    ![21, -14, -2, 0], ![-2, 17, -1, 0], ![9, -18, 0, 0], ![25, -3, 0, 0],
    ![19, -16, 0, 0], ![24, -11, -1, 0], ![11, -18, 0, 0], ![20, 4, -2, 0],
    ![25, -5, -1, 0], ![20, 3, -3, 0], ![25, -10, 0, 0]]

theorem candidate12PeriodicExample1Block017_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 17
        candidate12PeriodicExample1Block017 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 018 entry in the finite verification table. -/
def candidate12PeriodicExample1Block018 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, 0, 0, 0], ![22, 0, -3, 0], ![17, -17, 0, 0], ![22, -14, -1, 0],
    ![24, -1, -1, 0], ![23, 1, -1, 0], ![21, 3, -2, 0], ![25, -2, 0, 0], ![24, -7, -3, 0],
    ![21, 4, -1, 0], ![16, -17, -3, 0], ![23, 0, -2, 0], ![23, -9, -4, 0],
    ![22, 2, 1, -1], ![16, 9, -1, 0], ![24, -12, -1, 0], ![26, -6, 0, 0],
    ![25, -3, -1, 0], ![10, 13, -1, 0], ![13, 10, -3, 0], ![26, -5, 0, 0],
    ![25, -6, -2, 0], ![0, 17, -1, 0], ![23, -14, 0, 0], ![18, -17, -1, 0],
    ![23, -1, -3, 0], ![25, -1, 0, 0], ![15, -18, 0, 0], ![26, -4, 0, 0],
    ![-7, 18, -2, 0], ![25, -9, -2, 0], ![14, -18, -3, 0]]

theorem candidate12PeriodicExample1Block018_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 18
        candidate12PeriodicExample1Block018 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 019 entry in the finite verification table. -/
def candidate12PeriodicExample1Block019 : Fin 32 → (Fin 4 → ℤ) :=
  ![![17, 8, 1, -1], ![25, -2, -1, 0], ![18, 7, -2, 0], ![23, 2, -1, 0], ![24, -1, -2, 0],
    ![25, -12, 0, 0], ![26, -7, -1, 0], ![26, -6, -1, 0], ![26, -3, 0, 0],
    ![21, -16, 0, 0], ![20, 3, -4, 0], ![21, 4, -2, 0], ![26, -5, -1, 0], ![20, 6, -1, 0],
    ![24, -7, -4, 0], ![23, -2, -4, 0], ![26, -9, -1, 0], ![25, 0, 0, 0],
    ![10, -19, -1, 0], ![12, -19, 0, -1], ![8, -19, -3, 0], ![25, -1, -1, 0],
    ![24, 1, -1, 0], ![17, -18, 0, 0], ![26, -2, 0, 0], ![22, 4, -1, 0], ![23, -15, 0, 0],
    ![26, -10, -1, 0], ![24, 0, -2, 0], ![15, 10, -2, 0], ![27, -7, 0, 0],
    ![27, -6, 0, 0]]

theorem candidate12PeriodicExample1Block019_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 19
        candidate12PeriodicExample1Block019 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 020 entry in the finite verification table. -/
def candidate12PeriodicExample1Block020 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -4, -4, 0], ![27, -8, 0, 0], ![26, -3, -1, 0], ![7, 12, -6, 0], ![27, -5, 0, 0],
    ![23, 3, -1, 0], ![22, -14, -2, -1], ![25, -4, -3, 0], ![27, -9, 0, 0],
    ![19, 6, -3, 0], ![26, -11, -1, 0], ![18, -18, -1, 0], ![26, -1, 0, 0],
    ![27, -4, 0, 0], ![14, 11, -2, 0], ![17, 8, -3, 0], ![20, 6, -2, 0], ![9, 14, -2, 0],
    ![12, 11, -4, 0], ![27, -10, 0, 0], ![8, 15, -1, 0], ![24, 2, -1, 0],
    ![21, -17, 0, 0], ![27, -6, -1, 0], ![24, 1, -2, 0], ![11, 10, -6, 0],
    ![27, -3, 0, 0], ![25, -14, 0, 0], ![20, 7, -1, 0], ![27, -5, -1, 0], ![22, 3, -3, 0],
    ![19, 8, -1, 0]]

theorem candidate12PeriodicExample1Block020_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 20
        candidate12PeriodicExample1Block020 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 021 entry in the finite verification table. -/
def candidate12PeriodicExample1Block021 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -2, -4, 0], ![23, -16, 0, 0], ![27, -11, 0, 0], ![13, 12, -2, 0],
    ![26, 0, 0, 0], ![-1, 18, -2, 0], ![18, 9, -1, 0], ![27, -4, -1, 0], ![26, -1, -1, 0],
    ![25, 1, -1, 0], ![21, -17, -2, 0], ![27, -2, 0, 0], ![-12, 15, -9, 0],
    ![23, 2, -3, 0], ![28, -7, 0, 0], ![25, 0, -2, 0], ![28, -6, 0, 0], ![17, 10, -1, 0],
    ![27, -7, -2, 0], ![27, -8, -2, 0], ![26, -13, -1, 0], ![27, -12, 0, 0],
    ![28, -5, 0, 0], ![11, 14, -1, 0], ![24, 3, -1, 0], ![26, -4, -3, 0], ![23, 1, -4, 0],
    ![7, 16, -1, 0], ![25, -15, 0, 0], ![11, -20, 0, 0], ![24, -3, -5, 0],
    ![22, 5, 1, -1]]

theorem candidate12PeriodicExample1Block021_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 21
        candidate12PeriodicExample1Block021 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 022 entry in the finite verification table. -/
def candidate12PeriodicExample1Block022 : Fin 32 → (Fin 4 → ℤ) :=
  ![![27, -1, 0, 0], ![26, 0, -1, 0], ![18, -19, -1, 0], ![19, 8, -2, 0],
    ![-2, 19, -1, 0], ![13, -20, 0, 0], ![28, -7, -1, 0], ![21, -18, 0, 0],
    ![26, -3, -3, 0], ![25, 2, -1, 0], ![26, -1, -2, 0], ![24, -16, -1, 0],
    ![27, -13, 0, 0], ![21, 7, -1, 0], ![28, -3, 0, 0], ![22, 6, -1, 0], ![28, -5, -1, 0],
    ![23, 3, -3, 0], ![19, -19, 0, 0], ![15, 12, -1, 0], ![22, 0, -6, 0],
    ![15, -20, 0, 0], ![27, -3, -2, 0], ![15, -20, -2, 0], ![10, 15, -1, 0],
    ![27, 0, 0, 0], ![22, -17, -3, 0], ![28, -4, -1, 0], ![24, 3, -2, 0],
    ![27, -1, -1, 0], ![26, 1, -1, 0], ![24, 4, -1, 0]]

theorem candidate12PeriodicExample1Block022_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 22
        candidate12PeriodicExample1Block022 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 023 entry in the finite verification table. -/
def candidate12PeriodicExample1Block023 : Fin 32 → (Fin 4 → ℤ) :=
  ![![28, -2, 0, 0], ![29, -8, 0, 0], ![28, -11, -1, 0], ![29, -6, 0, 0], ![26, 0, -2, 0],
    ![21, -12, -8, 0], ![29, -9, 0, 0], ![27, -14, 0, 0], ![0, 19, -1, 0],
    ![27, -2, -2, 0], ![29, -5, 0, 0], ![-7, 20, -2, 0], ![21, 5, -4, 0],
    ![17, -20, 0, 0], ![26, -15, -1, 0], ![29, -10, 0, 0], ![28, -5, -2, 0],
    ![15, -20, -4, 0], ![21, 7, -2, 0], ![28, -12, -1, 0], ![24, -17, -1, 0],
    ![29, -4, 0, 0], ![28, -1, 0, 0], ![27, 0, -1, 0], ![25, -16, 1, -1],
    ![29, -7, -1, 0], ![23, 5, -2, 0], ![23, -18, 0, 0], ![29, -11, 0, 0],
    ![28, -2, -1, 0], ![10, -21, -3, 0], ![26, 2, -1, 0]]

theorem candidate12PeriodicExample1Block023_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 23
        candidate12PeriodicExample1Block023 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 024 entry in the finite verification table. -/
def candidate12PeriodicExample1Block024 : Fin 32 → (Fin 4 → ℤ) :=
  ![![22, 7, -1, 0], ![21, 8, -1, 0], ![26, 1, -2, 0], ![23, 6, -1, 0], ![29, -3, 0, 0],
    ![29, -5, -1, 0], ![27, -15, 0, 0], ![28, -8, -3, 0], ![28, -13, -1, 0],
    ![24, -6, -7, 0], ![25, -17, 0, 0], ![25, 3, 1, -1], ![14, -21, -1, 0],
    ![29, -12, 0, 0], ![14, 13, -2, 0], ![19, 10, -1, 0], ![28, 0, 0, 0],
    ![29, -4, -1, 0], ![-10, 21, -1, 0], ![11, 12, -6, 0], ![30, -7, 0, 0],
    ![27, 1, -1, 0], ![28, -5, -3, 0], ![29, -2, 0, 0], ![30, -6, 0, 0], ![27, -4, -4, 0],
    ![22, -19, -1, 0], ![27, 0, -2, 0], ![18, 11, -1, 0], ![29, -6, -2, 0],
    ![4, -5, -16, 0], ![9, 16, -2, 0]]

theorem candidate12PeriodicExample1Block024_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 24
        candidate12PeriodicExample1Block024 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 025 entry in the finite verification table. -/
def candidate12PeriodicExample1Block025 : Fin 32 → (Fin 4 → ℤ) :=
  ![![30, -5, 0, 0], ![29, -3, -1, 0], ![29, -13, 0, 0], ![20, -20, -1, 0],
    ![26, 3, -1, 0], ![23, 5, -3, 0], ![8, 17, -1, 0], ![21, 8, -2, 0], ![25, -3, -6, 0],
    ![27, -16, 0, 0], ![-6, 21, -1, 0], ![28, -12, -3, 0], ![30, -4, 0, 0],
    ![30, -8, -1, 0], ![29, -1, 0, 0], ![28, 0, -1, 0], ![30, -9, -1, 0],
    ![-1, 6, -15, 0], ![17, -21, -2, 0], ![30, -6, -1, 0], ![28, -3, -3, 0],
    ![21, -20, 0, 0], ![24, 3, -4, 0], ![25, -18, 0, 0], ![26, -17, -1, 0],
    ![24, 6, -1, 0], ![27, 1, -2, 0], ![29, -14, 0, 0], ![30, -3, 0, 0], ![25, 3, -3, 0],
    ![28, -15, -1, 0], ![-1, 20, -2, 0]]

theorem candidate12PeriodicExample1Block025_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 25
        candidate12PeriodicExample1Block025 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 026 entry in the finite verification table. -/
def candidate12PeriodicExample1Block026 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-10, 21, -3, 0], ![25, 5, -1, 0], ![30, -11, -1, 0], ![21, -20, -2, 0],
    ![29, -3, -2, 0], ![11, -22, -2, 0], ![12, 13, -5, 0], ![11, 16, -1, 0],
    ![4, 19, -1, 0], ![29, 0, 0, 0], ![31, -7, 0, 0], ![27, -16, -2, 0], ![31, -9, 0, 0],
    ![29, -1, -1, 0], ![28, 1, -1, 0], ![31, -6, 0, 0], ![30, -2, 0, 0],
    ![30, -12, -1, 0], ![24, -19, -1, 0], ![31, -10, 0, 0], ![28, 0, -2, 0],
    ![23, 6, -3, 0], ![2, 19, -3, 0], ![16, -20, -7, 0], ![31, -5, 0, 0],
    ![29, -2, -2, 0], ![30, -3, -1, 0], ![15, 14, -1, 0], ![23, 7, -2, 0],
    ![27, 3, -1, 0], ![31, -11, 0, 0], ![15, -22, 0, 0]]

theorem candidate12PeriodicExample1Block026_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 26
        candidate12PeriodicExample1Block026 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 027 entry in the finite verification table. -/
def candidate12PeriodicExample1Block027 : Fin 32 → (Fin 4 → ℤ) :=
  ![![20, -21, -1, 0], ![19, 10, -3, 0], ![-2, 21, -1, 0], ![31, -8, -1, 0],
    ![30, -13, -1, 0], ![31, -4, 0, 0], ![29, -9, -4, 0], ![25, 4, -3, 0],
    ![30, -1, 0, 0], ![29, 0, -1, 0], ![-11, 22, 1, -1], ![31, -6, -1, 0],
    ![24, 7, -1, 0], ![31, -12, 0, 0], ![22, 9, -1, 0], ![30, -2, -1, 0],
    ![27, -17, -2, 0], ![28, 2, -1, 0], ![21, -21, 0, 0], ![17, -22, 0, 0],
    ![28, 1, -2, 0], ![31, -5, -1, 0], ![31, -3, 0, 0], ![23, -20, -2, 0],
    ![14, 15, -1, 0], ![29, -16, 0, 0], ![26, 5, -1, 0], ![27, -18, 0, 0],
    ![-4, 21, -3, 0], ![25, 2, -5, 0], ![30, -3, -2, 0], ![18, -22, -1, 0]]

theorem candidate12PeriodicExample1Block027_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 27
        candidate12PeriodicExample1Block027 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 028 entry in the finite verification table. -/
def candidate12PeriodicExample1Block028 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -8, 0, 0], ![15, 14, -2, 0], ![32, -7, 0, 0], ![31, -4, -1, 0], ![30, 0, 0, 0],
    ![21, 8, -4, 0], ![31, -7, -2, 0], ![27, 4, -1, 0], ![32, -6, 0, 0], ![29, 1, -1, 0],
    ![0, 21, -1, 0], ![31, -2, 0, 0], ![22, -21, -1, 0], ![31, -6, -2, 0],
    ![4, 19, -3, 0], ![19, -22, 0, 0], ![26, 4, 0, -1], ![3, 16, -8, 0], ![32, -5, 0, 0],
    ![23, 8, -2, 0], ![30, -2, -2, 0], ![31, -3, -1, 0], ![30, -15, -1, 0],
    ![31, -14, 0, 0], ![28, 3, -1, 0], ![13, 16, -1, 0], ![21, -1, -10, 0],
    ![32, -8, -1, 0], ![32, -9, -1, 0], ![25, -20, 0, 0], ![29, -17, 0, 0],
    ![31, -12, -2, 0]]

theorem candidate12PeriodicExample1Block028_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 28
        candidate12PeriodicExample1Block028 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 029 entry in the finite verification table. -/
def candidate12PeriodicExample1Block029 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -4, 0, 0], ![32, -10, -1, 0], ![18, 13, -1, 0], ![24, 8, -1, 0],
    ![31, -1, 0, 0], ![30, 0, -1, 0], ![6, 19, -2, 0], ![31, -4, -2, 0], ![20, 11, -2, 0],
    ![31, -8, -3, 0], ![27, -19, 0, 0], ![31, -2, -1, 0], ![-12, 23, -1, 0],
    ![29, 2, -1, 0], ![16, -23, -1, 0], ![27, 4, -2, 0], ![32, -5, -1, 0],
    ![27, 3, -3, 0], ![32, -3, 0, 0], ![21, -22, 0, 0], ![30, -5, -4, 0], ![27, 5, -1, 0],
    ![9, 18, 1, -1], ![32, -12, -1, 0], ![26, -19, -3, 0], ![33, -8, 0, 0],
    ![33, -9, 0, 0], ![29, 0, -3, 0], ![33, -7, 0, 0], ![9, 18, -2, 0], ![12, 17, -1, 0],
    ![33, -10, 0, 0]]

theorem candidate12PeriodicExample1Block029_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 29
        candidate12PeriodicExample1Block029 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 030 entry in the finite verification table. -/
def candidate12PeriodicExample1Block030 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -21, -1, 0], ![31, 0, 0, 0], ![29, -17, -2, 0], ![33, -6, 0, 0],
    ![22, 9, -3, 0], ![31, -1, -1, 0], ![30, 1, -1, 0], ![29, -18, 0, 0], ![32, -2, 0, 0],
    ![30, -1, 0, -1], ![18, 13, -2, 0], ![22, -22, -1, 0], ![30, 0, -2, 0],
    ![27, 1, -5, 0], ![33, -5, 0, 0], ![27, -18, -4, 0], ![-6, 23, -1, 0],
    ![31, -16, 0, 0], ![32, -3, -1, 0], ![23, 0, -9, 0], ![16, 15, -1, 0],
    ![33, -12, 0, 0], ![25, -21, 0, 0], ![31, -10, -4, 0], ![30, -17, -1, 0],
    ![33, -7, -1, 0], ![28, -19, -1, 0], ![5, 20, -2, 0], ![11, -24, 1, -1],
    ![33, -4, 0, 0], ![24, 9, -1, 0], ![23, -22, 0, 0]]

theorem candidate12PeriodicExample1Block030_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 30
        candidate12PeriodicExample1Block030 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 031 entry in the finite verification table. -/
def candidate12PeriodicExample1Block031 : Fin 32 → (Fin 4 → ℤ) :=
  ![![26, 7, -1, 0], ![33, -6, -1, 0], ![32, -1, 0, 0], ![31, 0, -1, 0], ![32, -4, -2, 0],
    ![31, -3, -3, 0], ![33, -13, 0, 0], ![27, 6, -1, 0], ![32, -7, -3, 0],
    ![32, -2, -1, 0], ![25, -21, -2, 0], ![30, 2, -1, 0], ![22, 11, -1, 0],
    ![33, -5, -1, 0], ![30, 1, -2, 0], ![33, -9, 1, -1], ![33, -3, 0, 0],
    ![13, -24, 0, 0], ![28, 5, -1, 0], ![15, 16, -1, 0], ![34, -8, 0, 0], ![23, 8, -4, 0],
    ![32, -15, -1, 0], ![33, -8, -2, 0], ![34, -7, 0, 0], ![15, -24, 0, 0],
    ![27, -19, -4, 0], ![33, -14, 0, 0], ![26, -21, -1, 0], ![33, -4, -1, 0],
    ![29, 3, -2, 0], ![30, -18, -1, 0]]

theorem candidate12PeriodicExample1Block031_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 31
        candidate12PeriodicExample1Block031 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 032 entry in the finite verification table. -/
def candidate12PeriodicExample1Block032 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, 0, 0, 0], ![29, 4, -1, 0], ![30, -9, -6, 0], ![29, 2, -3, 0], ![32, -1, -1, 0],
    ![31, 1, -1, 0], ![32, -13, -3, 0], ![33, -2, 0, 0], ![24, 9, -2, 0],
    ![17, -24, 0, 0], ![20, 13, -1, 0], ![28, -20, -1, 0], ![34, -5, 0, 0],
    ![23, 10, -2, 0], ![22, -23, -1, 0], ![32, -4, -3, 0], ![34, -9, -1, 0],
    ![33, -3, -1, 0], ![33, -5, -2, 0], ![25, -22, 0, 0], ![33, -15, 0, 0],
    ![26, -4, -9, 0], ![34, -7, -1, 0], ![-11, 24, -2, 0], ![29, -15, -6, 0],
    ![26, 8, -1, 0], ![34, -11, -1, 0], ![31, -18, 0, 0], ![34, -4, 0, 0],
    ![27, 7, -1, 0], ![26, -21, -3, 0], ![34, -6, -1, 0]]

theorem candidate12PeriodicExample1Block032_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 32
        candidate12PeriodicExample1Block032 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 033 entry in the finite verification table. -/
def candidate12PeriodicExample1Block033 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -6, -4, 0], ![19, -24, 0, 0], ![33, -1, 0, 0], ![32, 0, -1, 0],
    ![32, -3, -3, 0], ![29, -20, 0, 0], ![0, 21, -5, 0], ![30, -2, -5, 0],
    ![31, 0, 0, -1], ![33, -2, -1, 0], ![30, -19, -1, 0], ![31, 2, -1, 0],
    ![34, -5, -1, 0], ![33, -14, -2, 0], ![31, 1, -2, 0], ![20, -24, -1, 0],
    ![34, -3, 0, 0], ![35, -8, 0, 0], ![6, 21, -1, 0], ![35, -10, 0, 0],
    ![34, -13, -1, 0], ![25, 6, -5, 0], ![35, -7, 0, 0], ![26, -22, -1, 0],
    ![18, 15, -1, 0], ![31, 0, -3, 0], ![35, -11, 0, 0], ![0, 0, -19, 0],
    ![12, -25, -1, 0], ![34, -4, -1, 0], ![24, -23, -1, 0], ![35, -6, 0, 0]]

theorem candidate12PeriodicExample1Block033_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 33
        candidate12PeriodicExample1Block033 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 034 entry in the finite verification table. -/
def candidate12PeriodicExample1Block034 : Fin 32 → (Fin 4 → ℤ) :=
  ![![28, -21, -1, 0], ![33, 0, 0, 0], ![14, -25, -3, 0], ![29, -20, -2, 0],
    ![34, -6, -2, 0], ![35, -12, 0, 0], ![31, -19, 0, 0], ![34, -14, -1, 0],
    ![34, -2, 0, 0], ![19, 14, -2, 0], ![33, -9, -4, 0], ![32, -16, -3, 0],
    ![35, -5, 0, 0], ![35, -9, -1, 0], ![21, 7, -8, 0], ![27, -22, 0, 0], ![28, 6, -2, 0],
    ![33, -2, -2, 0], ![33, -17, 0, 0], ![-5, 24, -2, 0], ![35, -13, 0, 0],
    ![31, 3, -1, 0], ![26, 9, -1, 0], ![27, 8, -1, 0], ![30, -19, -3, 0],
    ![25, 10, -1, 0], ![29, -21, 0, 0], ![29, 4, -3, 0], ![28, 7, -1, 0], ![35, -4, 0, 0],
    ![34, -15, -1, 0], ![35, -6, -1, 0]]

theorem candidate12PeriodicExample1Block034_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 34
        candidate12PeriodicExample1Block034 =
      true :=
  by decide +kernel

/-- The candidate 12 periodic example 1 block 035 entry in the finite verification table. -/
def candidate12PeriodicExample1Block035 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, 11, -1, 0], ![34, -15, 2, -1], ![18, 15, -2, 0], ![29, 0, -6, 0],
    ![34, -1, 0, 0], ![33, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem candidate12PeriodicExample1Block035_checked :
    periodicTailInitialBlockCheck candidate12PeriodicExample1Matrix 1125 35
        candidate12PeriodicExample1Block035 =
      true :=
  by decide +kernel

end Freely290
