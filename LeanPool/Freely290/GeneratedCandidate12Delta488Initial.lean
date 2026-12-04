/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12Delta488Core

/-! # Generated candidate 12 delta 488 initial

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 delta 488 initial block 000 entry in the finite verification table. -/
def candidate12Delta488InitialBlock000 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, -1, 0, 0], ![0, 0, -1, 0], ![2, 0, 0, 0],
    ![1, -1, -1, 0], ![0, 1, -1, 0], ![1, -2, 0, 0], ![3, -1, 0, 0], ![3, 0, 0, 0],
    ![0, -1, -2, -1], ![3, -2, 0, 0], ![0, -1, -2, 0], ![3, -1, -1, 0], ![4, -1, 0, 0],
    ![3, -2, -1, 0], ![4, 0, 0, 0], ![1, -3, -1, 0], ![3, -3, 0, 0], ![1, -3, -2, -1],
    ![4, -1, -1, 0], ![4, -2, -1, 0], ![5, -1, 0, 0], ![5, -2, 0, 0], ![0, 3, -1, 0],
    ![5, 0, 0, 0], ![4, -3, -1, 0], ![3, 0, -2, 0], ![5, -3, 0, 0], ![3, -4, 0, 0],
    ![4, 1, -1, 0], ![3, -4, -1, 0]]

theorem candidate12Delta488InitialBlock000_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 0
        candidate12Delta488InitialBlock000 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 001 entry in the finite verification table. -/
def candidate12Delta488InitialBlock001 : Fin 32 → (Fin 4 → ℤ) :=
  ![![6, -1, 0, 0], ![5, 0, -1, 0], ![3, 1, -2, 0], ![4, -4, -1, 0], ![6, 0, 0, 0],
    ![5, -4, 0, 0], ![2, -4, -3, -1], ![6, -2, -1, 0], ![6, -1, -1, 0], ![5, 1, -1, 0],
    ![6, -3, -1, 0], ![7, -2, 0, 0], ![7, -1, 0, 0], ![6, 0, -1, 0], ![7, -3, 0, 0],
    ![5, 0, -2, 0], ![4, -5, -1, 0], ![7, 0, 0, 0], ![5, -5, 0, 0], ![7, -2, -1, 0],
    ![6, -2, -2, 0], ![7, -4, 0, 0], ![6, 1, -1, 0], ![4, 0, -3, 0], ![8, -2, 0, 0],
    ![5, -5, -2, -1], ![8, -1, 0, 0], ![7, 0, -1, 0], ![6, -5, -1, 0], ![5, -1, -3, 0],
    ![5, -5, -2, 0], ![3, -6, 0, 0]]

theorem candidate12Delta488InitialBlock001_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 1
        candidate12Delta488InitialBlock001 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 002 entry in the finite verification table. -/
def candidate12Delta488InitialBlock002 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, 0, 0, 0], ![8, -2, -1, 0], ![8, -3, -1, 0], ![5, -6, 0, 0], ![8, -1, -1, 0],
    ![7, 1, -1, 0], ![6, 1, -2, 0], ![9, -2, 0, 0], ![9, -3, 0, 0], ![3, -4, -4, 0],
    ![9, -1, 0, 0], ![8, 0, -1, 0], ![-4, 5, -3, 0], ![9, -4, 0, 0], ![3, 1, -4, 0],
    ![7, -6, 0, 0], ![8, -5, -1, 0], ![9, 0, 0, 0], ![0, 1, -5, 0], ![7, 2, -1, 0],
    ![6, 3, -1, 0], ![9, -1, -1, 0], ![9, -5, 0, 0], ![0, -4, -5, 0], ![10, -2, 0, 0],
    ![5, 4, -1, 0], ![3, -7, -2, 0], ![5, 2, -3, 0], ![10, -1, 0, 0], ![9, 0, -1, 0],
    ![6, -7, -1, 0], ![1, -6, -4, 0]]

theorem candidate12Delta488InitialBlock002_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 2
        candidate12Delta488InitialBlock002 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 003 entry in the finite verification table. -/
def candidate12Delta488InitialBlock003 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-2, 7, -1, 0], ![9, -2, -2, 0], ![7, -7, 0, 0], ![9, -6, 0, 0], ![10, 0, 0, 0],
    ![10, -4, -1, 0], ![9, -1, -2, 0], ![8, -4, -3, 0], ![10, -1, -1, 0], ![9, 1, -1, 0],
    ![11, -3, 0, 0], ![11, -2, 0, 0], ![10, -5, -1, 0], ![11, -4, 0, 0], ![8, -7, -1, 0],
    ![4, -8, -1, 0], ![11, -1, 0, 0], ![5, -8, 0, 0], ![10, -3, -2, 0], ![3, -8, -2, 0],
    ![11, -5, 0, 0], ![11, -3, -1, 0], ![3, -7, -4, 0], ![11, -2, -1, 0], ![8, 3, -1, 0],
    ![11, 0, 0, 0], ![10, -1, -2, 0], ![7, 4, -1, 0], ![9, 1, -2, 0], ![11, -1, -1, 0],
    ![12, -3, 0, 0], ![11, -6, 0, 0]]

theorem candidate12Delta488InitialBlock003_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 3
        candidate12Delta488InitialBlock003 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 004 entry in the finite verification table. -/
def candidate12Delta488InitialBlock004 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, -2, 0, 0], ![3, 6, -2, 0], ![6, 5, -1, 0], ![8, -8, -1, 0], ![10, 0, -2, 0],
    ![-3, -1, -7, 0], ![12, -1, 0, 0], ![11, 0, -1, 0], ![10, -3, -3, 0], ![9, -8, 0, 0],
    ![12, -3, -1, 0], ![12, -4, -1, 0], ![4, -9, -1, 0], ![12, -2, -1, 0],
    ![11, -7, 0, 0], ![10, 2, -1, 0], ![12, 0, 0, 0], ![8, 2, -3, 0], ![10, 1, -2, 0],
    ![-1, 8, -2, 0], ![13, -3, 0, 0], ![13, -4, 0, 0], ![-4, 9, -1, 0], ![13, -2, 0, 0],
    ![8, 2, -3, -1], ![12, -6, -1, 0], ![13, -5, 0, 0], ![11, 0, -2, 0], ![8, -9, -1, 0],
    ![10, 0, -3, 0], ![13, -1, 0, 0], ![12, 0, -1, 0]]

theorem candidate12Delta488InitialBlock004_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 4
        candidate12Delta488InitialBlock004 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 005 entry in the finite verification table. -/
def candidate12Delta488InitialBlock005 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, -2, -2, 0], ![11, -8, 0, 0], ![9, -9, 0, 0], ![13, -6, 0, 0], ![10, 3, -1, 0],
    ![13, -2, -1, 0], ![12, -7, -1, 0], ![11, 2, -1, 0], ![12, -1, -2, 0], ![13, 0, 0, 0],
    ![8, 5, -1, 0], ![6, 2, -5, 0], ![14, -3, 0, 0], ![13, -1, -1, 0], ![12, 1, -1, 0],
    ![5, -10, 0, 0], ![14, -2, 0, 0], ![5, -10, -2, 0], ![8, -9, -3, 0], ![7, -10, 0, 0],
    ![12, 0, -2, 0], ![11, 0, -3, 0], ![13, -5, -2, 0], ![12, -8, -1, 0], ![14, -1, 0, 0],
    ![13, 0, -1, 0], ![14, -3, -1, 0], ![9, 4, -2, 0], ![14, -5, -1, 0], ![11, 3, -1, 0],
    ![13, -6, -2, -1], ![9, -10, 0, 0]]

theorem candidate12Delta488InitialBlock005_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 5
        candidate12Delta488InitialBlock005 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 006 entry in the finite verification table. -/
def candidate12Delta488InitialBlock006 : Fin 32 → (Fin 4 → ℤ) :=
  ![![6, 7, -1, 0], ![13, -8, 0, 0], ![13, -1, -2, 0], ![14, -6, -1, 0], ![14, 0, 0, 0],
    ![15, -4, 0, 0], ![15, -3, 0, 0], ![9, 2, -4, 0], ![15, -5, 0, 0], ![13, 1, -1, 0],
    ![10, -9, -3, 0], ![15, -2, 0, 0], ![12, -9, -1, 0], ![-3, 10, -2, 0],
    ![14, -7, -1, 0], ![15, -6, 0, 0], ![12, -4, -4, 0], ![5, 8, -1, 0], ![6, -11, -1, 0],
    ![11, -10, 0, 0], ![15, -1, 0, 0], ![14, 0, -1, 0], ![13, -9, 0, 0], ![11, 4, -1, 0],
    ![12, 3, -1, 0], ![11, 2, -3, 0], ![15, -7, 0, 0], ![15, -2, -1, 0], ![-6, 11, -1, 0],
    ![13, 2, -1, 0], ![14, -1, -2, 0], ![7, -8, -6, 0]]

theorem candidate12Delta488InitialBlock006_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 6
        candidate12Delta488InitialBlock006 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 007 entry in the finite verification table. -/
def candidate12Delta488InitialBlock007 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -4, 0, 0], ![15, 0, 0, 0], ![16, -3, 0, 0], ![10, -10, -3, 0],
    ![13, -4, -4, -1], ![15, -1, -1, 0], ![14, 1, -1, 0], ![15, -4, -2, 0],
    ![16, -2, 0, 0], ![15, -8, 0, 0], ![10, -11, -1, 0], ![13, 0, -3, 0], ![8, 7, -1, 0],
    ![15, -6, -2, 0], ![10, -3, -6, 0], ![13, -10, 0, 0], ![16, -5, -1, 0],
    ![15, -2, -2, 0], ![16, -1, 0, 0], ![15, 0, -1, 0], ![14, -7, -3, 0], ![13, 3, -1, 0],
    ![15, -7, -2, 0], ![15, -7, -2, -1], ![10, 3, -4, 0], ![16, -2, -1, 0],
    ![14, -1, -3, 0], ![14, 2, -1, 0], ![15, -9, 0, 0], ![17, -4, 0, 0], ![17, -5, 0, 0],
    ![8, -12, -1, 0]]

theorem candidate12Delta488InitialBlock007_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 7
        candidate12Delta488InitialBlock007 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 008 entry in the finite verification table. -/
def candidate12Delta488InitialBlock008 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, 0, 0, 0], ![13, -10, -2, 0], ![12, -11, -1, 0], ![17, -6, 0, 0],
    ![16, -1, -1, 0], ![9, -12, 0, 0], ![-4, 11, -3, 0], ![17, -2, 0, 0],
    ![16, -3, -2, 0], ![14, 0, -3, 0], ![16, -5, -2, -1], ![16, -8, -1, 0],
    ![17, -7, 0, 0], ![17, -4, -1, 0], ![6, 9, -1, 0], ![8, -12, -3, 0], ![16, -2, -2, 0],
    ![17, -3, -1, 0], ![17, -1, 0, 0], ![15, -10, 0, 0], ![14, 3, -1, 0],
    ![11, -12, 0, 0], ![-2, 11, -3, 0], ![11, 6, -1, 0], ![4, 9, -3, 0], ![17, -8, 0, 0],
    ![0, 9, -5, 0], ![15, 2, -1, 0], ![18, -4, 0, 0], ![-1, 11, -2, -1], ![15, 1, -2, 0],
    ![11, -12, -2, 0]]

theorem candidate12Delta488InitialBlock008_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 8
        candidate12Delta488InitialBlock008 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 009 entry in the finite verification table. -/
def candidate12Delta488InitialBlock009 : Fin 32 → (Fin 4 → ℤ) :=
  ![![18, -3, 0, 0], ![17, 0, 0, 0], ![14, -11, -1, 0], ![12, -12, -1, 0],
    ![6, -13, -1, 0], ![17, -1, -1, 0], ![16, 1, -1, 0], ![14, -10, -3, 0],
    ![18, -2, 0, 0], ![15, -10, -2, 0], ![17, -9, 0, 0], ![13, 4, -2, 0],
    ![18, -5, -1, 0], ![13, -12, 0, 0], ![15, -11, 0, 0], ![18, -6, -1, 0],
    ![11, -9, -6, 0], ![14, 4, -1, 0], ![18, -3, -1, 0], ![14, 2, -3, 0], ![18, -1, 0, 0],
    ![17, 0, -1, 0], ![18, -7, -1, 0], ![17, -8, -2, 0], ![-6, 11, -5, 0],
    ![13, -6, -6, 0], ![-4, 13, -1, 0], ![18, -2, -1, 0], ![19, -5, 0, 0],
    ![19, -4, 0, 0], ![8, 9, -1, 0], ![19, -6, 0, 0]]

theorem candidate12Delta488InitialBlock009_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 9
        candidate12Delta488InitialBlock009 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 010 entry in the finite verification table. -/
def candidate12Delta488InitialBlock010 : Fin 32 → (Fin 4 → ℤ) :=
  ![![4, 11, -1, 0], ![18, -8, -1, 0], ![19, -3, 0, 0], ![7, -4, -9, 0], ![18, 0, 0, 0],
    ![17, -3, -3, 0], ![19, -7, 0, 0], ![9, 8, -2, 0], ![18, -1, -1, 0], ![17, 1, -1, 0],
    ![16, -11, -1, 0], ![19, -2, 0, 0], ![14, 4, -2, 0], ![15, -12, 0, 0],
    ![14, 3, -3, 0], ![19, -4, -1, 0], ![18, -9, -1, 0], ![19, -8, 0, 0],
    ![13, -13, 0, 0], ![15, 4, -1, 0], ![18, -2, -2, 0], ![19, -3, -1, 0],
    ![18, -3, -2, -1], ![7, -14, 0, 0], ![19, -1, 0, 0], ![18, 0, -1, 0], ![10, 7, -3, 0],
    ![9, -14, 0, 0], ![12, 7, -1, 0], ![9, -14, -2, 0], ![20, -5, 0, 0], ![19, -2, -1, 0]]

theorem candidate12Delta488InitialBlock010_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 10
        candidate12Delta488InitialBlock010 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 011 entry in the finite verification table. -/
def candidate12Delta488InitialBlock011 : Fin 32 → (Fin 4 → ℤ) :=
  ![![20, -4, 0, 0], ![17, 2, -1, 0], ![0, 13, -1, 0], ![18, -10, -1, 0],
    ![14, -13, -1, 0], ![19, -6, -2, 0], ![20, -3, 0, 0], ![11, -14, 0, 0],
    ![18, -3, -3, 0], ![19, 0, 0, 0], ![19, -7, -2, 0], ![7, -14, -4, 0], ![6, 11, -1, 0],
    ![19, -1, -1, 0], ![18, 1, -1, 0], ![15, 4, -2, 0], ![20, -2, 0, 0], ![20, -6, -1, 0],
    ![12, 5, -4, 0], ![19, -10, 0, 0], ![18, 0, -2, 0], ![17, -12, 0, 0],
    ![20, -7, -1, 0], ![16, 4, -1, 0], ![12, 7, -2, 0], ![19, -2, -2, 0],
    ![20, -3, -1, 0], ![13, -14, 0, 0], ![2, 7, -8, 0], ![17, 3, -1, 0], ![20, -1, 0, 0],
    ![19, 0, -1, 0]]

theorem candidate12Delta488InitialBlock011_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 11
        candidate12Delta488InitialBlock011 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 012 entry in the finite verification table. -/
def candidate12Delta488InitialBlock012 : Fin 32 → (Fin 4 → ℤ) :=
  ![![19, -9, -2, 0], ![19, -5, -3, 0], ![21, -5, 0, 0], ![21, -6, 0, 0],
    ![18, -4, -4, 0], ![21, -4, 0, 0], ![8, -15, -1, 0], ![18, 2, -1, 0], ![21, -7, 0, 0],
    ![9, 10, -1, 0], ![19, -11, 0, 0], ![14, -14, -1, 0], ![21, -3, 0, 0],
    ![19, -3, -3, 0], ![10, -15, -1, 0], ![9, 9, -2, -1], ![20, 0, 0, 0], ![21, -8, 0, 0],
    ![15, 5, -2, 0], ![13, 6, -3, 0], ![20, -1, -1, 0], ![19, 1, -1, 0], ![17, -13, 0, 0],
    ![21, -2, 0, 0], ![-6, 15, -1, 0], ![21, -4, -1, 0], ![16, 5, -1, 0], ![15, 6, -1, 0],
    ![10, -15, -3, 0], ![17, 4, -1, 0], ![21, -9, 0, 0], ![17, 2, -3, 0]]

theorem candidate12Delta488InitialBlock012_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 12
        candidate12Delta488InitialBlock012 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 013 entry in the finite verification table. -/
def candidate12Delta488InitialBlock013 : Fin 32 → (Fin 4 → ℤ) :=
  ![![14, 7, -1, 0], ![21, -3, -1, 0], ![20, -3, -2, -1], ![5, 12, -2, 0],
    ![18, 3, -1, 0], ![19, -12, 0, 0], ![21, -1, 0, 0], ![20, 0, -1, 0], ![22, -5, 0, 0],
    ![13, 8, -1, 0], ![4, 13, -1, 0], ![20, -4, -3, 0], ![22, -4, 0, 0], ![21, -2, -1, 0],
    ![21, -5, -2, 0], ![21, -10, 0, 0], ![20, -1, -2, 0], ![18, -8, -5, 0],
    ![20, -11, -1, 0], ![21, -4, -2, 0], ![22, -3, 0, 0], ![15, 5, -3, 0],
    ![12, 9, -1, 0], ![21, -8, -2, 0], ![-2, 15, -1, 0], ![21, 0, 0, 0], ![20, -9, -3, 0],
    ![17, -14, 0, 0], ![22, -5, -1, 0], ![21, -1, -1, 0], ![20, 1, -1, 0],
    ![19, -12, -2, 0]]

theorem candidate12Delta488InitialBlock013_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 13
        candidate12Delta488InitialBlock013 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 014 entry in the finite verification table. -/
def candidate12Delta488InitialBlock014 : Fin 32 → (Fin 4 → ℤ) :=
  ![![22, -2, 0, 0], ![9, -16, 0, 0], ![15, -15, 0, 0], ![5, 12, -3, 0], ![21, -11, 0, 0],
    ![18, 4, -1, 0], ![17, -9, -6, 0], ![11, 10, -1, 0], ![20, -6, -4, 0],
    ![11, -16, 0, 0], ![22, -3, -1, 0], ![20, -12, -1, 0], ![14, -15, -3, 0],
    ![19, 3, -1, 0], ![15, -15, -2, 0], ![23, -6, 0, 0], ![22, -1, 0, 0], ![21, 0, -1, 0],
    ![23, -7, 0, 0], ![21, -4, -3, 0], ![0, 15, -1, 0], ![23, -4, 0, 0],
    ![16, -15, -1, 0], ![22, -2, -1, 0], ![15, -5, -8, 0], ![23, -8, 0, 0],
    ![6, 13, -1, 0], ![-9, 16, -2, 0], ![10, 11, -1, 0], ![21, -12, 0, 0],
    ![23, -3, 0, 0], ![22, -10, -1, 0]]

theorem candidate12Delta488InitialBlock014_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 14
        candidate12Delta488InitialBlock014 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 015 entry in the finite verification table. -/
def candidate12Delta488InitialBlock015 : Fin 32 → (Fin 4 → ℤ) :=
  ![![17, 5, -2, 0], ![13, -14, -6, 0], ![14, 7, -3, 0], ![23, -6, -1, 0], ![22, 0, 0, 0],
    ![23, -5, -1, 0], ![22, -3, -2, 0], ![19, -14, 0, 0], ![22, -1, -1, 0],
    ![21, 1, -1, 0], ![18, 5, -1, 0], ![23, -2, 0, 0], ![16, 7, -1, 0], ![-7, 14, -6, 0],
    ![16, -1, -7, 0], ![19, 4, -1, 0], ![16, -15, -3, 0], ![15, -16, 0, 0],
    ![22, -11, -1, 0], ![23, -10, 0, 0], ![8, -17, -1, 0], ![23, -3, -1, 0],
    ![6, 13, -2, 0], ![18, -14, -3, 0], ![24, -6, 0, 0], ![22, -8, -3, 0],
    ![24, -5, 0, 0], ![21, -12, -2, 0], ![23, -1, 0, 0], ![22, 0, -1, 0], ![14, 9, -1, 0],
    ![-3, 16, -2, 0]]

theorem candidate12Delta488InitialBlock015_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 15
        candidate12Delta488InitialBlock015 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 016 entry in the finite verification table. -/
def candidate12Delta488InitialBlock016 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -4, 0, 0], ![15, 7, -2, -1], ![22, -9, -3, 0], ![23, -2, -1, 0],
    ![12, -17, -1, 0], ![21, 2, -1, 0], ![23, -11, 0, 0], ![23, -4, -2, 0],
    ![21, 1, -2, 0], ![22, -12, -1, 0], ![24, -3, 0, 0], ![21, -10, -4, 0],
    ![23, -9, -2, 0], ![24, -6, -1, 0], ![19, -15, 0, 0], ![19, 4, -2, 0],
    ![24, -5, -1, 0], ![23, 0, 0, 0], ![8, 13, -1, 0], ![24, -8, -1, 0], ![6, -17, -5, 0],
    ![23, -1, -1, 0], ![22, 1, -1, 0], ![24, -4, -1, 0], ![24, -2, 0, 0],
    ![23, -10, -2, 0], ![14, 5, -6, 0], ![21, -14, 0, 0], ![24, -9, -1, 0],
    ![23, -12, 0, 0], ![-4, 17, -1, 0], ![17, -16, -2, 0]]

theorem candidate12Delta488InitialBlock016_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 16
        candidate12Delta488InitialBlock016 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 017 entry in the finite verification table. -/
def candidate12Delta488InitialBlock017 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, 11, -1, 0], ![23, -2, -2, 0], ![24, -3, -1, 0], ![25, -6, 0, 0],
    ![25, -7, 0, 0], ![21, 3, -1, 0], ![25, -5, 0, 0], ![24, -9, -1, -1],
    ![24, -6, -2, 0], ![25, -8, 0, 0], ![24, -1, 0, 0], ![23, 0, -1, 0], ![24, -5, -2, 0],
    ![25, -4, 0, 0], ![20, -15, -1, 0], ![17, 6, -3, 0], ![8, 13, -2, 0],
    ![24, -2, -1, 0], ![25, -9, 0, 0], ![22, 2, -1, 0], ![16, -17, -1, 0],
    ![21, -14, -2, 0], ![-2, 17, -1, 0], ![9, -18, 0, 0], ![25, -3, 0, 0],
    ![19, -16, 0, 0], ![24, -11, -1, 0], ![11, -18, 0, 0], ![20, 4, -2, 0],
    ![25, -5, -1, 0], ![20, 3, -3, 0], ![25, -10, 0, 0]]

theorem candidate12Delta488InitialBlock017_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 17
        candidate12Delta488InitialBlock017 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 018 entry in the finite verification table. -/
def candidate12Delta488InitialBlock018 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, 0, 0, 0], ![22, 0, -3, 0], ![17, -17, 0, 0], ![22, -14, -1, 0],
    ![24, -1, -1, 0], ![23, 1, -1, 0], ![21, 3, -2, 0], ![25, -2, 0, 0], ![24, -7, -3, 0],
    ![21, 4, -1, 0], ![16, -17, -3, 0], ![23, 0, -2, 0], ![23, -9, -4, 0],
    ![24, -7, -3, -1], ![16, 9, -1, 0], ![24, -12, -1, 0], ![26, -6, 0, 0],
    ![25, -3, -1, 0], ![10, 13, -1, 0], ![13, 10, -3, 0], ![26, -5, 0, 0],
    ![25, -6, -2, 0], ![0, 17, -1, 0], ![23, -14, 0, 0], ![18, -17, -1, 0],
    ![23, -1, -3, 0], ![25, -1, 0, 0], ![15, -18, 0, 0], ![26, -4, 0, 0],
    ![-7, 18, -2, 0], ![25, -9, -2, 0], ![14, -18, -3, 0]]

theorem candidate12Delta488InitialBlock018_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 18
        candidate12Delta488InitialBlock018 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 019 entry in the finite verification table. -/
def candidate12Delta488InitialBlock019 : Fin 32 → (Fin 4 → ℤ) :=
  ![![25, -8, -2, -1], ![25, -2, -1, 0], ![18, 7, -2, 0], ![23, 2, -1, 0],
    ![24, -1, -2, 0], ![25, -12, 0, 0], ![26, -7, -1, 0], ![26, -6, -1, 0],
    ![26, -3, 0, 0], ![21, -16, 0, 0], ![20, 3, -4, 0], ![21, 4, -2, 0], ![26, -5, -1, 0],
    ![20, 6, -1, 0], ![24, -7, -4, 0], ![23, -2, -4, 0], ![26, -9, -1, 0], ![25, 0, 0, 0],
    ![10, -19, -1, 0], ![9, 13, -2, -1], ![8, -19, -3, 0], ![25, -1, -1, 0],
    ![24, 1, -1, 0], ![17, -18, 0, 0], ![26, -2, 0, 0], ![22, 4, -1, 0], ![23, -15, 0, 0],
    ![26, -10, -1, 0], ![24, 0, -2, 0], ![15, 10, -2, 0], ![27, -7, 0, 0],
    ![27, -6, 0, 0]]

theorem candidate12Delta488InitialBlock019_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 19
        candidate12Delta488InitialBlock019 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 020 entry in the finite verification table. -/
def candidate12Delta488InitialBlock020 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -4, -4, 0], ![27, -8, 0, 0], ![26, -3, -1, 0], ![7, 12, -6, 0], ![27, -5, 0, 0],
    ![23, 3, -1, 0], ![26, -10, -1, -1], ![25, -4, -3, 0], ![27, -9, 0, 0],
    ![19, 6, -3, 0], ![26, -11, -1, 0], ![18, -18, -1, 0], ![26, -1, 0, 0],
    ![27, -4, 0, 0], ![14, 11, -2, 0], ![17, 8, -3, 0], ![20, 6, -2, 0], ![9, 14, -2, 0],
    ![12, 11, -4, 0], ![27, -10, 0, 0], ![8, 15, -1, 0], ![24, 2, -1, 0],
    ![21, -17, 0, 0], ![27, -6, -1, 0], ![24, 1, -2, 0], ![11, 10, -6, 0],
    ![27, -3, 0, 0], ![25, -14, 0, 0], ![20, 7, -1, 0], ![27, -5, -1, 0], ![22, 3, -3, 0],
    ![19, 8, -1, 0]]

theorem candidate12Delta488InitialBlock020_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 20
        candidate12Delta488InitialBlock020 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 021 entry in the finite verification table. -/
def candidate12Delta488InitialBlock021 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -2, -4, 0], ![23, -16, 0, 0], ![27, -11, 0, 0], ![13, 12, -2, 0],
    ![26, 0, 0, 0], ![-1, 18, -2, 0], ![18, 9, -1, 0], ![27, -4, -1, 0], ![26, -1, -1, 0],
    ![25, 1, -1, 0], ![21, -17, -2, 0], ![27, -2, 0, 0], ![-12, 15, -9, 0],
    ![23, 2, -3, 0], ![28, -7, 0, 0], ![25, 0, -2, 0], ![28, -6, 0, 0], ![17, 10, -1, 0],
    ![27, -7, -2, 0], ![27, -8, -2, 0], ![26, -13, -1, 0], ![27, -12, 0, 0],
    ![28, -5, 0, 0], ![11, 14, -1, 0], ![24, 3, -1, 0], ![26, -4, -3, 0], ![23, 1, -4, 0],
    ![7, 16, -1, 0], ![25, -15, 0, 0], ![11, -20, 0, 0], ![24, -3, -5, 0],
    ![27, -7, -2, -1]]

theorem candidate12Delta488InitialBlock021_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 21
        candidate12Delta488InitialBlock021 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 022 entry in the finite verification table. -/
def candidate12Delta488InitialBlock022 : Fin 32 → (Fin 4 → ℤ) :=
  ![![27, -1, 0, 0], ![26, 0, -1, 0], ![18, -19, -1, 0], ![19, 8, -2, 0],
    ![-2, 19, -1, 0], ![13, -20, 0, 0], ![28, -7, -1, 0], ![21, -18, 0, 0],
    ![26, -3, -3, 0], ![25, 2, -1, 0], ![26, -1, -2, 0], ![24, -16, -1, 0],
    ![27, -13, 0, 0], ![21, 7, -1, 0], ![28, -3, 0, 0], ![22, 6, -1, 0], ![28, -5, -1, 0],
    ![23, 3, -3, 0], ![19, -19, 0, 0], ![15, 12, -1, 0], ![22, 0, -6, 0],
    ![15, -20, 0, 0], ![27, -3, -2, 0], ![15, -20, -2, 0], ![10, 15, -1, 0],
    ![27, 0, 0, 0], ![22, -17, -3, 0], ![28, -4, -1, 0], ![24, 3, -2, 0],
    ![27, -1, -1, 0], ![26, 1, -1, 0], ![24, 4, -1, 0]]

theorem candidate12Delta488InitialBlock022_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 22
        candidate12Delta488InitialBlock022 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 023 entry in the finite verification table. -/
def candidate12Delta488InitialBlock023 : Fin 32 → (Fin 4 → ℤ) :=
  ![![28, -2, 0, 0], ![29, -8, 0, 0], ![28, -11, -1, 0], ![29, -6, 0, 0], ![26, 0, -2, 0],
    ![21, -12, -8, 0], ![29, -9, 0, 0], ![27, -14, 0, 0], ![0, 19, -1, 0],
    ![27, -2, -2, 0], ![29, -5, 0, 0], ![-7, 20, -2, 0], ![21, 5, -4, 0],
    ![17, -20, 0, 0], ![26, -15, -1, 0], ![29, -10, 0, 0], ![28, -5, -2, 0],
    ![15, -20, -4, 0], ![21, 7, -2, 0], ![28, -12, -1, 0], ![24, -17, -1, 0],
    ![29, -4, 0, 0], ![28, -1, 0, 0], ![27, 0, -1, 0], ![28, -6, -2, -1],
    ![29, -7, -1, 0], ![23, 5, -2, 0], ![23, -18, 0, 0], ![29, -11, 0, 0],
    ![28, -2, -1, 0], ![10, -21, -3, 0], ![26, 2, -1, 0]]

theorem candidate12Delta488InitialBlock023_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 23
        candidate12Delta488InitialBlock023 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 024 entry in the finite verification table. -/
def candidate12Delta488InitialBlock024 : Fin 32 → (Fin 4 → ℤ) :=
  ![![22, 7, -1, 0], ![21, 8, -1, 0], ![26, 1, -2, 0], ![23, 6, -1, 0], ![29, -3, 0, 0],
    ![29, -5, -1, 0], ![27, -15, 0, 0], ![28, -8, -3, 0], ![28, -13, -1, 0],
    ![24, -6, -7, 0], ![25, -17, 0, 0], ![13, 13, -2, -1], ![14, -21, -1, 0],
    ![29, -12, 0, 0], ![14, 13, -2, 0], ![19, 10, -1, 0], ![28, 0, 0, 0],
    ![29, -4, -1, 0], ![-10, 21, -1, 0], ![11, 12, -6, 0], ![30, -7, 0, 0],
    ![27, 1, -1, 0], ![28, -5, -3, 0], ![29, -2, 0, 0], ![30, -6, 0, 0], ![27, -4, -4, 0],
    ![22, -19, -1, 0], ![27, 0, -2, 0], ![18, 11, -1, 0], ![29, -6, -2, 0],
    ![4, -5, -16, 0], ![9, 16, -2, 0]]

theorem candidate12Delta488InitialBlock024_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 24
        candidate12Delta488InitialBlock024 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 025 entry in the finite verification table. -/
def candidate12Delta488InitialBlock025 : Fin 32 → (Fin 4 → ℤ) :=
  ![![30, -5, 0, 0], ![29, -3, -1, 0], ![29, -13, 0, 0], ![20, -20, -1, 0],
    ![26, 3, -1, 0], ![23, 5, -3, 0], ![8, 17, -1, 0], ![21, 8, -2, 0], ![25, -3, -6, 0],
    ![27, -16, 0, 0], ![-6, 21, -1, 0], ![28, -12, -3, 0], ![30, -4, 0, 0],
    ![30, -8, -1, 0], ![29, -1, 0, 0], ![28, 0, -1, 0], ![30, -9, -1, 0],
    ![-1, 6, -15, 0], ![17, -21, -2, 0], ![30, -6, -1, 0], ![28, -3, -3, 0],
    ![21, -20, 0, 0], ![24, 3, -4, 0], ![25, -18, 0, 0], ![26, -17, -1, 0],
    ![24, 6, -1, 0], ![27, 1, -2, 0], ![29, -14, 0, 0], ![30, -3, 0, 0], ![25, 3, -3, 0],
    ![28, -15, -1, 0], ![-1, 20, -2, 0]]

theorem candidate12Delta488InitialBlock025_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 25
        candidate12Delta488InitialBlock025 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 026 entry in the finite verification table. -/
def candidate12Delta488InitialBlock026 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-10, 21, -3, 0], ![25, 5, -1, 0], ![30, -11, -1, 0], ![21, -20, -2, 0],
    ![29, -3, -2, 0], ![11, -22, -2, 0], ![12, 13, -5, 0], ![11, 16, -1, 0],
    ![4, 19, -1, 0], ![29, 0, 0, 0], ![31, -7, 0, 0], ![27, -16, -2, 0], ![31, -9, 0, 0],
    ![29, -1, -1, 0], ![28, 1, -1, 0], ![31, -6, 0, 0], ![30, -2, 0, 0],
    ![30, -12, -1, 0], ![24, -19, -1, 0], ![31, -10, 0, 0], ![28, 0, -2, 0],
    ![23, 6, -3, 0], ![2, 19, -3, 0], ![16, -20, -7, 0], ![31, -5, 0, 0],
    ![29, -2, -2, 0], ![30, -3, -1, 0], ![15, 14, -1, 0], ![23, 7, -2, 0],
    ![27, 3, -1, 0], ![31, -11, 0, 0], ![15, -22, 0, 0]]

theorem candidate12Delta488InitialBlock026_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 26
        candidate12Delta488InitialBlock026 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 027 entry in the finite verification table. -/
def candidate12Delta488InitialBlock027 : Fin 32 → (Fin 4 → ℤ) :=
  ![![20, -21, -1, 0], ![19, 10, -3, 0], ![-2, 21, -1, 0], ![31, -8, -1, 0],
    ![30, -13, -1, 0], ![31, -4, 0, 0], ![29, -9, -4, 0], ![25, 4, -3, 0],
    ![30, -1, 0, 0], ![29, 0, -1, 0], ![26, 3, -2, -1], ![31, -6, -1, 0], ![24, 7, -1, 0],
    ![31, -12, 0, 0], ![22, 9, -1, 0], ![30, -2, -1, 0], ![27, -17, -2, 0],
    ![28, 2, -1, 0], ![21, -21, 0, 0], ![17, -22, 0, 0], ![28, 1, -2, 0],
    ![31, -5, -1, 0], ![31, -3, 0, 0], ![23, -20, -2, 0], ![14, 15, -1, 0],
    ![29, -16, 0, 0], ![26, 5, -1, 0], ![27, -18, 0, 0], ![-4, 21, -3, 0],
    ![25, 2, -5, 0], ![30, -3, -2, 0], ![18, -22, -1, 0]]

theorem candidate12Delta488InitialBlock027_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 27
        candidate12Delta488InitialBlock027 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 028 entry in the finite verification table. -/
def candidate12Delta488InitialBlock028 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -8, 0, 0], ![15, 14, -2, 0], ![32, -7, 0, 0], ![31, -4, -1, 0], ![30, 0, 0, 0],
    ![21, 8, -4, 0], ![31, -7, -2, 0], ![27, 4, -1, 0], ![32, -6, 0, 0], ![29, 1, -1, 0],
    ![0, 21, -1, 0], ![31, -2, 0, 0], ![22, -21, -1, 0], ![31, -6, -2, 0],
    ![4, 19, -3, 0], ![19, -22, 0, 0], ![20, 10, -2, -1], ![3, 16, -8, 0],
    ![32, -5, 0, 0], ![23, 8, -2, 0], ![30, -2, -2, 0], ![31, -3, -1, 0],
    ![30, -15, -1, 0], ![31, -14, 0, 0], ![28, 3, -1, 0], ![13, 16, -1, 0],
    ![21, -1, -10, 0], ![32, -8, -1, 0], ![32, -9, -1, 0], ![25, -20, 0, 0],
    ![29, -17, 0, 0], ![31, -12, -2, 0]]

theorem candidate12Delta488InitialBlock028_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 28
        candidate12Delta488InitialBlock028 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 029 entry in the finite verification table. -/
def candidate12Delta488InitialBlock029 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -4, 0, 0], ![32, -10, -1, 0], ![18, 13, -1, 0], ![24, 8, -1, 0],
    ![31, -1, 0, 0], ![30, 0, -1, 0], ![6, 19, -2, 0], ![31, -4, -2, 0], ![20, 11, -2, 0],
    ![31, -8, -3, 0], ![27, -19, 0, 0], ![31, -2, -1, 0], ![-12, 23, -1, 0],
    ![29, 2, -1, 0], ![16, -23, -1, 0], ![27, 4, -2, 0], ![32, -5, -1, 0],
    ![27, 3, -3, 0], ![32, -3, 0, 0], ![21, -22, 0, 0], ![30, -5, -4, 0], ![27, 5, -1, 0],
    ![29, 2, 0, -1], ![32, -12, -1, 0], ![26, -19, -3, 0], ![33, -8, 0, 0],
    ![33, -9, 0, 0], ![29, 0, -3, 0], ![33, -7, 0, 0], ![9, 18, -2, 0], ![12, 17, -1, 0],
    ![33, -10, 0, 0]]

theorem candidate12Delta488InitialBlock029_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 29
        candidate12Delta488InitialBlock029 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 030 entry in the finite verification table. -/
def candidate12Delta488InitialBlock030 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -21, -1, 0], ![31, 0, 0, 0], ![29, -17, -2, 0], ![33, -6, 0, 0],
    ![22, 9, -3, 0], ![31, -1, -1, 0], ![30, 1, -1, 0], ![29, -18, 0, 0], ![32, -2, 0, 0],
    ![30, -9, -5, -1], ![18, 13, -2, 0], ![22, -22, -1, 0], ![30, 0, -2, 0],
    ![27, 1, -5, 0], ![33, -5, 0, 0], ![27, -18, -4, 0], ![-6, 23, -1, 0],
    ![31, -16, 0, 0], ![32, -3, -1, 0], ![23, 0, -9, 0], ![16, 15, -1, 0],
    ![33, -12, 0, 0], ![25, -21, 0, 0], ![31, -10, -4, 0], ![30, -17, -1, 0],
    ![33, -7, -1, 0], ![28, -19, -1, 0], ![5, 20, -2, 0], ![32, -6, -2, -1],
    ![33, -4, 0, 0], ![24, 9, -1, 0], ![23, -22, 0, 0]]

theorem candidate12Delta488InitialBlock030_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 30
        candidate12Delta488InitialBlock030 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 031 entry in the finite verification table. -/
def candidate12Delta488InitialBlock031 : Fin 32 → (Fin 4 → ℤ) :=
  ![![26, 7, -1, 0], ![33, -6, -1, 0], ![32, -1, 0, 0], ![31, 0, -1, 0], ![32, -4, -2, 0],
    ![31, -3, -3, 0], ![33, -13, 0, 0], ![27, 6, -1, 0], ![32, -7, -3, 0],
    ![32, -2, -1, 0], ![25, -21, -2, 0], ![30, 2, -1, 0], ![22, 11, -1, 0],
    ![33, -5, -1, 0], ![30, 1, -2, 0], ![26, 5, -3, -1], ![33, -3, 0, 0],
    ![13, -24, 0, 0], ![28, 5, -1, 0], ![15, 16, -1, 0], ![34, -8, 0, 0], ![23, 8, -4, 0],
    ![32, -15, -1, 0], ![33, -8, -2, 0], ![34, -7, 0, 0], ![15, -24, 0, 0],
    ![27, -19, -4, 0], ![33, -14, 0, 0], ![26, -21, -1, 0], ![33, -4, -1, 0],
    ![29, 3, -2, 0], ![30, -18, -1, 0]]

theorem candidate12Delta488InitialBlock031_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 31
        candidate12Delta488InitialBlock031 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 032 entry in the finite verification table. -/
def candidate12Delta488InitialBlock032 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, 0, 0, 0], ![29, 4, -1, 0], ![30, -9, -6, 0], ![29, 2, -3, 0], ![32, -1, -1, 0],
    ![31, 1, -1, 0], ![32, -13, -3, 0], ![33, -2, 0, 0], ![24, 9, -2, 0],
    ![17, -24, 0, 0], ![20, 13, -1, 0], ![28, -20, -1, 0], ![34, -5, 0, 0],
    ![23, 10, -2, 0], ![22, -23, -1, 0], ![32, -4, -3, 0], ![34, -9, -1, 0],
    ![33, -3, -1, 0], ![33, -5, -2, 0], ![25, -22, 0, 0], ![33, -15, 0, 0],
    ![26, -4, -9, 0], ![34, -7, -1, 0], ![-11, 24, -2, 0], ![29, -15, -6, 0],
    ![26, 8, -1, 0], ![34, -11, -1, 0], ![31, -18, 0, 0], ![34, -4, 0, 0],
    ![27, 7, -1, 0], ![26, -21, -3, 0], ![34, -6, -1, 0]]

theorem candidate12Delta488InitialBlock032_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 32
        candidate12Delta488InitialBlock032 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 033 entry in the finite verification table. -/
def candidate12Delta488InitialBlock033 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -6, -4, 0], ![19, -24, 0, 0], ![33, -1, 0, 0], ![32, 0, -1, 0],
    ![32, -3, -3, 0], ![29, -20, 0, 0], ![0, 21, -5, 0], ![30, -2, -5, 0],
    ![22, 10, -3, -1], ![33, -2, -1, 0], ![30, -19, -1, 0], ![31, 2, -1, 0],
    ![34, -5, -1, 0], ![33, -14, -2, 0], ![31, 1, -2, 0], ![20, -24, -1, 0],
    ![34, -3, 0, 0], ![35, -8, 0, 0], ![6, 21, -1, 0], ![35, -10, 0, 0],
    ![34, -13, -1, 0], ![25, 6, -5, 0], ![35, -7, 0, 0], ![26, -22, -1, 0],
    ![18, 15, -1, 0], ![31, 0, -3, 0], ![35, -11, 0, 0], ![0, 0, -19, 0],
    ![12, -25, -1, 0], ![34, -4, -1, 0], ![24, -23, -1, 0], ![35, -6, 0, 0]]

theorem candidate12Delta488InitialBlock033_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 33
        candidate12Delta488InitialBlock033 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 034 entry in the finite verification table. -/
def candidate12Delta488InitialBlock034 : Fin 32 → (Fin 4 → ℤ) :=
  ![![28, -21, -1, 0], ![33, 0, 0, 0], ![14, -25, -3, 0], ![29, -20, -2, 0],
    ![34, -6, -2, 0], ![35, -12, 0, 0], ![31, -19, 0, 0], ![34, -14, -1, 0],
    ![34, -2, 0, 0], ![19, 14, -2, 0], ![33, -9, -4, 0], ![32, -16, -3, 0],
    ![35, -5, 0, 0], ![35, -9, -1, 0], ![21, 7, -8, 0], ![27, -22, 0, 0], ![28, 6, -2, 0],
    ![33, -2, -2, 0], ![33, -17, 0, 0], ![-5, 24, -2, 0], ![35, -13, 0, 0],
    ![31, 3, -1, 0], ![26, 9, -1, 0], ![27, 8, -1, 0], ![30, -19, -3, 0],
    ![25, 10, -1, 0], ![29, -21, 0, 0], ![29, 4, -3, 0], ![28, 7, -1, 0], ![35, -4, 0, 0],
    ![34, -15, -1, 0], ![35, -6, -1, 0]]

theorem candidate12Delta488InitialBlock034_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 34
        candidate12Delta488InitialBlock034 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 035 entry in the finite verification table. -/
def candidate12Delta488InitialBlock035 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, 11, -1, 0], ![31, -5, -6, -1], ![18, 15, -2, 0], ![29, 0, -6, 0],
    ![34, -1, 0, 0], ![33, 0, -1, 0], ![28, -21, -3, 0], ![35, -14, 0, 0],
    ![12, 19, -1, 0], ![23, -24, 0, 0], ![31, -19, -2, 0], ![34, -2, -1, 0],
    ![30, 4, -2, 0], ![32, 2, -1, 0], ![36, -9, 0, 0], ![34, -6, -3, 0], ![36, -8, 0, 0],
    ![35, -10, -2, 0], ![35, -3, 0, 0], ![35, -8, -2, 0], ![24, 10, -2, -1],
    ![31, -20, 0, 0], ![36, -7, 0, 0], ![33, -18, 0, 0], ![30, 2, -4, 0],
    ![34, -16, -1, 0], ![22, 13, -1, 0], ![32, 0, -3, 0], ![20, -25, -1, 0],
    ![15, 16, -4, 0], ![35, -15, 0, 0], ![35, -4, -1, 0]]

theorem candidate12Delta488InitialBlock035_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 35
        candidate12Delta488InitialBlock035 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 036 entry in the finite verification table. -/
def candidate12Delta488InitialBlock036 : Fin 32 → (Fin 4 → ℤ) :=
  ![![36, -6, 0, 0], ![28, 6, -3, 0], ![32, -19, -1, 0], ![31, 4, -1, 0], ![34, 0, 0, 0],
    ![35, -6, -2, 0], ![-6, 25, -1, 0], ![34, -14, -3, 0], ![34, -1, -1, 0],
    ![33, 1, -1, 0], ![20, -25, -3, 0], ![35, -2, 0, 0], ![36, -9, -1, 0],
    ![36, -10, -1, 0], ![36, -5, 0, 0], ![36, -8, -1, 0], ![12, 19, -2, 0],
    ![29, 6, -2, 0], ![36, -11, -1, 0], ![29, -22, 0, 0], ![34, -2, -2, 0],
    ![35, -3, -1, 0], ![36, -7, -1, 0], ![28, 8, -1, 0], ![32, 3, -1, 0],
    ![35, -16, 0, 0], ![20, 13, -4, 0], ![36, -12, -1, 0], ![34, -15, -3, 0],
    ![29, 7, -1, 0], ![30, 5, -2, 0], ![13, -26, 0, 0]]

theorem candidate12Delta488InitialBlock036_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 36
        candidate12Delta488InitialBlock036 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 037 entry in the finite verification table. -/
def candidate12Delta488InitialBlock037 : Fin 32 → (Fin 4 → ℤ) :=
  ![![36, -4, 0, 0], ![36, -6, -1, 0], ![27, -23, -2, 0], ![15, -26, 0, 0],
    ![20, 15, -1, 0], ![35, -7, -3, 0], ![-4, 25, -1, 0], ![30, 6, -1, 0],
    ![35, -1, 0, 0], ![34, 0, -1, 0], ![29, -21, -4, 0], ![-11, 24, -6, 0],
    ![4, 23, -1, 0], ![29, -22, -2, 0], ![37, -9, 0, 0], ![37, -10, 0, 0],
    ![36, -5, -1, 0], ![37, -8, 0, 0], ![34, -1, -2, 0], ![7, 22, -1, 0],
    ![37, -11, 0, 0], ![31, 5, -1, 0], ![36, -3, 0, 0], ![25, 10, -3, 0], ![37, -7, 0, 0],
    ![36, -14, -1, 0], ![28, 7, -3, 0], ![34, -18, -1, 0], ![36, -7, -2, 0],
    ![37, -12, 0, 0], ![35, -3, -2, 0], ![19, 16, -1, 0]]

theorem candidate12Delta488InitialBlock037_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 37
        candidate12Delta488InitialBlock037 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 038 entry in the finite verification table. -/
def candidate12Delta488InitialBlock038 : Fin 32 → (Fin 4 → ℤ) :=
  ![![22, 1, -12, 0], ![19, -26, -2, 0], ![27, 9, -2, 0], ![37, -6, 0, 0],
    ![14, 19, -1, 0], ![15, 18, -2, 0], ![30, -1, -7, 0], ![32, 4, -1, 0],
    ![36, -6, -2, 0], ![35, 0, 0, 0], ![37, -13, 0, 0], ![35, -16, -2, 0],
    ![24, -25, -1, 0], ![33, -20, 0, 0], ![34, 1, -1, 0], ![23, -24, -6, 0],
    ![36, -2, 0, 0], ![27, -24, 0, 0], ![37, -5, 0, 0], ![35, -2, -1, -1],
    ![34, 0, -2, 0], ![35, -4, -3, 0], ![28, 9, -1, 0], ![27, 10, -1, 0],
    ![36, -5, -2, 0], ![37, -7, -1, 0], ![36, -3, -1, 0], ![37, -14, 0, 0],
    ![26, 11, -1, 0], ![33, 3, -1, 0], ![18, 17, -1, 0], ![31, -22, 0, 0]]

theorem candidate12Delta488InitialBlock038_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 38
        candidate12Delta488InitialBlock038 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 039 entry in the finite verification table. -/
def candidate12Delta488InitialBlock039 : Fin 32 → (Fin 4 → ℤ) :=
  ![![30, 7, -1, 0], ![21, -26, -2, 0], ![25, -25, 0, 0], ![27, -24, -2, 0],
    ![-16, 23, -9, 0], ![37, -4, 0, 0], ![6, 21, -5, 0], ![36, -16, -1, 0],
    ![35, -17, -2, 0], ![26, 8, -5, 0], ![-2, 21, -9, 0], ![31, 6, -1, 0],
    ![36, -4, -2, 0], ![35, -3, -3, 0], ![36, -1, 0, 0], ![35, 0, -1, 0], ![38, -9, 0, 0],
    ![13, 20, -1, 0], ![24, 13, -1, 0], ![33, -20, -2, 0], ![38, -8, 0, 0],
    ![36, -2, -1, 0], ![32, 3, -3, 0], ![34, 2, -1, 0], ![35, -1, -2, 0],
    ![25, 11, -2, -1], ![32, 5, -1, 0], ![37, -12, -2, 0], ![37, -3, 0, 0],
    ![31, -22, -2, 0], ![33, -21, 0, 0], ![22, -26, -3, 0]]

theorem candidate12Delta488InitialBlock039_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 39
        candidate12Delta488InitialBlock039 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 040 entry in the finite verification table. -/
def candidate12Delta488InitialBlock040 : Fin 32 → (Fin 4 → ℤ) :=
  ![![26, -25, -1, 0], ![17, 18, -1, 0], ![35, -19, 0, 0], ![23, -26, 0, 0],
    ![36, -17, -1, 0], ![27, 10, -2, 0], ![37, -13, -2, 0], ![29, 8, -2, 0],
    ![38, -6, 0, 0], ![37, -16, 0, 0], ![18, -27, -1, 0], ![25, -24, -6, 0],
    ![-14, 27, -1, 0], ![33, 4, -1, 0], ![30, 7, -2, 0], ![38, -10, -1, 0],
    ![36, 0, 0, 0], ![29, -24, 0, 0], ![38, -11, -1, 0], ![25, 12, -2, 0],
    ![36, -1, -1, 0], ![35, 1, -1, 0], ![6, 23, -2, 0], ![37, -2, 0, 0], ![38, -5, 0, 0],
    ![29, 9, -1, 0], ![31, -23, 0, 0], ![35, 0, -2, 0], ![-10, 27, -1, 0],
    ![30, 8, -1, 0], ![38, -7, -1, 0], ![11, 19, -5, -1]]

theorem candidate12Delta488InitialBlock040_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 40
        candidate12Delta488InitialBlock040 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 041 entry in the finite verification table. -/
def candidate12Delta488InitialBlock041 : Fin 32 → (Fin 4 → ℤ) :=
  ![![36, -2, -2, 0], ![37, -3, -1, 0], ![12, 21, -1, 0], ![37, -8, -3, 0],
    ![34, 3, -1, 0], ![31, 7, -1, 0], ![37, -17, 0, 0], ![29, -24, -2, 0],
    ![16, 19, -1, 0], ![9, 22, -2, 0], ![4, 23, -4, 0], ![38, -6, -1, 0], ![38, -4, 0, 0],
    ![35, -20, 0, 0], ![35, -19, -2, 0], ![25, -26, 0, 0], ![-8, 27, -1, 0],
    ![32, 6, -1, 0], ![28, 9, -2, -1], ![39, -10, 0, 0], ![39, -9, 0, 0],
    ![35, -10, -6, 0], ![37, -1, 0, 0], ![36, 0, -1, 0], ![28, 9, -3, 0], ![39, -8, 0, 0],
    ![36, -5, -4, 0], ![33, 4, -2, 0], ![38, -5, -1, 0], ![39, -12, 0, 0],
    ![26, 11, -3, 0], ![35, 2, -1, 0]]

theorem candidate12Delta488InitialBlock041_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 41
        candidate12Delta488InitialBlock041 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 042 entry in the finite verification table. -/
def candidate12Delta488InitialBlock042 : Fin 32 → (Fin 4 → ℤ) :=
  ![![36, -1, -2, 0], ![33, 5, -1, 0], ![39, -7, 0, 0], ![35, -4, -5, 0], ![38, -3, 0, 0],
    ![35, -1, -3, -1], ![38, -15, -1, 0], ![37, -18, 0, 0], ![39, -13, 0, 0],
    ![13, -26, -10, 0], ![36, -19, -1, 0], ![26, -26, -1, 0], ![-6, 27, -1, 0],
    ![35, 0, -3, 0], ![20, 17, -1, 0], ![39, -6, 0, 0], ![22, -27, -3, 0],
    ![38, -4, -1, 0], ![34, 3, -2, 0], ![39, -10, -1, 0], ![38, -6, -2, 0],
    ![34, 4, -1, 0], ![29, -25, 0, 0], ![39, -14, 0, 0], ![20, 16, -2, -1],
    ![37, 0, 0, 0], ![37, -17, -2, 0], ![39, -8, -1, 0], ![35, -21, 0, 0],
    ![15, -28, 0, 0], ![36, 1, -1, 0], ![21, 16, -2, 0]]

theorem candidate12Delta488InitialBlock042_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 42
        candidate12Delta488InitialBlock042 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 043 entry in the finite verification table. -/
def candidate12Delta488InitialBlock043 : Fin 32 → (Fin 4 → ℤ) :=
  ![![38, -2, 0, 0], ![36, -18, -3, 0], ![38, -9, -3, 0], ![27, -26, 0, 0],
    ![36, 0, -2, 0], ![17, -28, 0, 0], ![38, -5, -2, 0], ![27, 12, -1, 0],
    ![31, 3, -6, 0], ![37, -2, -2, 0], ![39, -15, 0, 0], ![11, -28, -6, 0],
    ![37, -19, 0, 0], ![35, 3, -1, 0], ![38, -13, -3, 0], ![19, 18, -1, 0],
    ![-4, 27, -1, 0], ![27, -26, -2, 0], ![26, 13, -1, 0], ![39, -6, -1, 0],
    ![38, -7, -3, 0], ![39, -4, 0, 0], ![4, 25, -1, 0], ![35, -16, -6, 0],
    ![40, -10, 0, 0], ![33, 6, -1, 0], ![40, -9, 0, 0], ![7, 24, -1, 0], ![38, -4, -2, 0],
    ![37, -3, -3, 0], ![26, -23, -9, 0], ![39, -12, -2, 0]]

theorem candidate12Delta488InitialBlock043_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 43
        candidate12Delta488InitialBlock043 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 044 entry in the finite verification table. -/
def candidate12Delta488InitialBlock044 : Fin 32 → (Fin 4 → ℤ) :=
  ![![38, -1, 0, 0], ![39, -16, 0, 0], ![14, 21, -1, 0], ![39, -8, -2, 0],
    ![34, 4, -2, 0], ![39, -5, -1, 0], ![34, 3, -3, 0], ![38, -2, -1, 0],
    ![39, -13, -2, 0], ![36, 2, -1, 0], ![40, -7, 0, 0], ![32, -24, -1, 0],
    ![36, 1, -2, 0], ![21, -28, 0, 0], ![39, -3, 0, 0], ![35, -22, 0, 0],
    ![10, 23, -1, 0], ![39, -9, -2, -1], ![8, 23, -3, 0], ![31, 8, -2, 0],
    ![24, 15, -1, 0], ![37, -20, 0, 0], ![38, -3, -2, 0], ![38, -18, -1, 0],
    ![40, -6, 0, 0], ![40, -10, -1, 0], ![40, -11, -1, 0], ![39, -4, -1, 0],
    ![39, -17, 0, 0], ![39, -6, -2, 0], ![35, -3, -6, 0], ![29, -26, 0, 0]]

theorem candidate12Delta488InitialBlock044_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 44
        candidate12Delta488InitialBlock044 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 045 entry in the finite verification table. -/
def candidate12Delta488InitialBlock045 : Fin 32 → (Fin 4 → ℤ) :=
  ![![36, -21, -1, 0], ![35, 2, -3, 0], ![26, 13, -2, 0], ![40, -8, -1, 0],
    ![38, 0, 0, 0], ![31, 9, -1, 0], ![34, -23, -1, 0], ![-9, 28, -2, 0],
    ![38, -1, -1, 0], ![33, -24, 0, 0], ![40, -5, 0, 0], ![39, -2, 0, 0], ![6, 23, -5, 0],
    ![23, -28, 0, 0], ![40, -7, -1, 0], ![37, 0, -2, 0], ![39, -5, -2, 0],
    ![25, 14, -2, 0], ![27, -27, 0, 0], ![32, -24, -3, 0], ![14, -29, -1, 0],
    ![39, -3, -1, 0], ![16, -29, -3, 0], ![-17, 26, -8, 0], ![36, 3, -1, 0],
    ![34, 4, -3, 0], ![38, -19, -1, 0], ![39, -18, 0, 0], ![30, 8, -4, 0],
    ![40, -6, -1, 0], ![6, 25, -1, 0], ![41, -10, 0, 0]]

theorem candidate12Delta488InitialBlock045_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 45
        candidate12Delta488InitialBlock045 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 046 entry in the finite verification table. -/
def candidate12Delta488InitialBlock046 : Fin 32 → (Fin 4 → ℤ) :=
  ![![40, -4, 0, 0], ![-15, 28, -4, 0], ![41, -9, 0, 0], ![34, 6, -1, 0],
    ![18, -29, -1, 0], ![41, -12, 0, 0], ![35, -23, 0, 0], ![30, -26, -1, 0],
    ![38, -3, -3, 0], ![41, -8, 0, 0], ![32, 7, -2, -1], ![37, -8, -6, 0],
    ![39, -1, 0, 0], ![38, 0, -1, 0], ![41, -13, 0, 0], ![35, 4, -2, 0], ![40, -5, -1, 0],
    ![36, -22, -1, 0], ![28, -27, -1, 0], ![39, -2, -1, 0], ![41, -7, 0, 0],
    ![25, -28, 0, 0], ![38, -1, -2, 0], ![38, -18, -3, 0], ![20, -29, -1, 0],
    ![39, -12, -4, 0], ![40, -3, 0, 0], ![41, -14, 0, 0], ![32, 8, -2, 0],
    ![29, 11, -1, -1], ![39, -19, 0, 0], ![33, 6, -3, 0]]

theorem candidate12Delta488InitialBlock046_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 46
        candidate12Delta488InitialBlock046 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 047 entry in the finite verification table. -/
def candidate12Delta488InitialBlock047 : Fin 32 → (Fin 4 → ℤ) :=
  ![![14, 21, -3, 0], ![41, -10, -1, 0], ![39, -3, -2, 0], ![41, -6, 0, 0],
    ![38, -4, -4, 0], ![41, -9, -1, 0], ![33, 7, -2, 0], ![40, -4, -1, 0],
    ![36, 3, -2, 0], ![15, 20, -4, 0], ![33, -25, 0, 0], ![36, 4, -1, 0],
    ![41, -15, 0, 0], ![41, -8, -1, 0], ![32, 9, -1, 0], ![40, -12, -3, 0],
    ![34, 5, -3, 0], ![39, 0, 0, 0], ![40, -9, -3, 0], ![37, -22, 0, 0],
    ![40, -17, -1, 0], ![39, -1, -1, 0], ![41, -5, 0, 0], ![9, 24, -2, 0],
    ![40, -2, 0, 0], ![41, -7, -1, 0], ![28, 13, -1, 0], ![40, -8, -3, 0],
    ![38, 0, -2, 0], ![33, -24, -4, 0], ![22, -29, -3, 0], ![29, 10, -4, 0]]

theorem candidate12Delta488InitialBlock047_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 47
        candidate12Delta488InitialBlock047 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 048 entry in the finite verification table. -/
def candidate12Delta488InitialBlock048 : Fin 32 → (Fin 4 → ℤ) :=
  ![![34, 7, -1, 0], ![41, -16, 0, 0], ![40, -3, -1, 0], ![39, -6, -4, 0],
    ![-16, 29, -3, 0], ![39, -20, 0, 0], ![36, -23, -1, 0], ![27, 14, -1, 0],
    ![42, -10, 0, 0], ![41, -6, -1, 0], ![38, -1, -3, 0], ![41, -12, -2, 0],
    ![42, -9, 0, 0], ![41, -4, 0, 0], ![8, 25, -1, 0], ![35, 6, -1, 0], ![40, -15, -3, 0],
    ![40, -18, -1, 0], ![30, -27, -1, 0], ![-3, 28, -2, 0], ![42, -8, 0, 0],
    ![21, 18, -2, 0], ![10, -3, -21, 0], ![41, -8, -2, 0], ![26, 15, -1, 0],
    ![40, -6, -3, 0], ![40, -1, 0, 0], ![39, 0, -1, 0], ![36, 4, -2, 0], ![41, -5, -1, 0],
    ![30, 11, -2, 0], ![17, 20, -3, 0]]

theorem candidate12Delta488InitialBlock048_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 48
        candidate12Delta488InitialBlock048 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 049 entry in the finite verification table. -/
def candidate12Delta488InitialBlock049 : Fin 32 → (Fin 4 → ℤ) :=
  ![![42, -7, 0, 0], ![40, -2, -1, 0], ![36, 5, -1, 0], ![38, 2, -1, 0], ![39, -1, -2, 0],
    ![23, 14, -6, 0], ![38, 1, -2, 0], ![15, -30, 0, 0], ![41, -3, 0, 0],
    ![35, -1, -7, 0], ![42, -11, -1, 0], ![17, -30, 0, 0], ![41, -15, -2, 0],
    ![42, -12, -1, 0], ![31, -27, 0, 0], ![33, -26, 0, 0], ![42, -6, 0, 0],
    ![38, 0, -3, 0], ![40, -19, -1, 0], ![15, 16, -10, 0], ![42, -13, -1, 0],
    ![41, -4, -1, 0], ![37, 3, -2, 0], ![41, -18, 0, 0], ![20, 19, -2, 0],
    ![37, 4, -1, 0], ![40, -17, -3, 0], ![38, -22, -1, 0], ![22, 18, 0, -1],
    ![29, -28, 0, 0], ![40, -7, -4, 0], ![42, -14, -1, 0]]

theorem candidate12Delta488InitialBlock049_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 49
        candidate12Delta488InitialBlock049 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 050 entry in the finite verification table. -/
def candidate12Delta488InitialBlock050 : Fin 32 → (Fin 4 → ℤ) :=
  ![![40, 0, 0, 0], ![34, 8, -1, 0], ![31, -27, -2, 0], ![3, 26, -4, 0], ![42, -5, 0, 0],
    ![39, 1, -1, 0], ![42, -7, -1, 0], ![41, -2, 0, 0], ![37, 1, -4, 0], ![15, 22, -2, 0],
    ![-4, 29, -1, 0], ![21, -30, 0, 0], ![16, 21, -3, 0], ![35, 7, -1, 0],
    ![42, -15, -1, 0], ![-13, 2, -24, 0], ![14, 23, -1, 0], ![41, -3, -1, 0],
    ![43, -11, 0, 0], ![43, -10, 0, 0], ![38, 3, -1, 0], ![43, -12, 0, 0],
    ![41, -17, -2, 0], ![42, -6, -1, 0], ![43, -9, 0, 0], ![-13, 30, -2, 0],
    ![18, 21, -1, 0], ![29, 12, -3, 0], ![42, -4, 0, 0], ![36, 6, -1, 0], ![2, 27, -3, 0],
    ![39, -22, 0, 0]]

theorem candidate12Delta488InitialBlock050_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 50
        candidate12Delta488InitialBlock050 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 051 entry in the finite verification table. -/
def candidate12Delta488InitialBlock051 : Fin 32 → (Fin 4 → ℤ) :=
  ![![39, -21, -2, 0], ![43, -8, 0, 0], ![34, 7, -2, -1], ![23, 18, -1, 0],
    ![42, -8, -2, 0], ![23, -30, -2, 0], ![10, 25, -1, 0], ![43, -14, 0, 0],
    ![32, 10, -2, 0], ![-11, 30, -2, 0], ![41, -1, 0, 0], ![40, 0, -1, 0],
    ![42, -5, -1, 0], ![37, 3, -3, 0], ![43, -7, 0, 0], ![36, -24, -3, 0],
    ![18, 19, -5, 0], ![41, -2, -1, 0], ![42, -7, -2, 0], ![39, 2, -1, 0],
    ![40, -1, -2, 0], ![43, -11, -1, 0], ![43, -15, 0, 0], ![43, -10, -1, 0],
    ![42, -3, 0, 0], ![35, 6, -3, 0], ![-2, 29, -1, 0], ![33, -26, -4, 0],
    ![36, -25, -1, 0], ![41, -20, 0, 0], ![14, 23, -2, 0], ![43, -6, 0, 0]]

theorem candidate12Delta488InitialBlock051_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 51
        candidate12Delta488InitialBlock051 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 052 entry in the finite verification table. -/
def candidate12Delta488InitialBlock052 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, 11, -1, 0], ![33, 10, -1, 0], ![26, 15, -3, 0], ![35, -26, 0, 0],
    ![22, 19, -1, 0], ![42, -4, -1, 0], ![34, 9, -1, 0], ![43, -8, -1, 0],
    ![39, -22, -2, -1], ![43, -16, 0, 0], ![30, 13, -1, 0], ![25, -30, 0, 0],
    ![36, 5, -3, 0], ![39, -22, -2, 0], ![18, -31, -1, 0], ![35, 8, -1, 0],
    ![36, 6, -2, 0], ![41, 0, 0, 0], ![39, -23, 0, 0], ![42, -18, -1, 0], ![43, -5, 0, 0],
    ![41, -1, -1, 0], ![40, 1, -1, 0], ![41, -4, -3, 0], ![42, -2, 0, 0],
    ![29, 12, -4, 0], ![42, -5, -2, 0], ![41, -2, -1, -1], ![36, 7, -1, 0],
    ![33, 8, -4, 0], ![44, -11, 0, 0], ![26, -30, -1, 0]]

theorem candidate12Delta488InitialBlock052_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 52
        candidate12Delta488InitialBlock052 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 053 entry in the finite verification table. -/
def candidate12Delta488InitialBlock053 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, -10, 0, 0], ![41, -2, -2, 0], ![42, -3, -1, 0], ![37, 4, -3, 0],
    ![28, 15, -1, 0], ![39, 3, -1, 0], ![44, -9, 0, 0], ![43, -6, -1, 0],
    ![-14, 31, -1, 0], ![21, 20, -1, 0], ![34, -27, -1, 0], ![34, 6, -5, 0],
    ![40, -8, -6, 0], ![43, -4, 0, 0], ![40, -22, -1, -1], ![26, -30, -3, 0],
    ![44, -8, 0, 0], ![40, -18, -5, 0], ![42, -19, -1, 0], ![43, -8, -2, 0],
    ![30, -29, -1, 0], ![33, 10, -2, 0], ![22, -31, -1, 0], ![27, -30, 0, 0],
    ![42, -10, -4, 0], ![17, 22, -2, 0], ![34, 9, -2, 0], ![43, -18, 0, 0],
    ![42, -1, 0, 0], ![41, 0, -1, 0], ![44, -7, 0, 0], ![40, -4, -5, 0]]

theorem candidate12Delta488InitialBlock053_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 53
        candidate12Delta488InitialBlock053 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 054 entry in the finite verification table. -/
def candidate12Delta488InitialBlock054 : Fin 32 → (Fin 4 → ℤ) :=
  ![![18, 21, -3, 0], ![43, -9, -2, -1], ![38, 5, -1, 0], ![42, -2, -1, 0],
    ![10, 25, -3, 0], ![33, -28, 0, 0], ![12, 25, -1, 0], ![3, 28, -2, 0],
    ![44, -13, -1, 0], ![39, -24, 0, 0], ![43, -3, 0, 0], ![43, -16, -2, 0],
    ![44, -9, -1, 0], ![33, 11, -1, 0], ![26, 17, -1, 0], ![34, 10, -1, 0],
    ![44, -6, 0, 0], ![44, -14, -1, 0], ![20, 21, -1, 0], ![41, -22, 0, 0],
    ![30, 10, -6, 0], ![35, 9, -1, 0], ![24, -31, -1, 0], ![43, -4, -1, 0],
    ![39, 3, -2, 0], ![43, -9, -3, 0], ![43, -19, 0, 0], ![39, 4, -1, 0],
    ![42, -7, -4, 0], ![39, 2, -3, 0], ![44, -15, -1, 0], ![37, -26, 0, 0]]

theorem candidate12Delta488InitialBlock054_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 54
        candidate12Delta488InitialBlock054 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 055 entry in the finite verification table. -/
def candidate12Delta488InitialBlock055 : Fin 32 → (Fin 4 → ℤ) :=
  ![![38, -25, -1, 0], ![37, 6, -2, 0], ![-14, 31, -3, 0], ![7, 26, -4, 0],
    ![42, 0, 0, 0], ![43, -8, -3, 0], ![44, -5, 0, 0], ![31, 4, -10, 0], ![42, -1, -1, 0],
    ![41, 1, -1, 0], ![39, 1, -4, 0], ![43, -2, 0, 0], ![45, -11, 0, 0], ![45, -12, 0, 0],
    ![32, 11, -3, 0], ![45, -10, 0, 0], ![8, 27, -1, 0], ![31, 12, -3, 0],
    ![45, -13, 0, 0], ![15, 24, -1, 0], ![42, -2, -2, 0], ![43, -3, -1, 0],
    ![45, -9, 0, 0], ![42, -14, -5, 0], ![40, 3, -1, 0], ![44, -6, -1, 0],
    ![-4, 30, -1, -1], ![45, -14, 0, 0], ![42, -21, -1, 0], ![43, -20, 0, 0],
    ![26, -31, -1, 0], ![38, 6, -1, 0]]

theorem candidate12Delta488InitialBlock055_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 55
        candidate12Delta488InitialBlock055 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 056 entry in the finite verification table. -/
def candidate12Delta488InitialBlock056 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, -4, 0, 0], ![45, -8, 0, 0], ![36, -27, -1, 0], ![29, 14, -3, 0],
    ![41, -23, 0, 0], ![41, -22, -2, 0], ![35, 5, -6, 0], ![11, 26, -1, 0],
    ![45, -15, 0, 0], ![19, -32, 0, 0], ![35, 9, -2, 0], ![30, -30, -1, 0],
    ![26, -31, -3, 0], ![19, 0, -19, 0], ![36, 5, -5, 0], ![39, 4, -2, 0],
    ![43, -1, 0, 0], ![42, 0, -1, 0], ![28, 15, -3, 0], ![40, -24, -1, 0],
    ![44, -7, -2, 0], ![35, -28, 0, 0], ![33, -29, 0, 0], ![43, -2, -1, 0],
    ![40, -23, -3, 0], ![45, -16, 0, 0], ![42, -1, -2, 0], ![37, 6, -3, 0],
    ![34, 11, -1, 0], ![45, -9, -1, 0], ![44, -3, 0, 0], ![35, 10, -1, 0]]

theorem candidate12Delta488InitialBlock056_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 56
        candidate12Delta488InitialBlock056 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 057 entry in the finite verification table. -/
def candidate12Delta488InitialBlock057 : Fin 32 → (Fin 4 → ℤ) :=
  ![![40, -12, -8, 0], ![43, -5, -3, 0], ![32, 13, -1, 0], ![45, -6, 0, 0],
    ![43, -21, 0, 0], ![44, -14, -3, 0], ![36, 9, -1, 0], ![31, -30, 0, 0],
    ![44, -6, -2, 0], ![45, -8, -1, 0], ![33, -29, -2, 0], ![44, -4, -1, 0],
    ![40, 3, -2, 0], ![39, 1, -5, 0], ![45, -17, 0, 0], ![40, 4, -1, 0], ![18, 23, -1, 0],
    ![23, -32, 0, 0], ![24, 17, -5, 0], ![37, -27, -2, -1], ![-4, 31, -1, 0],
    ![11, 26, -2, 0], ![27, -31, -4, 0], ![43, -20, -2, 0], ![30, 15, -1, 0],
    ![43, 0, 0, 0], ![45, -5, 0, 0], ![7, 28, -1, 0], ![46, -11, 0, 0], ![43, -1, -1, 0],
    ![42, 1, -1, 0], ![34, 10, -3, 0]]

theorem candidate12Delta488InitialBlock057_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 57
        candidate12Delta488InitialBlock057 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 058 entry in the finite verification table. -/
def candidate12Delta488InitialBlock058 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, -2, 0, 0], ![45, -10, -2, 0], ![38, -19, -9, 0], ![39, -26, 0, 0],
    ![34, -29, -1, 0], ![45, -14, -2, 0], ![44, -16, -3, -1], ![45, -18, 0, 0],
    ![46, -9, 0, 0], ![29, 16, -1, 0], ![44, -3, -1, 0], ![36, -28, -1, 0],
    ![40, -25, -1, 0], ![41, 3, -1, 0], ![8, 27, -3, 0], ![43, -22, 0, 0],
    ![45, -15, -2, 0], ![25, -32, 0, 0], ![22, 21, -1, 0], ![39, 6, -1, 0],
    ![46, -8, 0, 0], ![45, -4, 0, 0], ![42, -23, -1, 0], ![45, -8, -2, 0],
    ![32, 13, -2, 0], ![15, 24, -3, 0], ![16, -33, -3, 0], ![44, -20, -1, 0],
    ![44, -4, -2, 0], ![43, -3, -3, 0], ![28, 17, -1, 0], ![45, -16, -2, 0]]

theorem candidate12Delta488InitialBlock058_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 58
        candidate12Delta488InitialBlock058 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 059 entry in the finite verification table. -/
def candidate12Delta488InitialBlock059 : Fin 32 → (Fin 4 → ℤ) :=
  ![![28, -29, -9, 0], ![46, -12, -1, 0], ![46, -11, -1, 0], ![3, 28, -5, 0],
    ![46, -7, 0, 0], ![45, -5, -1, 0], ![44, -1, 0, 0], ![43, 0, -1, 0],
    ![18, -33, -1, 0], ![39, -26, -2, 0], ![40, 5, -1, 0], ![33, -30, 0, 0],
    ![39, -25, -4, 0], ![37, -28, 0, 0], ![30, 15, -2, 0], ![42, 2, -1, 0],
    ![46, -9, -1, 0], ![36, 10, -1, 0], ![41, -25, 0, 0], ![45, -10, -3, 0],
    ![45, -3, 0, 0], ![-15, 32, -4, 0], ![46, -15, -1, 0], ![27, 18, -1, 0],
    ![46, -6, 0, 0], ![27, -32, 0, 0], ![10, 27, -2, 0], ![27, -32, -2, 0],
    ![44, -3, -2, 0], ![46, -8, -1, 0], ![43, -23, 0, 0], ![29, 16, -2, 0]]

theorem candidate12Delta488InitialBlock059_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 59
        candidate12Delta488InitialBlock059 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 060 entry in the finite verification table. -/
def candidate12Delta488InitialBlock060 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, -21, -1, 0], ![45, -4, -1, 0], ![31, -31, 0, 0], ![43, -6, -5, 0],
    ![44, -19, -3, 0], ![45, -20, 0, 0], ![39, -27, 0, 0], ![41, 2, -3, 0],
    ![22, -33, -1, 0], ![42, -24, -1, 0], ![6, 29, -1, 0], ![37, -28, -2, 0],
    ![46, -12, -2, 0], ![47, -12, 0, 0], ![47, -11, 0, 0], ![28, -32, -1, 0],
    ![44, 0, 0, 0], ![35, 10, -3, 0], ![-3, -1, -26, 0], ![47, -10, 0, 0],
    ![44, -1, -1, 0], ![43, 1, -1, 0], ![45, -5, -2, 0], ![45, -2, 0, 0],
    ![46, -17, -1, 0], ![23, 20, -3, 0], ![18, 23, -3, 0], ![43, 0, -2, 0],
    ![47, -9, 0, 0], ![13, 26, -2, 0], ![16, 25, -1, 0], ![40, 4, -3, 0]]

theorem candidate12Delta488InitialBlock060_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 60
        candidate12Delta488InitialBlock060 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 061 entry in the finite verification table. -/
def candidate12Delta488InitialBlock061 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, -2, -2, 0], ![45, -3, -1, 0], ![47, -15, 0, 0], ![46, -6, -1, 0],
    ![42, 3, -1, 0], ![3, 29, -3, -1], ![32, -31, -1, 0], ![45, -14, -4, 0],
    ![36, 10, -2, 0], ![47, -8, 0, 0], ![45, -21, 0, 0], ![45, -10, -4, 0],
    ![46, -4, 0, 0], ![27, 18, -2, 0], ![10, 27, -3, 0], ![41, -26, 0, 0],
    ![12, 27, -1, 0], ![47, -16, 0, 0], ![43, -23, -2, 0], ![47, -12, -1, 0],
    ![44, -3, -3, 0], ![47, -11, -1, 0], ![-10, 33, -1, 0], ![35, -30, 0, 0],
    ![44, -17, -5, 0], ![3, 30, -2, 0], ![47, -7, 0, 0], ![47, -10, -1, 0],
    ![46, -5, -1, 0], ![41, 3, -3, 0], ![45, -1, 0, 0], ![44, 0, -1, 0]]

theorem candidate12Delta488InitialBlock061_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 61
        candidate12Delta488InitialBlock061 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 062 entry in the finite verification table. -/
def candidate12Delta488InitialBlock062 : Fin 32 → (Fin 4 → ℤ) :=
  ![![36, 11, -1, 0], ![41, 5, -1, 0], ![34, 13, -1, 0], ![45, -20, -2, 0],
    ![47, -17, 0, 0], ![45, -2, -1, 0], ![44, -21, -3, 0], ![43, 2, -1, 0],
    ![26, -33, -1, 0], ![33, 14, -1, 0], ![46, -19, -1, 0], ![5, 29, -2, -1],
    ![46, -3, 0, 0], ![39, -28, 0, 0], ![38, 9, -1, 0], ![47, -6, 0, 0], ![16, 25, -2, 0],
    ![17, -34, -2, 0], ![46, -9, -3, 0], ![45, -22, 0, 0], ![32, 15, -1, 0],
    ![43, 0, -3, 0], ![44, -23, -1, 0], ![36, 8, -5, 0], ![45, -7, -4, 0],
    ![46, -4, -1, 0], ![24, 21, -1, 0], ![47, -18, 0, 0], ![40, 5, -3, 0],
    ![42, 4, -1, 0], ![14, 11, -18, 0], ![19, 24, -1, 0]]

theorem candidate12Delta488InitialBlock062_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 62
        candidate12Delta488InitialBlock062 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 063 entry in the finite verification table. -/
def candidate12Delta488InitialBlock063 : Fin 32 → (Fin 4 → ℤ) :=
  ![![48, -12, 0, 0], ![31, -32, 0, 0], ![48, -11, 0, 0], ![31, 16, -1, 0],
    ![43, -5, -6, 0], ![47, -7, -1, 0], ![45, -21, -2, 0], ![17, -34, 0, 0],
    ![47, -5, 0, 0], ![45, 0, 0, 0], ![46, -17, -3, 0], ![19, -34, 0, 0], ![40, 7, -1, 0],
    ![45, -1, -1, 0], ![44, 1, -1, 0], ![39, -28, -2, 0], ![46, -2, 0, 0],
    ![46, -17, -3, -1], ![48, -9, 0, 0], ![21, -34, -4, 0], ![38, -29, -1, 0],
    ![45, -9, -5, 0], ![47, -19, 0, 0], ![21, -34, 0, 0], ![41, 5, -2, 0],
    ![45, -2, -2, 0], ![46, -3, -1, 0], ![47, -6, -1, 0], ![40, -27, -3, 0],
    ![43, 3, -1, 0], ![-6, 33, -1, 0], ![46, -18, -3, 0]]

theorem candidate12Delta488InitialBlock063_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 63
        candidate12Delta488InitialBlock063 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 064 entry in the finite verification table. -/
def candidate12Delta488InitialBlock064 : Fin 32 → (Fin 4 → ℤ) :=
  ![![48, -8, 0, 0], ![41, 6, -1, 0], ![44, -1, -3, 0], ![23, 22, -1, 0],
    ![47, -10, -2, -1], ![47, -4, 0, 0], ![38, 9, -2, 0], ![48, -12, -1, 0],
    ![48, -13, -1, 0], ![5, 30, -2, 0], ![48, -11, -1, 0], ![37, -30, 0, 0],
    ![46, -21, -1, 0], ![48, -14, -1, 0], ![35, -31, 0, 0], ![40, -28, -1, 0],
    ![24, 21, -2, 0], ![48, -10, -1, 0], ![48, -7, 0, 0], ![36, 12, -1, 0],
    ![42, 4, -2, 0], ![47, -20, 0, 0], ![48, -15, -1, 0], ![39, 8, -1, -1],
    ![46, -1, 0, 0], ![45, 0, -1, 0], ![42, 5, -1, 0], ![38, 10, -1, 0], ![48, -9, -1, 0],
    ![-15, 34, -2, 0], ![38, -29, -3, 0], ![46, -2, -1, 0]]

theorem candidate12Delta488InitialBlock064_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 64
        candidate12Delta488InitialBlock064 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 065 entry in the finite verification table. -/
def candidate12Delta488InitialBlock065 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-8, 33, -3, 0], ![33, -32, 0, 0], ![45, -1, -2, 0], ![43, -26, 0, 0],
    ![44, 1, -2, 0], ![39, 9, -1, 0], ![47, -3, 0, 0], ![25, -34, 0, 0], ![48, -6, 0, 0],
    ![47, -9, -3, 0], ![38, 8, -3, -1], ![48, -8, -1, 0], ![42, -5, -8, 0],
    ![47, -6, -2, 0], ![-4, 33, -1, 0], ![33, -32, -2, 0], ![22, 23, -1, 0],
    ![45, -24, 0, 0], ![42, 1, -5, 0], ![47, -4, -1, 0], ![48, -17, -1, 0],
    ![49, -12, 0, 0], ![49, -13, 0, 0], ![43, 4, -1, 0], ![49, -11, 0, 0],
    ![41, 6, -2, 0], ![42, -27, -1, 0], ![49, -14, 0, 0], ![44, -25, -1, 0],
    ![27, 9, -13, 0], ![48, -7, -1, 0], ![49, -10, 0, 0]]

theorem candidate12Delta488InitialBlock065_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 65
        candidate12Delta488InitialBlock065 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 066 entry in the finite verification table. -/
def candidate12Delta488InitialBlock066 : Fin 32 → (Fin 4 → ℤ) :=
  ![![48, -10, -2, 0], ![35, -30, -6, 0], ![48, -5, 0, 0], ![38, -30, -1, 0],
    ![46, 0, 0, 0], ![41, 7, -1, 0], ![43, 1, -4, 0], ![27, 20, -1, 0], ![46, -1, -1, 0],
    ![45, 1, -1, 0], ![49, -9, 0, 0], ![47, -2, 0, 0], ![48, -9, -2, 0], ![47, -7, -3, 0],
    ![37, 11, -2, 0], ![45, 0, -2, 0], ![26, 15, -9, 0], ![49, -16, 0, 0],
    ![18, -35, -1, 0], ![7, 28, -6, 0], ![46, -2, -2, 0], ![47, -3, -1, 0],
    ![46, -21, -3, 0], ![47, -20, -2, 0], ![44, 3, -1, 0], ![49, -8, 0, 0],
    ![20, -35, -1, 0], ![42, 6, -1, 0], ![48, -8, -2, 0], ![49, -12, -1, 0],
    ![46, -23, -1, 0], ![47, -22, 0, 0]]

theorem candidate12Delta488InitialBlock066_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 66
        candidate12Delta488InitialBlock066 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 067 entry in the finite verification table. -/
def candidate12Delta488InitialBlock067 : Fin 32 → (Fin 4 → ℤ) :=
  ![![48, -4, 0, 0], ![49, -11, -1, 0], ![49, -17, 0, 0], ![25, -35, -2, -1],
    ![32, -33, -1, 0], ![-9, 34, -2, 0], ![45, -25, 0, 0], ![39, -30, 0, 0],
    ![46, -3, -3, 0], ![35, -32, 0, 0], ![36, 13, -1, 0], ![38, -30, -3, 0],
    ![49, -7, 0, 0], ![45, -4, -5, 0], ![10, 27, -6, 0], ![35, 14, -1, 0],
    ![48, -5, -1, 0], ![43, 3, -3, 0], ![10, 29, -2, 0], ![39, 10, -1, 0],
    ![47, -1, 0, 0], ![46, 0, -1, 0], ![0, 19, -19, 0], ![49, -18, 0, 0],
    ![34, 15, -1, 0], ![29, -34, -2, 0], ![44, -25, -3, 0], ![47, -2, -1, 0],
    ![34, 13, -4, 0], ![45, 2, -1, 0], ![41, -29, 0, 0], ![48, -20, -1, 0]]

theorem candidate12Delta488InitialBlock067_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 67
        candidate12Delta488InitialBlock067 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 068 entry in the finite verification table. -/
def candidate12Delta488InitialBlock068 : Fin 32 → (Fin 4 → ℤ) :=
  ![![45, 1, -2, 0], ![47, -5, -3, 0], ![48, -3, 0, 0], ![49, -6, 0, 0],
    ![-14, 35, -1, 0], ![49, -8, -1, 0], ![40, -29, -3, 0], ![47, -12, -5, 0],
    ![6, 31, -1, 0], ![36, -26, -11, 0], ![47, -23, 0, 0], ![49, -12, -2, 0],
    ![50, -12, 0, 0], ![41, 8, -1, 0], ![43, -27, -2, 0], ![48, -4, -1, 0],
    ![50, -11, 0, 0], ![25, 22, -1, 0], ![4, 31, -3, 0], ![44, 4, -1, 0], ![42, 6, -2, 0],
    ![44, 2, -3, 0], ![32, 17, -1, 0], ![36, -32, -1, 0], ![50, -10, 0, 0],
    ![49, -7, -1, 0], ![45, -25, -2, 0], ![17, 24, -6, 0], ![18, -36, -1, -1],
    ![47, -22, -2, 0], ![49, -5, 0, 0], ![45, -26, 0, 0]]

theorem candidate12Delta488InitialBlock068_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 68
        candidate12Delta488InitialBlock068 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 069 entry in the finite verification table. -/
def candidate12Delta488InitialBlock069 : Fin 32 → (Fin 4 → ℤ) :=
  ![![42, 7, -1, 0], ![47, 0, 0, 0], ![26, -35, -1, 0], ![37, 12, -2, 0], ![50, -9, 0, 0],
    ![43, -28, 0, 0], ![46, 1, -1, 0], ![43, 0, -6, 0], ![48, -2, 0, 0], ![35, 14, -2, 0],
    ![12, 29, -1, 0], ![31, -34, 0, 0], ![46, 0, -2, 0], ![49, -20, 0, 0],
    ![43, 5, -2, 0], ![45, 1, -2, -1], ![48, -10, -4, 0], ![49, -6, -1, 0],
    ![48, -3, -1, 0], ![45, -14, -8, 0], ![50, -8, 0, 0], ![45, 3, -1, 0],
    ![6, 31, -2, 0], ![43, 6, -1, 0], ![40, 9, -2, 0], ![47, -24, 0, 0], ![39, -31, 0, 0],
    ![3, 32, -2, 0], ![24, 23, -1, 0], ![49, -4, 0, 0], ![50, -15, -1, 0],
    ![33, 16, -2, 0]]

theorem candidate12Delta488InitialBlock069_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 69
        candidate12Delta488InitialBlock069 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 070 entry in the finite verification table. -/
def candidate12Delta488InitialBlock070 : Fin 32 → (Fin 4 → ℤ) :=
  ![![46, -25, -1, 0], ![38, 12, -1, 0], ![34, -33, -3, 0], ![50, -10, -1, 0],
    ![30, 19, -1, 0], ![39, 11, -1, 0], ![47, -23, -2, 0], ![41, 8, -2, 0],
    ![50, -7, 0, 0], ![50, -16, -1, 0], ![28, -35, -1, 0], ![41, -30, 0, 0],
    ![44, 4, -2, 0], ![49, -5, -1, 0], ![49, -21, 0, 0], ![19, 26, -1, 0],
    ![50, -9, -1, 0], ![45, -26, -2, 0], ![48, -1, 0, 0], ![47, 0, -1, 0],
    ![28, -35, -3, 0], ![1, 32, -4, 0], ![39, -31, -2, 0], ![47, -16, -6, 0],
    ![50, -17, -1, 0], ![48, -2, -1, 0], ![42, 7, -2, 0], ![46, 2, -1, 0],
    ![45, -27, 0, 0], ![19, -36, 0, 0], ![46, 1, -2, 0], ![39, 8, -5, 0]]

theorem candidate12Delta488InitialBlock070_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 70
        candidate12Delta488InitialBlock070 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 071 entry in the finite verification table. -/
def candidate12Delta488InitialBlock071 : Fin 32 → (Fin 4 → ℤ) :=
  ![![49, -3, 0, 0], ![50, -8, -1, 0], ![50, -13, -2, 0], ![37, 12, -3, 0],
    ![51, -13, 0, 0], ![51, -12, 0, 0], ![38, 11, -3, 0], ![51, -14, 0, 0],
    ![48, -3, -2, 0], ![42, 8, -1, 0], ![51, -11, 0, 0], ![50, -18, -1, 0],
    ![47, -25, 0, 0], ![49, -4, -1, 0], ![51, -15, 0, 0], ![49, -8, -3, 0],
    ![40, 8, -4, 0], ![45, 4, -1, 0], ![34, 15, -3, 0], ![51, -10, 0, 0],
    ![36, -33, -1, 0], ![23, -36, 0, 0], ![50, -7, -1, 0], ![46, -26, -1, 0],
    ![40, 9, -3, 0], ![51, -16, 0, 0], ![30, -35, -1, 0], ![41, -18, -12, 0],
    ![50, -5, 0, 0], ![43, 7, -1, 0], ![30, 19, -2, 0], ![48, -4, -3, 0]]

theorem candidate12Delta488InitialBlock071_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 71
        candidate12Delta488InitialBlock071 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 072 entry in the finite verification table. -/
def candidate12Delta488InitialBlock072 : Fin 32 → (Fin 4 → ℤ) :=
  ![![48, 0, 0, 0], ![27, 20, -4, 0], ![50, -19, -1, 0], ![25, -36, -2, 0],
    ![48, -1, -1, 0], ![47, 1, -1, 0], ![47, -3, -4, 0], ![49, -2, 0, 0],
    ![51, -17, 0, 0], ![13, 28, -4, 0], ![39, -31, -4, 0], ![34, -34, -1, 0],
    ![18, 27, -1, 0], ![25, -36, 0, 0], ![46, 1, -2, -1], ![50, -6, -1, 0],
    ![48, -2, -2, 0], ![51, -8, 0, 0], ![49, -21, -2, 0], ![33, -34, -4, 0],
    ![46, 3, -1, 0], ![44, 6, -1, 0], ![37, -33, 0, 0], ![50, -14, -3, 0],
    ![42, 6, -4, 0], ![47, -1, -3, 0], ![38, 13, -1, 0], ![51, -18, 0, 0],
    ![50, -4, 0, 0], ![45, -28, 0, 0], ![22, 25, -1, 0], ![51, -10, -1, 0]]

theorem candidate12Delta488InitialBlock072_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 72
        candidate12Delta488InitialBlock072 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 073 entry in the finite verification table. -/
def candidate12Delta488InitialBlock073 : Fin 32 → (Fin 4 → ℤ) :=
  ![![40, 11, -1, 0], ![44, 2, -5, 0], ![38, 9, -6, 0], ![47, -26, 0, 0],
    ![36, 15, -1, 0], ![50, -16, -3, 0], ![51, -7, 0, 0], ![27, 22, -1, 0],
    ![32, 15, -6, 0], ![41, 10, -1, 0], ![50, -7, -2, 0], ![35, -34, 0, 0],
    ![50, -5, -1, 0], ![27, -36, 0, 0], ![30, -35, -5, 0], ![35, 16, -1, 0],
    ![28, -35, -7, 0], ![45, 5, -1, 0], ![49, -1, 0, 0], ![48, 0, -1, 0],
    ![-16, 36, -1, -1], ![49, -22, -2, 0], ![42, 9, -1, 0], ![43, -30, 0, 0],
    ![44, -29, -1, 0], ![49, -2, -1, 0], ![50, -9, -3, 0], ![47, 2, -1, 0],
    ![50, -21, -1, 0], ![51, -14, -2, 0], ![52, -13, 0, 0], ![51, -6, 0, 0]]

theorem candidate12Delta488InitialBlock073_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 73
        candidate12Delta488InitialBlock073 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 074 entry in the finite verification table. -/
def candidate12Delta488InitialBlock074 : Fin 32 → (Fin 4 → ℤ) :=
  ![![50, -3, 0, 0], ![39, 11, -3, 0], ![51, -15, -2, 0], ![50, -18, -3, 0],
    ![50, -6, -2, 0], ![33, 16, -4, 0], ![52, -11, 0, 0], ![43, 8, -1, 0],
    ![38, -33, -1, 0], ![49, -24, 0, 0], ![8, 31, -3, 0], ![40, -32, -1, 0],
    ![48, -25, -1, 0], ![51, -20, 0, 0], ![46, 3, -2, 0], ![43, -2, -9, 0],
    ![52, -10, 0, 0], ![46, 4, -1, 0], ![12, 29, -4, 0], ![29, -36, -2, 0],
    ![50, -12, -4, 0], ![29, -36, 0, 0], ![38, 13, -2, 0], ![39, 12, -2, 0],
    ![51, -17, -2, 0], ![37, 14, -2, 0], ![51, -12, -2, -1], ![29, 20, -3, 0],
    ![51, -5, 0, 0], ![43, -30, -2, 0], ![52, -9, 0, 0], ![50, -22, -1, 0]]

theorem candidate12Delta488InitialBlock074_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 74
        candidate12Delta488InitialBlock074 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 075 entry in the finite verification table. -/
def candidate12Delta488InitialBlock075 : Fin 32 → (Fin 4 → ℤ) :=
  ![![51, -9, -2, 0], ![49, 0, 0, 0], ![45, -29, 0, 0], ![48, -24, -3, 0],
    ![50, -7, -3, 0], ![49, -1, -1, 0], ![48, 1, -1, 0], ![21, 22, -8, 0],
    ![50, -2, 0, 0], ![52, -14, -1, 0], ![38, -33, -3, 0], ![52, -12, -1, 0],
    ![51, -21, 0, 0], ![27, -37, -2, -1], ![52, -15, -1, 0], ![51, -6, -1, 0],
    ![52, -8, 0, 0], ![41, -32, 0, 0], ![50, -3, -1, 0], ![51, -8, -2, 0],
    ![-2, 35, -1, 0], ![47, 3, -1, 0], ![24, 23, -4, 0], ![37, -34, 0, 0],
    ![50, -9, -4, 0], ![43, 7, -3, 0], ![49, -25, 0, 0], ![35, 14, -5, 0],
    ![28, 21, -3, 0], ![51, -4, 0, 0], ![51, -19, -2, 0], ![50, -6, -3, 0]]

theorem candidate12Delta488InitialBlock075_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 75
        candidate12Delta488InitialBlock075 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 076 entry in the finite verification table. -/
def candidate12Delta488InitialBlock076 : Fin 32 → (Fin 4 → ℤ) :=
  ![![46, 2, -3, -1], ![48, -26, -1, 0], ![44, -3, -9, 0], ![31, 20, -1, 0],
    ![52, -17, -1, 0], ![31, -36, 0, 0], ![52, -7, 0, 0], ![42, 10, -1, 0],
    ![14, 29, -3, 0], ![37, -34, -2, 0], ![-14, 37, -1, 0], ![43, 4, -6, 0],
    ![52, -9, -1, 0], ![51, -5, -1, 0], ![45, -29, -2, 0], ![51, -22, 0, 0],
    ![20, 27, -1, 0], ![44, 6, -3, 0], ![35, -35, 0, 0], ![37, 15, 0, -1],
    ![50, -1, 0, 0], ![49, 0, -1, 0], ![6, 33, -1, 0], ![51, -20, -2, 0], ![44, 7, -2, 0],
    ![13, 30, -2, 0], ![53, -13, 0, 0], ![53, -14, 0, 0], ![52, -12, -2, 0],
    ![53, -12, 0, 0], ![49, -1, -2, 0], ![52, -8, -1, 0]]

theorem candidate12Delta488InitialBlock076_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 76
        candidate12Delta488InitialBlock076 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 077 entry in the finite verification table. -/
def candidate12Delta488InitialBlock077 : Fin 32 → (Fin 4 → ℤ) :=
  ![![52, -6, 0, 0], ![27, 22, -3, 0], ![51, -3, 0, 0], ![35, -30, -12, 0],
    ![53, -11, 0, 0], ![51, -6, -2, 0], ![49, -9, -6, 0], ![44, 8, -1, 0],
    ![26, -37, -5, 0], ![53, -16, 0, 0], ![52, -19, -1, 0], ![45, -30, 0, 0],
    ![-20, 37, -3, 0], ![45, 5, -3, 0], ![24, 25, -1, 0], ![53, -10, 0, 0],
    ![28, -37, -1, 0], ![50, -24, -1, 0], ![39, 13, -2, 0], ![47, 4, -1, 0],
    ![46, -29, -1, 0], ![47, 2, -3, 0], ![53, -17, 0, 0], ![25, 24, -2, 0],
    ![0, 35, -1, 0], ![45, -4, -9, 0], ![48, -27, -1, 0], ![49, -8, -6, 0],
    ![34, 17, -3, 0], ![33, -36, 0, 0], ![52, -5, 0, 0], ![31, 20, -2, 0]]

theorem candidate12Delta488InitialBlock077_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 77
        candidate12Delta488InitialBlock077 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 078 entry in the finite verification table. -/
def candidate12Delta488InitialBlock078 : Fin 32 → (Fin 4 → ℤ) :=
  ![![52, -9, -2, 0], ![50, -4, -3, 0], ![-10, 37, -1, 0], ![52, -20, -1, 0],
    ![50, 0, 0, 0], ![53, -13, -1, 0], ![6, 33, -2, 0], ![53, -18, 0, 0],
    ![50, -1, -1, 0], ![49, 1, -1, 0], ![41, -33, 0, 0], ![51, -2, 0, 0],
    ![51, -6, -2, -1], ![3, 34, -2, 0], ![44, -31, -1, 0], ![19, 28, -1, 0],
    ![52, -15, -3, 0], ![53, -8, 0, 0], ![40, 13, -1, 0], ![39, 14, -1, 0],
    ![50, -2, -2, 0], ![51, -3, -1, 0], ![50, -13, -6, 0], ![46, 6, -1, 0],
    ![48, 3, -1, 0], ![43, -32, 0, 0], ![44, 7, -3, 0], ![15, 30, -1, 0],
    ![53, -19, 0, 0], ![53, -10, -1, 0], ![30, 21, -2, 0], ![19, -38, 0, 0]]

theorem candidate12Delta488InitialBlock078_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 78
        candidate12Delta488InitialBlock078 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 079 entry in the finite verification table. -/
def candidate12Delta488InitialBlock079 : Fin 32 → (Fin 4 → ℤ) :=
  ![![52, -4, 0, 0], ![51, -24, 0, 0], ![52, -17, -3, 0], ![21, -38, 0, 0],
    ![44, 8, -2, 0], ![25, 22, -6, 0], ![41, -33, -2, 0], ![43, 10, -1, 0],
    ![53, -7, 0, 0], ![49, -26, -2, 0], ![-8, 37, -1, 0], ![51, -14, -5, 0],
    ![28, 23, -1, 0], ![53, -9, -1, 0], ![36, 17, -1, 0], ![23, -38, 0, 0],
    ![52, -5, -1, 0], ![47, 3, -3, 0], ![40, 7, -8, 0], ![45, 6, -3, 0], ![45, 5, -4, 0],
    ![53, -20, 0, 0], ![44, 9, -1, 0], ![48, -28, -1, 0], ![51, -1, 0, 0],
    ![50, 0, -1, 0], ![45, 7, -2, 0], ![46, -30, -1, 0], ![54, -12, 0, 0],
    ![35, -36, 0, 0], ![-20, 37, -5, 0], ![51, -2, -1, 0]]

theorem candidate12Delta488InitialBlock079_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 79
        candidate12Delta488InitialBlock079 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 080 entry in the finite verification table. -/
def candidate12Delta488InitialBlock080 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, -31, -3, 0], ![49, 2, -1, 0], ![50, -1, -2, 0], ![53, -6, 0, 0],
    ![54, -11, 0, 0], ![47, -29, -2, -1], ![52, -3, 0, 0], ![11, 32, -1, 0],
    ![42, -33, -1, 0], ![45, 8, -1, 0], ![38, -35, -1, 0], ![-3, 36, -2, 0],
    ![43, -5, -12, 0], ![43, 8, -4, 0], ![51, -3, -2, 0], ![49, 0, -3, 0],
    ![54, -10, 0, 0], ![53, -10, -2, 0], ![53, -21, 0, 0], ![52, -4, -1, 0],
    ![34, 19, -1, 0], ![27, -38, -2, 0], ![38, 15, -2, 0], ![48, 4, -1, 0],
    ![53, -12, -2, -1], ![53, -7, -1, 0], ![-6, 37, -1, 0], ![52, -20, -3, 0],
    ![22, 27, -1, 0], ![23, 26, -2, 0], ![32, -37, -3, 0], ![27, -38, 0, 0]]

theorem candidate12Delta488InitialBlock080_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 80
        candidate12Delta488InitialBlock080 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 081 entry in the finite verification table. -/
def candidate12Delta488InitialBlock081 : Fin 32 → (Fin 4 → ℤ) :=
  ![![54, -9, 0, 0], ![48, -26, -5, 0], ![53, -5, 0, 0], ![54, -14, -1, 0],
    ![54, -13, -1, 0], ![49, -28, 0, 0], ![54, -15, -1, 0], ![47, -30, 0, 0],
    ![14, 31, -1, 0], ![51, 0, 0, 0], ![50, -25, -3, 0], ![53, -14, -3, 0],
    ![53, -19, -2, 0], ![51, -1, -1, 0], ![39, -35, 0, 0], ![39, 12, -5, 0],
    ![52, -2, 0, 0], ![41, 13, -1, 0], ![54, -11, -1, 0], ![53, -22, 0, 0],
    ![54, -8, 0, 0], ![53, -6, -1, 0], ![52, -21, -3, 0], ![53, -8, -2, 0],
    ![54, -17, -1, 0], ![51, -2, -2, 0], ![52, -3, -1, 0], ![47, 6, -1, 0],
    ![-8, 37, -3, 0], ![49, 3, -1, 0], ![39, 13, -4, 0], ![54, -10, -1, 0]]

theorem candidate12Delta488InitialBlock081_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 81
        candidate12Delta488InitialBlock081 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 082 entry in the finite verification table. -/
def candidate12Delta488InitialBlock082 : Fin 32 → (Fin 4 → ℤ) :=
  ![![40, 12, -4, 0], ![41, -34, -2, 0], ![39, -35, -2, 0], ![51, -26, 0, 0],
    ![18, -39, -3, 0], ![53, -4, 0, 0], ![26, 25, -1, 0], ![54, -18, -1, 0],
    ![20, -39, -3, 0], ![45, -32, 0, 0], ![32, 21, -1, 0], ![53, -10, -3, 0],
    ![54, -7, 0, 0], ![51, -3, -3, 0], ![33, -37, -4, 0], ![52, -24, -1, 0],
    ![54, -9, -1, 0], ![9, 22, -17, 0], ![-4, 37, -1, 0], ![7, 34, -1, 0],
    ![48, 4, -2, 0], ![53, -5, -1, 0], ![20, -39, -1, 0], ![55, -14, 0, 0],
    ![55, -13, 0, 0], ![45, 9, -1, 0], ![55, -15, 0, 0], ![49, -28, -2, 0],
    ![54, -12, -2, 0], ![55, -12, 0, 0], ![52, -1, 0, 0], ![51, 0, -1, 0]]

theorem candidate12Delta488InitialBlock082_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 82
        candidate12Delta488InitialBlock082 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 083 entry in the finite verification table. -/
def candidate12Delta488InitialBlock083 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, 33, -3, 0], ![55, -16, 0, 0], ![40, -35, -1, 0], ![42, -34, -1, 0],
    ![16, -39, -7, 0], ![52, -2, -1, 0], ![55, -11, 0, 0], ![50, 2, -1, 0],
    ![54, -6, 0, 0], ![43, 10, -3, 0], ![50, 1, -2, 0], ![31, 22, -1, 0], ![53, -3, 0, 0],
    ![46, 8, -1, 0], ![24, -39, -1, 0], ![31, -38, 0, 0], ![41, 13, -2, 0],
    ![54, -20, -1, 0], ![47, -31, 0, 0], ![55, -10, 0, 0], ![44, -33, -1, 0],
    ![50, 0, -3, 0], ![48, -29, -3, 0], ![53, -7, -2, -1], ![44, 9, -3, 0],
    ![53, -4, -1, 0], ![51, -27, 0, 0], ![55, -18, 0, 0], ![52, -25, -1, 0],
    ![49, 4, -1, 0], ![54, -7, -1, 0], ![49, 2, -3, 0]]

theorem candidate12Delta488InitialBlock083_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 83
        candidate12Delta488InitialBlock083 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 084 entry in the finite verification table. -/
def candidate12Delta488InitialBlock084 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-18, 39, -1, 0], ![53, -24, 0, 0], ![26, 25, -2, 0], ![55, -14, -1, 0],
    ![55, -9, 0, 0], ![47, 7, -1, 0], ![26, -39, -1, 0], ![43, -32, -6, 0],
    ![54, -5, 0, 0], ![-9, 38, -2, 0], ![25, -17, -24, 0], ![43, -34, 0, 0],
    ![54, -21, -1, 0], ![53, -7, -3, 0], ![55, -19, 0, 0], ![15, 30, -4, 0],
    ![52, 0, 0, 0], ![41, 14, -1, 0], ![42, 13, -1, 0], ![21, 28, -2, 0],
    ![52, -1, -1, 0], ![39, -36, 0, 0], ![34, 19, -3, 0], ![53, -2, 0, 0],
    ![48, 5, -2, 0], ![55, -8, 0, 0], ![20, 29, -1, 0], ![54, -6, -1, 0],
    ![54, -8, -2, 0], ![45, 9, -1, -1], ![45, -33, 0, 0], ![52, -24, -3, 0]]

theorem candidate12Delta488InitialBlock084_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 84
        candidate12Delta488InitialBlock084 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 085 entry in the finite verification table. -/
def candidate12Delta488InitialBlock085 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, 11, -1, 0], ![53, -3, -1, 0], ![46, 7, -3, 0], ![33, -38, 0, 0],
    ![50, 3, -1, 0], ![55, -20, 0, 0], ![38, 17, -1, 0], ![39, -36, -2, 0],
    ![28, -39, -3, 0], ![31, 22, -2, 0], ![52, -5, -4, 0], ![49, -30, 0, 0],
    ![54, -4, 0, 0], ![45, 10, -1, 0], ![53, -25, 0, 0], ![13, 32, -2, 0],
    ![24, 27, -1, 0], ![31, -38, -6, 0], ![55, -7, 0, 0], ![53, -4, -2, 0],
    ![6, 35, -1, 0], ![51, -28, 0, 0], ![54, -7, -2, 0], ![37, -36, -6, 0],
    ![56, -14, 0, 0], ![29, 24, -1, 0], ![56, -13, 0, 0], ![49, 4, -2, 0],
    ![54, -5, -1, 0], ![49, 3, -3, 0], ![46, 9, -1, 0], ![34, -38, -1, 0]]

theorem candidate12Delta488InitialBlock085_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 85
        candidate12Delta488InitialBlock085 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 086 entry in the finite verification table. -/
def candidate12Delta488InitialBlock086 : Fin 32 → (Fin 4 → ℤ) :=
  ![![56, -12, 0, 0], ![47, -32, 0, 0], ![42, -35, -1, 0], ![45, 8, -3, -1],
    ![50, -29, -1, 0], ![-9, 36, -8, 0], ![53, -1, 0, 0], ![52, 0, -1, 0],
    ![36, 19, -1, 0], ![50, -28, -3, 0], ![56, -11, 0, 0], ![55, -8, -1, 0],
    ![32, 21, -3, 0], ![53, -2, -1, 0], ![54, -23, -1, 0], ![55, -6, 0, 0],
    ![52, -1, -2, 0], ![41, 14, -2, 0], ![51, 1, -2, 0], ![47, 8, -1, 0], ![54, -3, 0, 0],
    ![45, 8, -4, 0], ![54, -20, -3, -1], ![43, 12, -2, 0], ![56, -10, 0, 0],
    ![55, -10, -2, 0], ![0, 37, -1, 0], ![39, 16, -2, 0], ![38, -37, -1, 0],
    ![49, -30, -2, 0], ![-6, 37, -5, 0], ![55, -22, 0, 0]]

theorem candidate12Delta488InitialBlock086_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 86
        candidate12Delta488InitialBlock086 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 087 entry in the finite verification table. -/
def candidate12Delta488InitialBlock087 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-10, 39, -1, 0], ![54, -4, -1, 0], ![52, -27, -1, 0], ![23, -40, -2, 0],
    ![52, -8, -6, 0], ![50, 4, -1, 0], ![56, -15, -1, 0], ![50, 2, -3, 0],
    ![56, -13, -1, 0], ![15, 31, -2, -1], ![56, -9, 0, 0], ![56, -16, -1, 0],
    ![48, 7, -1, 0], ![41, -36, 0, 0], ![40, 13, -5, 0], ![56, -12, -1, 0],
    ![55, -5, 0, 0], ![21, -40, 0, 0], ![53, -25, -2, 0], ![42, 14, -1, 0],
    ![51, -29, 0, 0], ![43, 13, -1, 0], ![54, -5, -2, 0], ![45, -34, 0, 0],
    ![42, 11, -5, 0], ![53, 0, 0, 0], ![56, -11, -1, 0], ![44, 12, -1, 0],
    ![55, -10, -2, -1], ![53, -1, -1, 0], ![52, 1, -1, 0], ![49, 4, -3, 0]]

theorem candidate12Delta488InitialBlock087_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 87
        candidate12Delta488InitialBlock087 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 088 entry in the finite verification table. -/
def candidate12Delta488InitialBlock088 : Fin 32 → (Fin 4 → ℤ) :=
  ![![54, -2, 0, 0], ![56, -18, -1, 0], ![55, -23, 0, 0], ![55, -6, -1, 0],
    ![52, 0, -2, 0], ![45, 11, -1, 0], ![43, -35, -2, 0], ![50, -30, -1, 0],
    ![36, 19, -2, 0], ![25, -40, 0, 0], ![54, -3, -1, 0], ![51, -2, -5, 0],
    ![-8, 39, -1, 0], ![51, 3, -1, 0], ![39, -35, -8, 0], ![49, -28, -6, 0],
    ![55, -21, -2, 0], ![42, 4, -11, 0], ![56, -19, -1, 0], ![46, 10, -1, 0],
    ![53, -27, 0, 0], ![55, -4, 0, 0], ![32, 21, -4, 0], ![27, 26, -1, 0],
    ![8, 35, -1, 0], ![33, 22, -1, 0], ![56, -7, 0, 0], ![57, -14, 0, 0],
    ![57, -15, 0, 0], ![53, -3, -3, 0], ![57, -13, 0, 0], ![35, 20, -2, 0]]

theorem candidate12Delta488InitialBlock088_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 88
        candidate12Delta488InitialBlock088 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 089 entry in the finite verification table. -/
def candidate12Delta488InitialBlock089 : Fin 32 → (Fin 4 → ℤ) :=
  ![![54, -25, -1, 0], ![57, -16, 0, 0], ![50, -15, -10, 0], ![37, -38, 0, 0],
    ![50, 4, -2, 0], ![57, -12, 0, 0], ![50, 3, -3, 0], ![56, -20, -1, 0],
    ![18, 31, -1, 0], ![55, -24, 0, 0], ![57, -17, 0, 0], ![15, 32, -2, 0],
    ![48, 7, -2, 0], ![55, -22, -2, 0], ![24, 27, -3, 0], ![48, 4, -5, 0],
    ![54, -1, 0, 0], ![53, 0, -1, 0], ![-10, 39, -3, 0], ![56, -8, -1, 0],
    ![42, 14, -2, 0], ![-11, 39, -2, -1], ![34, -39, -1, 0], ![57, -18, 0, 0],
    ![56, -6, 0, 0], ![52, 2, -1, 0], ![53, -1, -2, 0], ![48, 8, -1, 0], ![32, 23, -1, 0],
    ![55, -6, -2, 0], ![55, -3, 0, 0], ![57, -10, 0, 0]]

theorem candidate12Delta488InitialBlock089_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 89
        candidate12Delta488InitialBlock089 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 090 entry in the finite verification table. -/
def candidate12Delta488InitialBlock090 : Fin 32 → (Fin 4 → ℤ) :=
  ![![56, -21, -1, 0], ![49, -32, 0, 0], ![50, 1, -5, 0], ![45, 0, -11, 0],
    ![46, 9, -3, 0], ![49, 5, -3, 0], ![14, 33, -1, 0], ![-15, 40, -2, 0],
    ![57, -19, 0, 0], ![57, -14, -1, 0], ![38, 15, -6, 0], ![55, -4, -1, 0],
    ![26, 27, -1, 0], ![53, -28, 0, 0], ![56, -7, -1, 0], ![51, 4, -1, 0],
    ![56, -15, -3, 0], ![51, 2, -3, 0], ![57, -9, 0, 0], ![56, -16, -3, 0],
    ![55, -25, 0, 0], ![49, 7, -1, 0], ![41, -37, 0, 0], ![43, 14, -1, 0],
    ![42, 15, -1, 0], ![33, 22, -2, 0], ![56, -5, 0, 0], ![21, 26, -8, 0],
    ![30, 23, -4, 0], ![57, -20, 0, 0], ![51, 1, -4, 0], ![56, -12, -3, 0]]

theorem candidate12Delta488InitialBlock090_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 90
        candidate12Delta488InitialBlock090 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 091 entry in the finite verification table. -/
def candidate12Delta488InitialBlock091 : Fin 32 → (Fin 4 → ℤ) :=
  ![![55, -5, -2, 0], ![57, -11, -1, 0], ![18, 31, -2, 0], ![31, 24, -1, 0],
    ![54, 0, 0, 0], ![56, -18, -3, 0], ![40, 17, -1, 0], ![43, -36, -2, 0],
    ![54, -1, -1, 0], ![57, -8, 0, 0], ![50, 5, -2, 0], ![55, -2, 0, 0], ![46, 11, -1, 0],
    ![56, -6, -1, 0], ![54, -2, -1, -1], ![39, -38, 0, 0], ![22, -41, -1, 0],
    ![57, -10, -1, 0], ![48, 7, -3, 0], ![50, 6, -1, 0], ![54, -2, -2, 0],
    ![55, -3, -1, 0], ![57, -21, 0, 0], ![41, -36, -6, 0], ![52, 3, -1, 0],
    ![-1, 38, -2, 0], ![22, 27, -6, 0], ![47, 10, -1, 0], ![24, -41, -1, 0],
    ![57, -14, -2, 0], ![51, -31, 0, 0], ![57, -16, -2, 0]]

theorem candidate12Delta488InitialBlock091_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 91
        candidate12Delta488InitialBlock091 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 092 entry in the finite verification table. -/
def candidate12Delta488InitialBlock092 : Fin 32 → (Fin 4 → ℤ) :=
  ![![56, -4, 0, 0], ![55, -7, -3, -1], ![54, -27, -1, 0], ![55, -26, 0, 0],
    ![57, -7, 0, 0], ![57, -9, -1, 0], ![57, -17, -2, 0], ![55, -4, -2, 0],
    ![56, -7, -2, 0], ![53, -6, -6, 0], ![53, -29, 0, 0], ![44, -36, -1, 0],
    ![58, -12, 0, 0], ![45, 11, -3, 0], ![48, 9, -1, 0], ![51, 4, -2, 0],
    ![56, -5, -1, 0], ![57, -18, -2, 0], ![49, -33, 0, 0], ![57, -22, 0, 0],
    ![42, -5, -16, 0], ![51, 5, -1, 0], ![-20, 41, -1, 0], ![33, -40, -2, 0],
    ![58, -11, 0, 0], ![33, -40, 0, 0], ![46, -35, -1, 0], ![46, 10, -3, 0],
    ![55, -1, 0, 0], ![54, 0, -1, 0], ![-18, 41, -1, 0], ![41, 16, -2, 0]]

theorem candidate12Delta488InitialBlock092_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 92
        candidate12Delta488InitialBlock092 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 093 entry in the finite verification table. -/
def candidate12Delta488InitialBlock093 : Fin 32 → (Fin 4 → ℤ) :=
  ![![57, -19, -2, 0], ![55, -5, -3, 0], ![18, 31, -3, 0], ![57, -6, 0, 0],
    ![54, -4, -4, 0], ![53, 2, -1, 0], ![54, -1, -2, 0], ![37, 6, -15, 0],
    ![58, -10, 0, 0], ![57, -10, -2, 0], ![56, -3, 0, 0], ![56, -8, -3, 0],
    ![28, -41, -1, 0], ![47, 9, -3, 0], ![58, -15, -1, 0], ![58, -14, -1, 0],
    ![50, 5, -3, 0], ![58, -16, -1, 0], ![36, 21, -1, 0], ![57, -20, -2, 0],
    ![57, -23, 0, 0], ![45, -36, 0, 0], ![55, -27, 0, 0], ![56, -4, -1, 0],
    ![58, -17, -1, 0], ![57, -7, -1, 0], ![10, 35, -2, 0], ![52, 4, -1, 0],
    ![58, -9, 0, 0], ![58, -12, -1, 0], ![38, -39, -1, 0], ![39, 16, -5, 0]]

theorem candidate12Delta488InitialBlock093_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 93
        candidate12Delta488InitialBlock093 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 094 entry in the finite verification table. -/
def candidate12Delta488InitialBlock094 : Fin 32 → (Fin 4 → ℤ) :=
  ![![50, 7, -1, 0], ![45, 13, -1, 0], ![24, 29, -1, 0], ![41, -38, 0, 0],
    ![44, 11, -5, 0], ![55, -18, -6, 0], ![57, -5, 0, 0], ![57, -12, -3, 0],
    ![56, -7, -3, 0], ![51, -32, 0, 0], ![58, -11, -1, 0], ![53, -30, 0, 0],
    ![56, -25, -1, 0], ![54, -20, -7, 0], ![30, 25, -2, 0], ![35, 22, -1, 0],
    ![30, -41, -1, 0], ![55, 0, 0, 0], ![58, -19, -1, 0], ![45, -36, -2, 0],
    ![58, -8, 0, 0], ![55, -1, -1, 0], ![54, 1, -1, 0], ![57, -8, -2, 0], ![56, -2, 0, 0],
    ![57, -24, 0, 0], ![-4, 39, -3, 0], ![58, -10, -1, 0], ![54, 0, -2, 0],
    ![49, 7, -3, 0], ![52, -31, -1, 0], ![51, 6, -1, 0]]

theorem candidate12Delta488InitialBlock094_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 94
        candidate12Delta488InitialBlock094 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 095 entry in the finite verification table. -/
def candidate12Delta488InitialBlock095 : Fin 32 → (Fin 4 → ℤ) :=
  ![![43, 14, -2, -1], ![55, -2, -2, 0], ![39, -39, 0, 0], ![27, 26, -4, 0],
    ![58, -14, -2, 0], ![53, 3, -1, 0], ![59, -15, 0, 0], ![59, -14, 0, 0],
    ![50, -33, -1, 0], ![59, -16, 0, 0], ![58, -13, -2, 0], ![45, 12, -3, 0],
    ![59, -13, 0, 0], ![57, -4, 0, 0], ![39, -39, -2, 0], ![36, -40, -1, 0],
    ![58, -7, 0, 0], ![21, -42, -2, 0], ![50, -27, -9, 0], ![44, -36, -5, 0],
    ![54, -29, -1, 0], ![59, -12, 0, 0], ![46, 11, -3, 0], ![42, -38, -1, 0],
    ![12, 35, -1, 0], ![49, 9, -1, 0], ![55, -27, -2, 0], ![59, -18, 0, 0],
    ![58, -21, -1, 0], ![57, -5, -1, 0], ![52, 3, -3, 0], ![19, 32, -1, 0]]

theorem candidate12Delta488InitialBlock095_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 95
        candidate12Delta488InitialBlock095 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 096 entry in the finite verification table. -/
def candidate12Delta488InitialBlock096 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, 14, -2, 0], ![53, -12, -9, 0], ![59, -11, 0, 0], ![23, 30, -1, 0],
    ![45, 13, -2, 0], ![53, -30, -2, 0], ![46, -36, -3, -1], ![25, 28, -3, 0],
    ![52, 2, -4, 0], ![58, -8, -1, 0], ![56, -1, 0, 0], ![55, 0, -1, 0], ![0, 39, -1, 0],
    ![41, 14, -6, 0], ![40, -39, -1, 0], ![21, -42, 0, 0], ![58, -6, 0, 0],
    ![37, -40, 0, 0], ![48, -35, -1, 0], ![59, -10, 0, 0], ![55, -1, -2, 0],
    ![59, -15, -1, 0], ![54, 1, -2, 0], ![59, -14, -1, 0], ![57, -3, 0, 0],
    ![-5, 30, -18, 0], ![45, -37, 0, 0], ![15, 34, -1, 0], ![58, -15, -3, 0],
    ![59, -20, 0, 0], ![54, -3, -5, 0], ![43, -38, 0, 0]]

theorem candidate12Delta488InitialBlock096_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 96
        candidate12Delta488InitialBlock096 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 097 entry in the finite verification table. -/
def candidate12Delta488InitialBlock097 : Fin 32 → (Fin 4 → ℤ) :=
  ![![56, -3, -2, 0], ![51, 6, -2, 0], ![58, -17, -3, 0], ![-5, 40, -2, 0],
    ![44, 15, -1, 0], ![47, -36, 0, 0], ![58, -7, -1, 0], ![59, -12, -1, 0],
    ![59, -9, 0, 0], ![53, 4, -1, 0], ![46, 13, -1, 0], ![53, 2, -3, 0],
    ![26, 28, -1, -1], ![51, 7, -1, 0], ![42, 17, -1, 0], ![57, -26, 0, 0],
    ![34, -41, -1, 0], ![58, -12, -3, 0], ![34, 23, -2, 0], ![27, -42, 0, 0],
    ![58, -5, 0, 0], ![59, -11, -1, 0], ![58, -23, -1, 0], ![56, -4, -3, 0],
    ![58, -19, -3, 0], ![41, 18, -1, 0], ![57, -5, -2, 0], ![50, -34, -1, 0],
    ![49, 9, -2, 0], ![57, -14, -5, 0], ![32, 25, -1, 0], ![53, -31, -2, -1]]

theorem candidate12Delta488InitialBlock097_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 97
        candidate12Delta488InitialBlock097 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 098 entry in the finite verification table. -/
def candidate12Delta488InitialBlock098 : Fin 32 → (Fin 4 → ℤ) :=
  ![![56, 0, 0, 0], ![59, -8, 0, 0], ![57, -9, -4, 0], ![52, 4, -3, 0], ![56, -1, -1, 0],
    ![55, 1, -1, 0], ![40, 9, -12, 0], ![57, -2, 0, 0], ![40, 19, -1, 0],
    ![44, 14, -3, 0], ![8, 37, -1, 0], ![55, 0, -2, 0], ![47, -1, -12, 0],
    ![52, 6, -1, 0], ![60, -15, 0, 0], ![59, -22, 0, 0], ![60, -14, 0, 0],
    ![57, -3, -1, 0], ![56, -3, -2, -1], ![58, -10, -3, 0], ![54, 3, -1, 0],
    ![15, 34, -2, 0], ![60, -13, 0, 0], ![11, 36, -1, 0], ![56, -10, -6, 0],
    ![53, -32, 0, 0], ![56, -7, -5, 0], ![39, 20, -1, 0], ![58, -4, 0, 0],
    ![59, -9, -1, 0], ![59, -7, 0, 0], ![56, -28, -1, 0]]

theorem candidate12Delta488InitialBlock098_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 98
        candidate12Delta488InitialBlock098 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 099 entry in the finite verification table. -/
def candidate12Delta488InitialBlock099 : Fin 32 → (Fin 4 → ℤ) :=
  ![![60, -12, 0, 0], ![47, 11, -3, 0], ![26, 29, -1, 0], ![57, -4, -2, 0],
    ![56, -3, -3, 0], ![55, -29, -2, -1], ![50, 9, -1, 0], ![55, -30, 0, 0],
    ![44, 15, -2, 0], ![45, 14, -2, 0], ![58, -9, -3, 0], ![51, -34, 0, 0],
    ![58, -5, -1, 0], ![53, 3, -3, 0], ![60, -11, 0, 0], ![48, -36, -1, 0],
    ![51, 7, -2, 0], ![53, 5, -1, 0], ![38, 21, -1, 0], ![31, -42, 0, 0],
    ![52, -33, -1, 0], ![-15, 42, -2, 0], ![54, -31, -1, 0], ![59, -8, -1, 0],
    ![46, -29, -13, 0], ![57, -26, -2, 0], ![57, -1, 0, 0], ![56, 0, -1, 0],
    ![56, -27, -3, 0], ![41, 18, -2, 0], ![60, -15, -1, 0], ![59, -6, 0, 0]]

theorem candidate12Delta488InitialBlock099_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 99
        candidate12Delta488InitialBlock099 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 100 entry in the finite verification table. -/
def candidate12Delta488InitialBlock100 : Fin 32 → (Fin 4 → ℤ) :=
  ![![60, -10, 0, 0], ![57, -2, -1, 0], ![4, 33, -12, 0], ![45, -38, 0, 0],
    ![60, -17, -1, 0], ![58, -8, -3, 0], ![55, 1, -2, 0], ![31, 24, -5, 0],
    ![58, -3, 0, 0], ![59, -14, -3, 0], ![18, 33, -2, 0], ![7, 34, -9, 0],
    ![59, -21, -2, 0], ![45, 15, -1, 0], ![43, -39, 0, 0], ![46, 14, -1, 0],
    ![57, -3, -2, 0], ![59, -24, 0, 0], ![50, -35, -1, 0], ![60, -12, -1, 0],
    ![58, -23, -3, 0], ![57, -28, 0, 0], ![60, -9, 0, 0], ![3, 38, -4, 0],
    ![56, -29, -1, 0], ![54, 4, -1, 0], ![60, -19, -1, 0], ![54, 2, -3, 0],
    ![52, 7, -1, 0], ![49, -36, 0, 0], ![58, -11, -4, -1], ![33, -42, 0, 0]]

theorem candidate12Delta488InitialBlock100_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 100
        candidate12Delta488InitialBlock100 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 101 entry in the finite verification table. -/
def candidate12Delta488InitialBlock101 : Fin 32 → (Fin 4 → ℤ) :=
  ![![26, -43, -3, 0], ![25, 30, -1, 0], ![60, -11, -1, 0], ![53, 0, -6, 0],
    ![59, -5, 0, 0], ![59, -22, -2, 0], ![53, -33, 0, 0], ![57, -4, -3, 0],
    ![57, -27, -2, 0], ![41, -40, 0, 0], ![55, -31, 0, 0], ![60, -20, -1, 0],
    ![36, 23, -1, 0], ![49, 11, -1, 0], ![14, 35, -2, 0], ![56, -28, -3, 0],
    ![60, -8, 0, 0], ![57, 0, 0, 0], ![44, 15, -3, 0], ![7, 38, -1, 0], ![53, 5, -2, 0],
    ![57, -1, -1, 0], ![56, 1, -1, 0], ![59, -6, -1, 0], ![58, -2, 0, 0],
    ![61, -16, 0, 0], ![10, 37, -1, 0], ![61, -14, 0, 0], ![4, 39, -1, 0],
    ![53, 6, -1, 0], ![61, -17, 0, 0], ![50, 10, -1, 0]]

theorem candidate12Delta488InitialBlock101_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 101
        candidate12Delta488InitialBlock101 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 102 entry in the finite verification table. -/
def candidate12Delta488InitialBlock102 : Fin 32 → (Fin 4 → ℤ) :=
  ![![60, -21, -1, 0], ![57, -2, -2, 0], ![61, -13, 0, 0], ![46, -38, -1, 0],
    ![2, -31, -27, 0], ![55, 3, -1, 0], ![44, -39, -1, 0], ![61, -18, 0, 0],
    ![32, 25, -3, 0], ![53, 2, -5, 0], ![56, -1, -3, 0], ![59, -14, -4, 0],
    ![60, -9, -1, 0], ![59, -4, 0, 0], ![60, -7, 0, 0], ![35, 24, -1, 0],
    ![48, -37, -1, 0], ![29, 28, -1, 0], ![59, -7, -2, 0], ![35, -42, 0, 0],
    ![61, -19, 0, 0], ![51, 9, -1, 0], ![40, 19, -3, 0], ![60, -21, -1, -1],
    ![58, -21, -5, 0], ![60, -22, -1, 0], ![58, -27, -1, 0], ![57, -28, -2, 0],
    ![61, -11, 0, 0], ![59, -5, -1, 0], ![20, 33, -1, 0], ![49, 10, -3, 0]]

theorem candidate12Delta488InitialBlock102_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 102
        candidate12Delta488InitialBlock102 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 103 entry in the finite verification table. -/
def candidate12Delta488InitialBlock103 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-16, 43, -1, 0], ![25, 30, -2, 0], ![54, 5, -1, 0], ![59, -26, 0, 0],
    ![24, 31, -1, 0], ![61, -20, 0, 0], ![55, -31, -2, 0], ![60, -8, -1, 0],
    ![26, 29, -3, 0], ![61, -15, -1, 0], ![61, -18, 0, -1], ![46, -38, -3, 0],
    ![58, -1, 0, 0], ![57, 0, -1, 0], ![51, -35, -2, 0], ![61, -10, 0, 0],
    ![60, -6, 0, 0], ![55, -32, 0, 0], ![49, 11, -2, 0], ![58, -2, -1, 0],
    ![50, 9, -3, 0], ![56, 2, -1, 0], ![60, -23, -1, 0], ![53, -34, 0, 0],
    ![46, 15, -1, 0], ![45, 16, -1, 0], ![59, -3, 0, 0], ![47, 14, -1, 0],
    ![40, -41, -1, 0], ![53, 5, -3, 0], ![49, -37, 0, 0], ![54, -2, -7, 0]]

theorem candidate12Delta488InitialBlock103_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 103
        candidate12Delta488InitialBlock103 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 104 entry in the finite verification table. -/
def candidate12Delta488InitialBlock104 : Fin 32 → (Fin 4 → ℤ) :=
  ![![38, 21, -3, 0], ![43, -40, 0, 0], ![48, 13, -1, 0], ![56, 0, -3, 0],
    ![50, 10, -2, 0], ![43, 16, -4, 0], ![61, -9, 0, 0], ![59, -4, -1, 0],
    ![54, -33, -1, 0], ![-19, 42, -6, 0], ![28, 29, -1, 0], ![57, -30, 0, 0],
    ![32, -43, -3, 0], ![53, 7, -1, 0], ![54, -9, -10, 0], ![37, -42, 0, 0],
    ![58, -6, -4, 0], ![61, -11, -1, 0], ![59, -27, 0, 0], ![61, -22, 0, 0],
    ![42, 19, -1, 0], ![59, -7, -3, 0], ![60, -5, 0, 0], ![60, -24, -1, 0],
    ![-4, 41, -3, 0], ![58, -4, -3, 0], ![52, -35, -1, 0], ![21, -44, -2, 0],
    ![50, 11, -1, 0], ![51, -36, 0, 0], ![48, 11, -4, 0], ![61, -16, -2, 0]]

theorem candidate12Delta488InitialBlock104_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 104
        candidate12Delta488InitialBlock104 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 105 entry in the finite verification table. -/
def candidate12Delta488InitialBlock105 : Fin 32 → (Fin 4 → ℤ) :=
  ![![6, 39, -1, 0], ![61, -8, 0, 0], ![41, -41, 0, 0], ![47, -16, -17, 0],
    ![58, 0, 0, 0], ![61, -10, -1, 0], ![54, 5, -2, 0], ![25, 30, -3, 0],
    ![62, -14, 0, 0], ![57, 1, -1, 0], ![52, 7, -3, 0], ![59, -2, 0, 0], ![54, 3, -4, 0],
    ![45, 7, -11, 0], ![46, -39, -1, 0], ![54, 6, -1, 0], ![62, -13, 0, 0],
    ![59, -26, -2, 0], ![12, 37, -1, 0], ![57, -14, -8, 0], ![58, -2, -2, 0],
    ![59, -3, -1, 0], ![54, -1, -7, 0], ![44, -40, -1, 0], ![56, 3, -1, 0],
    ![59, -6, -3, 0], ![40, 21, -1, 0], ![61, -12, -2, 0], ![62, -12, 0, 0],
    ![23, -44, 0, 0], ![46, 15, -2, 0], ![45, 16, -2, 0]]

theorem candidate12Delta488InitialBlock105_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 105
        candidate12Delta488InitialBlock105 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 106 entry in the finite verification table. -/
def candidate12Delta488InitialBlock106 : Fin 32 → (Fin 4 → ℤ) :=
  ![![60, -4, 0, 0], ![47, 14, -2, 0], ![60, -13, -4, 0], ![61, -20, -2, 0],
    ![58, -29, -1, 0], ![59, -28, 0, 0], ![52, 9, -1, 0], ![27, 30, -1, 0],
    ![48, 13, -2, 0], ![46, 15, -1, -1], ![60, -9, -3, 0], ![53, 6, -3, 0],
    ![62, -11, 0, 0], ![43, 18, -2, 0], ![0, 41, -1, 0], ![55, 4, -2, 0],
    ![60, -5, -1, 0], ![61, -24, 0, 0], ![53, 7, -2, 0], ![39, -42, 0, 0],
    ![52, -35, -3, 0], ![27, -44, 0, 0], ![62, -15, -1, 0], ![54, -34, -1, 0],
    ![62, -17, -1, 0], ![61, -8, -1, 0], ![47, -39, 0, 0], ![62, -14, -1, 0],
    ![51, -21, -14, 0], ![61, -15, -3, 0], ![59, -27, -2, 0], ![62, -18, -1, 0]]

theorem candidate12Delta488InitialBlock106_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 106
        candidate12Delta488InitialBlock106 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 107 entry in the finite verification table. -/
def candidate12Delta488InitialBlock107 : Fin 32 → (Fin 4 → ℤ) :=
  ![![59, -1, 0, 0], ![45, -40, 0, 0], ![50, 11, -2, 0], ![61, -6, 0, 0],
    ![62, -13, -1, 0], ![47, 15, -1, 0], ![53, 3, -6, 0], ![59, -2, -1, 0],
    ![60, -6, -2, 0], ![57, 2, -1, 0], ![62, -19, -1, 0], ![41, 20, -2, 0],
    ![57, 1, -2, 0], ![29, -44, 0, 0], ![60, -3, 0, 0], ![57, -1, -3, -1],
    ![38, 23, -1, 0], ![62, -12, -1, 0], ![36, -43, -1, 0], ![52, -36, -1, 0],
    ![54, 6, -2, 0], ![51, 10, -2, 0], ![61, -25, 0, 0], ![45, -40, -2, 0],
    ![62, -9, 0, 0], ![61, -7, -1, 0], ![61, -9, -2, 0], ![60, -4, -1, 0],
    ![59, -29, 0, 0], ![50, 12, -1, 0], ![50, -37, -3, 0], ![56, 4, -1, 0]]

theorem candidate12Delta488InitialBlock107_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 107
        candidate12Delta488InitialBlock107 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 108 entry in the finite verification table. -/
def candidate12Delta488InitialBlock108 : Fin 32 → (Fin 4 → ℤ) :=
  ![![54, 7, -1, 0], ![56, 2, -3, 0], ![62, -11, -1, 0], ![31, 28, -1, 0],
    ![18, 35, -1, 0], ![49, -38, -2, 0], ![60, -19, -5, 0], ![55, 0, -6, 0],
    ![26, 31, -1, 0], ![27, 30, -2, 0], ![61, -5, 0, 0], ![55, -34, 0, 0],
    ![62, -21, -1, 0], ![31, -44, 0, 0], ![62, -15, -2, 0], ![59, -28, -2, 0],
    ![60, -5, -2, 0], ![63, -16, 0, 0], ![63, -15, 0, 0], ![60, -20, -5, 0],
    ![62, -8, 0, 0], ![53, 7, -2, -1], ![58, -29, -3, 0], ![63, -14, 0, 0],
    ![58, -23, -7, 0], ![59, 0, 0, 0], ![55, 5, -2, 0], ![63, -18, 0, 0],
    ![42, -41, -5, 0], ![59, -1, -1, 0], ![58, 1, -1, 0], ![61, -26, 0, 0]]

theorem candidate12Delta488InitialBlock108_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 108
        candidate12Delta488InitialBlock108 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 109 entry in the finite verification table. -/
def candidate12Delta488InitialBlock109 : Fin 32 → (Fin 4 → ℤ) :=
  ![![60, -2, 0, 0], ![52, 10, -1, 0], ![48, -37, -7, 0], ![55, 6, -1, 0],
    ![56, -33, -1, 0], ![53, -36, 0, 0], ![63, -19, 0, 0], ![53, 8, -2, 0],
    ![59, -6, -4, -1], ![59, -2, -2, 0], ![60, -3, -1, 0], ![33, -44, -2, 0],
    ![44, -41, -1, 0], ![63, -12, 0, 0], ![50, 11, -3, 0], ![50, -38, -1, 0],
    ![62, -9, -1, 0], ![23, 32, -3, 0], ![14, 37, -1, 0], ![-15, 44, -2, 0],
    ![62, -7, 0, 0], ![61, -4, 0, 0], ![36, 25, -1, 0], ![59, -30, 0, 0],
    ![61, -7, -2, 0], ![53, 9, -1, 0], ![30, 29, -1, 0], ![59, -4, -3, -1],
    ![-6, 43, -1, 0], ![59, -3, -3, 0], ![63, -11, 0, 0], ![54, 6, -3, 0]]

theorem candidate12Delta488InitialBlock109_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 109
        candidate12Delta488InitialBlock109 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 110 entry in the finite verification table. -/
def candidate12Delta488InitialBlock110 : Fin 32 → (Fin 4 → ℤ) :=
  ![![38, -43, -3, 0], ![55, -34, -2, 0], ![18, 35, -2, 0], ![63, -16, -1, 0],
    ![22, -45, -1, 0], ![61, -5, -1, 0], ![54, 7, -2, 0], ![31, 28, -2, 0],
    ![63, -21, 0, 0], ![47, -40, 0, 0], ![56, 5, -1, 0], ![63, -14, -1, 0],
    ![61, -27, 0, 0], ![62, -8, -1, 0], ![32, 28, 1, -1], ![57, -32, -2, 0],
    ![52, -37, -1, 0], ![11, 38, -2, 0], ![60, -7, -4, 0], ![63, -10, 0, 0],
    ![48, 15, -1, 0], ![54, 8, -1, 0], ![60, -1, 0, 0], ![59, 0, -1, 0], ![62, -6, 0, 0],
    ![49, 14, -1, 0], ![57, -33, 0, 0], ![61, -8, -3, 0], ![46, 15, -4, 0],
    ![60, -2, -1, 0], ![55, -35, 0, 0], ![63, -22, 0, 0]]

theorem candidate12Delta488InitialBlock110_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 110
        candidate12Delta488InitialBlock110 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 111 entry in the finite verification table. -/
def candidate12Delta488InitialBlock111 : Fin 32 → (Fin 4 → ℤ) :=
  ![![59, -1, -2, 0], ![49, 10, -6, 0], ![50, 13, -1, 0], ![63, -12, -1, 0],
    ![61, -3, 0, 0], ![35, -44, 0, 0], ![48, 13, -4, 0], ![55, -32, -6, 0],
    ![44, 19, -1, 0], ![55, 6, -2, 0], ![45, -41, -2, 0], ![61, -10, -4, 0],
    ![63, -9, 0, 0], ![58, 0, -3, 0], ![62, -7, -1, 0], ![51, 12, -1, 0],
    ![59, -25, -6, 0], ![61, -4, -1, 0], ![-22, 45, -1, 0], ![43, -42, 0, 0],
    ![50, 4, -10, 0], ![57, 4, -1, 0], ![59, -31, 0, 0], ![43, 20, -1, 0],
    ![60, -29, -1, 0], ![47, 15, -3, 0], ![63, -23, 0, 0], ![7, 40, -1, 0],
    ![63, -17, -2, 0], ![61, -28, 0, 0], ![63, -15, -2, 0], ![33, 26, -4, 0]]

theorem candidate12Delta488InitialBlock111_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 111
        candidate12Delta488InitialBlock111 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 112 entry in the finite verification table. -/
def candidate12Delta488InitialBlock112 : Fin 32 → (Fin 4 → ℤ) :=
  ![![62, -5, 0, 0], ![58, -32, -1, 0], ![64, -15, 0, 0], ![-11, 44, -2, 0],
    ![30, -45, -1, 0], ![63, -14, -2, 0], ![4, 41, -1, 0], ![47, 13, -5, -1],
    ![64, -14, 0, 0], ![63, -8, 0, 0], ![42, 21, -1, 0], ![63, -10, -1, 0],
    ![34, 27, -1, 0], ![51, 9, -5, 0], ![10, 37, -6, 0], ![25, 32, -2, 0], ![60, 0, 0, 0],
    ![50, 12, -3, 0], ![64, -13, 0, 0], ![62, -6, -1, 0], ![60, -1, -1, 0],
    ![59, 1, -1, 0], ![24, 33, -1, 0], ![61, -2, 0, 0], ![20, 35, -1, 0],
    ![63, -24, 0, 0], ![62, -9, -2, -1], ![59, 0, -2, 0], ![54, 8, -2, 0],
    ![37, -44, 0, 0], ![46, 17, -2, 0], ![63, -12, -2, 0]]

theorem candidate12Delta488InitialBlock112_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 112
        candidate12Delta488InitialBlock112 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 113 entry in the finite verification table. -/
def candidate12Delta488InitialBlock113 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, -12, 0, 0], ![61, -3, -1, 0], ![-16, 45, -1, 0], ![61, -6, -3, 0],
    ![58, 3, -1, 0], ![63, -9, -1, 0], ![32, -45, -3, 0], ![57, -34, 0, 0],
    ![32, -45, -1, 0], ![59, -1, -3, 0], ![63, -7, 0, 0], ![59, -4, -5, 0],
    ![62, -4, 0, 0], ![59, -12, -8, 0], ![54, 9, -1, 0], ![13, 36, -6, 0],
    ![44, 19, -2, 0], ![60, -30, -1, 0], ![64, -11, 0, 0], ![64, -16, -1, 0],
    ![64, -17, -1, 0], ![55, -36, 0, 0], ![64, -15, -1, 0], ![51, 12, -2, 0],
    ![-22, 45, -3, 0], ![59, -32, 0, 0], ![16, 37, -1, 0], ![57, 4, -2, 0],
    ![63, -25, 0, 0], ![64, -14, -1, 0], ![48, 13, -5, 0], ![43, 20, -2, 0]]

theorem candidate12Delta488InitialBlock113_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 113
        candidate12Delta488InitialBlock113 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 114 entry in the finite verification table. -/
def candidate12Delta488InitialBlock114 : Fin 32 → (Fin 4 → ℤ) :=
  ![![30, 30, 1, -1], ![57, 5, -1, 0], ![64, -19, -1, 0], ![63, -8, -1, 0],
    ![50, -39, -3, 0], ![49, 15, -1, 0], ![51, -39, 0, 0], ![57, 2, -4, 0],
    ![64, -10, 0, 0], ![63, -10, -2, 0], ![42, -43, -1, 0], ![55, 8, -1, 0],
    ![-2, 43, -1, 0], ![61, -5, -3, 0], ![61, -1, 0, 0], ![63, -6, 0, 0],
    ![60, -4, -4, 0], ![13, 38, -2, 0], ![62, -27, -1, 0], ![43, -43, -2, -1],
    ![34, -45, -1, 0], ![61, -2, -1, 0], ![63, -23, -2, 0], ![59, 2, -1, 0],
    ![60, -1, -2, 0], ![57, 1, -5, 0], ![59, 1, -2, 0], ![39, 24, -1, 0], ![62, -3, 0, 0],
    ![39, -44, 0, 0], ![55, -35, -4, 0], ![39, -44, -2, 0]]

theorem candidate12Delta488InitialBlock114_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 114
        candidate12Delta488InitialBlock114 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 115 entry in the finite verification table. -/
def candidate12Delta488InitialBlock115 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, -21, -1, 0], ![57, -34, -2, 0], ![64, -9, 0, 0], ![63, -26, 0, 0],
    ![61, -3, -2, 0], ![63, -7, -1, 0], ![-4, 43, -3, 0], ![55, -36, -2, 0],
    ![58, -9, -9, 0], ![62, -4, -1, 0], ![64, -11, -1, 0], ![61, -30, 0, 0],
    ![56, 7, -1, 0], ![58, 4, -1, 0], ![60, -31, -1, 0], ![19, 36, -1, 0],
    ![64, -15, -2, 0], ![65, -16, 0, 0], ![65, -17, 0, 0], ![63, -24, -2, 0],
    ![65, -15, 0, 0], ![53, 11, -1, 0], ![54, 9, -2, 0], ![65, -18, 0, 0],
    ![63, -5, 0, 0], ![39, -44, -4, 0], ![10, 39, -3, 0], ![65, -14, 0, 0],
    ![48, -41, -1, 0], ![63, -16, -4, 0], ![38, 25, -1, 0], ![40, -44, -1, 0]]

theorem candidate12Delta488InitialBlock115_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 115
        candidate12Delta488InitialBlock115 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 116 entry in the finite verification table. -/
def candidate12Delta488InitialBlock116 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, -8, 0, 0], ![64, -10, -1, 0], ![60, -3, -4, 0], ![63, -8, -2, 0],
    ![64, -13, -2, 0], ![29, -46, -2, 0], ![65, -13, 0, 0], ![27, -46, 0, 0],
    ![36, -45, -1, 0], ![61, 0, 0, 0], ![50, -39, -5, 0], ![63, -6, -1, 0],
    ![48, 16, -2, 0], ![65, -20, 0, 0], ![63, -27, 0, 0], ![40, -44, -3, 0],
    ![62, -2, 0, 0], ![57, 6, -1, 0], ![58, -33, -3, 0], ![58, -34, -1, 0],
    ![60, 0, -2, 0], ![65, -12, 0, 0], ![52, -39, -1, 0], ![56, -36, -1, 0],
    ![-14, 45, -3, 0], ![61, -2, -2, 0], ![62, -3, -1, 0], ![29, -46, 0, 0],
    ![64, -9, -1, 0], ![59, 3, -1, 0], ![65, -21, 0, 0], ![35, -20, -26, 0]]

theorem candidate12Delta488InitialBlock116_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 116
        candidate12Delta488InitialBlock116 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 117 entry in the finite verification table. -/
def candidate12Delta488InitialBlock117 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 43, -1, 0], ![-9, 44, -4, 0], ![64, -7, 0, 0], ![39, 24, -2, 0],
    ![62, -16, -6, 0], ![63, -4, 0, 0], ![63, -7, -2, 0], ![9, 40, -2, 0],
    ![65, -11, 0, 0], ![65, -15, -1, 0], ![49, -41, 0, 0], ![64, -24, -1, 0],
    ![62, -4, -2, 0], ![61, -3, -3, 0], ![56, 5, -4, 0], ![60, -32, -1, 0],
    ![57, -35, -2, 0], ![51, -40, 0, 0], ![62, -5, -2, -1], ![65, -22, 0, 0],
    ![62, -29, -1, 0], ![63, -5, -1, 0], ![48, 17, -1, 0], ![31, -46, 0, 0],
    ![50, 15, -1, 0], ![63, -26, -2, 0], ![58, 5, -1, 0], ![64, -8, -1, 0],
    ![16, 37, -3, 0], ![63, -28, 0, 0], ![26, 33, -1, 0], ![65, -10, 0, 0]]

theorem candidate12Delta488InitialBlock117_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 117
        candidate12Delta488InitialBlock117 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 118 entry in the finite verification table. -/
def candidate12Delta488InitialBlock118 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, -10, -2, 0], ![61, -6, -5, 0], ![28, 31, -3, 0], ![56, 8, -1, 0],
    ![46, 19, -1, 0], ![63, -17, -5, 0], ![38, 25, -2, 0], ![45, 18, -4, 0],
    ![62, -1, 0, 0], ![61, 0, -1, 0], ![52, 13, -1, 0], ![59, -34, 0, 0],
    ![65, -23, 0, 0], ![57, -36, 0, 0], ![64, -21, -3, 0], ![62, -2, -1, 0],
    ![36, 27, -1, 0], ![60, 2, -1, 0], ![-8, 45, -1, 0], ![51, -40, -2, 0],
    ![60, 1, -2, 0], ![57, 5, -3, 0], ![63, -3, 0, 0], ![64, -12, -3, 0],
    ![64, -14, -3, -1], ![53, 12, -1, 0], ![65, -9, 0, 0], ![33, -46, 0, 0],
    ![64, -9, -2, 0], ![49, 15, -3, 0], ![64, -7, -1, 0], ![65, -16, -2, 0]]

theorem candidate12Delta488InitialBlock118_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 118
        candidate12Delta488InitialBlock118 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 119 entry in the finite verification table. -/
def candidate12Delta488InitialBlock119 : Fin 32 → (Fin 4 → ℤ) :=
  ![![48, -41, -5, 0], ![65, -11, -1, 0], ![44, 21, -1, 0], ![63, -4, -1, 0],
    ![66, -16, 0, 0], ![57, 7, -1, 0], ![2, 41, -6, 0], ![59, 4, -1, 0], ![66, -15, 0, 0],
    ![65, -24, 0, 0], ![52, 11, -4, 0], ![62, -30, -1, 0], ![54, 11, -1, 0],
    ![65, -14, -2, 0], ![55, 9, -2, 0], ![55, -38, 0, 0], ![66, -14, 0, 0],
    ![64, -26, -1, 0], ![64, -5, 0, 0], ![65, -20, -2, 0], ![60, -33, -1, 0],
    ![43, -44, 0, 0], ![22, 35, -2, 0], ![43, 22, -1, 0], ![63, -5, -2, 0],
    ![65, -8, 0, 0], ![65, -13, -2, 0], ![52, 12, -3, 0], ![66, -13, 0, 0],
    ![35, -46, -2, 0], ![65, -18, -2, -1], ![35, 28, -1, 0]]

theorem candidate12Delta488InitialBlock119_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 119
        candidate12Delta488InitialBlock119 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 120 entry in the finite verification table. -/
def candidate12Delta488InitialBlock120 : Fin 32 → (Fin 4 → ℤ) :=
  ![![14, 39, -1, 0], ![-15, 46, -2, 0], ![46, -43, -1, 0], ![55, 10, -1, 0],
    ![62, 0, 0, 0], ![64, -6, -1, 0], ![24, -47, -1, 0], ![35, -46, 0, 0],
    ![62, -1, -1, 0], ![61, 1, -1, 0], ![65, -25, 0, 0], ![63, -2, 0, 0],
    ![66, -12, 0, 0], ![53, 11, -3, 0], ![26, -47, -1, 0], ![61, 0, -2, 0],
    ![42, 23, -1, 0], ![64, -11, -3, -1], ![-6, 45, -1, 0], ![64, -24, -3, 0],
    ![62, -2, -2, 0], ![63, -3, -1, 0], ![40, -45, -3, 0], ![61, -30, -4, 0],
    ![60, 3, -1, 0], ![66, -16, -1, 0], ![59, -35, 0, 0], ![66, -18, -1, 0],
    ![65, -7, 0, 0], ![55, -38, -2, 0], ![56, 9, -1, 0], ![49, -42, 0, 0]]

theorem candidate12Delta488InitialBlock120_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 120
        candidate12Delta488InitialBlock120 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 121 entry in the finite verification table. -/
def candidate12Delta488InitialBlock121 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, -4, 0, 0], ![33, 28, -4, 0], ![66, -19, -1, 0], ![44, -44, -1, 0],
    ![56, -38, 1, -1], ![65, -15, -3, 0], ![57, -37, 0, 0], ![63, -30, 0, 0],
    ![62, -3, -3, 0], ![50, 16, -1, 0], ![60, -31, -5, 0], ![37, 24, -6, 0],
    ![65, -23, -2, 0], ![51, 15, -1, 0], ![61, -33, 0, 0], ![65, -26, 0, 0],
    ![64, -5, -1, 0], ![53, -40, 0, 0], ![34, 29, -1, 0], ![61, -2, -4, 0],
    ![66, -13, -1, 0], ![59, 5, -1, 0], ![30, -47, -1, 0], ![55, 9, -2, -1],
    ![66, -10, 0, 0], ![65, -10, -2, 0], ![63, -7, -4, 0], ![37, -46, 0, 0],
    ![66, -21, -1, 0], ![57, 8, -1, 0], ![14, 39, -2, 0], ![-17, 46, -4, 0]]

theorem candidate12Delta488InitialBlock121_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 121
        candidate12Delta488InitialBlock121 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 122 entry in the finite verification table. -/
def candidate12Delta488InitialBlock122 : Fin 32 → (Fin 4 → ℤ) :=
  ![![63, -29, -2, 0], ![53, 13, -1, 0], ![47, -43, -2, 0], ![65, -6, 0, 0],
    ![63, -1, 0, 0], ![62, 0, -1, 0], ![61, -5, -6, 0], ![64, -28, -1, 0],
    ![64, -6, -2, 0], ![61, -15, -9, 0], ![30, 29, -6, 0], ![63, -2, -1, 0],
    ![26, 33, -3, 0], ![45, -44, 0, 0], ![40, 25, -1, 0], ![66, -22, -1, 0],
    ![61, 1, -2, 0], ![54, 12, -1, 0], ![64, -3, 0, 0], ![7, 42, -1, 0], ![66, -9, 0, 0],
    ![47, 18, -3, 0], ![10, 41, -1, 0], ![53, -40, -2, 0], ![67, -17, 0, 0],
    ![67, -16, 0, 0], ![66, -11, -1, 0], ![67, -18, 0, 0], ![64, -13, -5, 0],
    ![45, 15, -9, 0], ![67, -15, 0, 0], ![64, -4, -1, 0]]

theorem candidate12Delta488InitialBlock122_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 122
        candidate12Delta488InitialBlock122 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 123 entry in the finite verification table. -/
def candidate12Delta488InitialBlock123 : Fin 32 → (Fin 4 → ℤ) :=
  ![![58, 7, -1, 0], ![1, 42, -6, 0], ![67, -19, 0, 0], ![60, 4, -1, 0],
    ![66, -14, -2, 0], ![55, 11, -1, 0], ![66, -23, -1, 0], ![67, -14, 0, 0],
    ![56, 9, -2, 0], ![33, 30, -1, 0], ![48, -43, -1, 0], ![45, 20, -3, 0],
    ![52, -41, -1, 0], ![67, -20, 0, 0], ![65, -5, 0, 0], ![29, 32, -2, 0],
    ![53, 12, -2, -1], ![63, -4, -3, 0], ![66, -13, -2, 0], ![66, -10, -1, 0],
    ![66, -8, 0, 0], ![63, -30, -2, 0], ![20, 33, -9, 0], ![61, -34, 0, 0],
    ![64, -29, -1, 0], ![58, -36, -3, 0], ![34, 29, -2, 0], ![57, 6, -4, 0],
    ![67, -21, 0, 0], ![56, 10, -1, 0], ![34, -47, -1, 0], ![65, -10, -3, 0]]

theorem candidate12Delta488InitialBlock123_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 123
        candidate12Delta488InitialBlock123 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 124 entry in the finite verification table. -/
def candidate12Delta488InitialBlock124 : Fin 32 → (Fin 4 → ℤ) :=
  ![![52, 14, -2, 0], ![63, 0, 0, 0], ![14, 39, -3, 0], ![57, -38, 0, 0],
    ![66, -12, -2, 0], ![67, -12, 0, 0], ![62, 1, -1, 0], ![59, 6, -1, 0],
    ![64, -2, 0, 0], ![65, -26, -2, 0], ![60, -35, -1, 0], ![50, -42, -3, 0],
    ![58, -37, -1, 0], ![67, -17, -1, 0], ![60, -5, -8, 0], ![67, -22, 0, 0],
    ![66, -9, -1, 0], ![63, -2, -2, 0], ![64, -3, -1, 0], ![51, -42, 0, 0],
    ![0, 43, -5, 0], ![61, 3, -1, 0], ![59, -31, -8, 0], ![25, 34, -3, 0],
    ![66, -7, 0, 0], ![57, 9, -1, 0], ![67, -11, 0, 0], ![23, -48, -2, 0],
    ![38, 27, -1, 0], ![65, -4, 0, 0], ![53, -41, 0, 0], ![67, -14, -1, 0]]

theorem candidate12Delta488InitialBlock124_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 124
        candidate12Delta488InitialBlock124 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 125 entry in the finite verification table. -/
def candidate12Delta488InitialBlock125 : Fin 32 → (Fin 4 → ℤ) :=
  ![![66, -25, -1, 0], ![63, -32, 0, 0], ![54, -39, -5, 0], ![58, 6, -3, 0],
    ![52, 15, -1, 0], ![63, -3, -3, 0], ![67, -23, 0, 0], ![59, -36, -2, 0],
    ![48, 19, -1, 0], ![-21, 47, -2, -1], ![-2, 45, -1, 0], ![23, 36, -1, 0],
    ![60, 4, -2, 0], ![47, -44, 0, 0], ![56, -39, -1, 0], ![17, 38, -3, 0],
    ![55, 11, -2, 0], ![66, -8, -1, 0], ![60, 5, -1, 0], ![67, -10, 0, 0],
    ![66, -10, -2, 0], ![57, -38, -2, 0], ![65, -29, 0, 0], ![27, 34, -1, 0],
    ![56, 9, -3, 0], ![55, -40, 0, 0], ![54, 13, -1, 0], ![41, -46, 0, 0],
    ![16, 38, -3, -1], ![39, 26, -2, 0], ![64, -5, -3, 0], ![67, -12, -1, 0]]

theorem candidate12Delta488InitialBlock125_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 125
        candidate12Delta488InitialBlock125 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 126 entry in the finite verification table. -/
def candidate12Delta488InitialBlock126 : Fin 32 → (Fin 4 → ℤ) :=
  ![![66, -6, 0, 0], ![67, -24, 0, 0], ![64, -1, 0, 0], ![63, 0, -1, 0], ![61, -35, 0, 0],
    ![65, -6, -2, 0], ![48, -43, -5, 0], ![41, 24, -3, 0], ![56, 10, -2, 0],
    ![27, -48, 0, 0], ![-16, 47, -3, 0], ![62, 2, -1, 0], ![6, 43, -1, 0],
    ![59, 5, -3, 0], ![68, -17, 0, 0], ![15, 24, -22, 0], ![65, -3, 0, 0],
    ![59, 6, -2, 0], ![45, -45, 0, 0], ![54, 10, -5, 0], ![66, -23, -3, 0],
    ![67, -11, -1, 0], ![68, -15, 0, 0], ![67, -20, -2, 0], ![64, -3, -2, 0],
    ![29, -48, 0, 0], ![50, -43, -1, 0], ![60, -36, -1, 0], ![54, 11, -4, 0],
    ![65, -4, -1, 0], ![61, 3, -2, 0], ![42, -46, -1, 0]]

theorem candidate12Delta488InitialBlock126_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 126
        candidate12Delta488InitialBlock126 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 127 entry in the finite verification table. -/
def candidate12Delta488InitialBlock127 : Fin 32 → (Fin 4 → ℤ) :=
  ![![68, -14, 0, 0], ![61, 4, -1, 0], ![56, -13, -15, 0], ![31, 32, -1, 0],
    ![63, -33, 0, 0], ![65, -7, -3, 0], ![64, -31, -1, 0], ![58, -38, -1, 0],
    ![40, 25, -3, 0], ![35, 28, -4, 0], ![66, -27, -1, 0], ![65, -30, 0, 0],
    ![66, -5, 0, 0], ![49, 18, -2, 0], ![68, -13, 0, 0], ![67, -10, -1, 0],
    ![54, -41, -1, 0], ![67, -8, 0, 0], ![65, -5, -2, 0], ![15, 40, -1, 0],
    ![66, -8, -2, 0], ![67, -22, -2, 0], ![63, -3, -4, 0], ![31, -48, -6, 0],
    ![-10, 47, -1, 0], ![57, 10, -1, 0], ![36, 29, -1, 0], ![-25, 48, -2, 0],
    ![60, 5, -2, 0], ![27, 34, -2, 0], ![53, -41, -4, 0], ![66, -6, -1, 0]]

theorem candidate12Delta488InitialBlock127_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 127
        candidate12Delta488InitialBlock127 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 128 entry in the finite verification table. -/
def candidate12Delta488InitialBlock128 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, 0, 0, 0], ![19, 38, -2, 0], ![22, 37, -1, 0], ![67, -26, 0, 0],
    ![64, -1, -1, 0], ![63, 1, -1, 0], ![54, 13, -2, 0], ![65, -2, 0, 0],
    ![54, -39, -7, 0], ![67, -17, -3, 0], ![51, -43, 0, 0], ![63, 0, -2, 0],
    ![58, 4, -6, 0], ![67, -9, -1, 0], ![68, -15, -1, 0], ![53, -42, 0, 0],
    ![64, -2, -2, 0], ![33, -48, 0, 0], ![16, 39, -3, 0], ![68, -20, -1, 0],
    ![62, 3, -1, 0], ![61, -36, 0, 0], ![67, -7, 0, 0], ![52, 16, -1, 0],
    ![-2, 45, -3, 0], ![68, -14, -1, 0], ![66, -7, -2, 0], ![57, 8, -3, -1],
    ![66, -4, 0, 0], ![53, 15, -1, 0], ![46, -45, -3, 0], ![59, -38, 0, 0]]

theorem candidate12Delta488InitialBlock128_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 128
        candidate12Delta488InitialBlock128 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 129 entry in the finite verification table. -/
def candidate12Delta488InitialBlock129 : Fin 32 → (Fin 4 → ℤ) :=
  ![![68, -21, -1, 0], ![45, 22, -2, 0], ![54, -41, -3, 0], ![64, -32, -1, 0],
    ![65, -31, 0, 0], ![55, -40, -4, 0], ![42, 25, -1, 0], ![54, 14, -1, 0],
    ![68, -13, -1, 0], ![66, -16, -5, 0], ![67, -27, 0, 0], ![63, -34, 0, 0],
    ![66, -5, -1, 0], ![61, 3, -3, 0], ![44, 21, -5, 0], ![67, -8, -1, 0],
    ![68, -10, 0, 0], ![61, 5, -1, 0], ![66, -15, -5, 0], ![15, 40, -2, 0],
    ![-8, 47, -1, 0], ![55, 13, -1, 0], ![38, 27, -3, 0], ![59, 8, -1, 0],
    ![44, 23, -2, 0], ![35, -48, 0, 0], ![62, -35, -1, 0], ![68, -12, -1, 0],
    ![50, 17, -3, 0], ![65, -30, -2, 0], ![40, 25, -4, 0], ![67, -6, 0, 0]]

theorem candidate12Delta488InitialBlock129_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 129
        candidate12Delta488InitialBlock129 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 130 entry in the finite verification table. -/
def candidate12Delta488InitialBlock130 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, 43, -1, 0], ![67, -27, 0, -1], ![65, -1, 0, 0], ![64, 0, -1, 0],
    ![66, -29, -1, 0], ![57, 10, -2, 0], ![69, -17, 0, 0], ![69, -18, 0, 0],
    ![66, -10, -4, 0], ![69, -16, 0, 0], ![26, 35, -2, 0], ![63, 2, -1, 0],
    ![69, -19, 0, 0], ![63, -32, -4, 0], ![68, -9, 0, 0], ![67, -18, -4, 0],
    ![66, -3, 0, 0], ![47, 20, -3, 0], ![68, -11, -1, 0], ![43, 24, -2, 0],
    ![24, -49, -1, 0], ![69, -20, 0, 0], ![20, 35, -8, 0], ![35, -48, -6, 0],
    ![26, -49, -1, 0], ![63, 0, -3, 0], ![-10, 47, -3, 0], ![69, -14, 0, 0],
    ![60, 7, -1, 0], ![66, -4, -1, 0], ![14, 41, -1, 0], ![68, -24, -1, 0]]

theorem candidate12Delta488InitialBlock130_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 130
        candidate12Delta488InitialBlock130 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 131 entry in the finite verification table. -/
def candidate12Delta488InitialBlock131 : Fin 32 → (Fin 4 → ℤ) :=
  ![![46, 21, -3, 0], ![65, -32, 0, 0], ![69, -21, 0, 0], ![62, 2, -3, 0],
    ![64, -33, -1, 0], ![45, -46, -2, 0], ![50, 15, -6, 0], ![43, -47, -2, -1],
    ![34, 31, -1, 0], ![37, -48, 0, 0], ![69, -13, 0, 0], ![67, -14, -4, 0],
    ![67, -5, 0, 0], ![68, -10, -1, 0], ![42, -47, -1, 0], ![65, -4, -3, 0],
    ![68, -8, 0, 0], ![63, -34, -2, 0], ![66, -5, -2, 0], ![69, -22, 0, 0],
    ![54, 14, -2, 0], ![65, -10, -6, 0], ![63, -35, 0, 0], ![58, 10, -1, 0],
    ![30, -49, -1, 0], ![35, 30, -2, 0], ![66, -6, -2, -1], ![61, 4, -3, 0],
    ![68, -25, -1, 0], ![69, -12, 0, 0], ![59, -39, 0, 0], ![67, -6, -1, 0]]

theorem candidate12Delta488InitialBlock131_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 131
        candidate12Delta488InitialBlock131 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 132 entry in the finite verification table. -/
def candidate12Delta488InitialBlock132 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, -12, -8, 0], ![65, 0, 0, 0], ![55, 13, -2, 0], ![59, 8, -2, 0],
    ![67, -29, 0, 0], ![51, -44, 0, 0], ![64, 1, -1, 0], ![68, -16, -3, 0],
    ![66, -2, 0, 0], ![69, -15, -1, 0], ![44, 23, -3, 0], ![46, -46, -1, 0],
    ![68, -9, -1, 0], ![60, 5, -3, -1], ![52, 17, -1, 0], ![51, 18, -1, 0],
    ![68, -15, -3, 0], ![53, 16, -1, 0], ![66, -3, -1, 0], ![55, -42, 0, 0],
    ![69, -11, 0, 0], ![63, 3, -1, 0], ![68, -7, 0, 0], ![57, 10, -3, 0],
    ![54, 15, -1, 0], ![67, -9, -3, 0], ![67, -7, -2, 0], ![39, 28, -1, 0],
    ![64, -17, -9, 0], ![67, -4, 0, 0], ![-20, 49, -1, 0], ![51, -44, -2, 0]]

theorem candidate12Delta488InitialBlock132_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 132
        candidate12Delta488InitialBlock132 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 133 entry in the finite verification table. -/
def candidate12Delta488InitialBlock133 : Fin 32 → (Fin 4 → ℤ) :=
  ![![62, 2, -3, -1], ![69, -24, 0, 0], ![65, -33, 0, 0], ![55, 14, -1, 0],
    ![66, -4, -2, 0], ![69, -13, -1, 0], ![61, -37, -2, 0], ![65, -30, -4, 0],
    ![60, 7, -2, 0], ![64, -34, -1, 0], ![48, 21, -1, 0], ![60, 4, -5, 0],
    ![62, 4, -2, 0], ![67, -5, -1, 0], ![66, -31, -1, 0], ![69, -10, 0, 0],
    ![68, -10, -2, 0], ![55, 10, -6, 0], ![57, -41, 0, 0], ![-27, 48, -6, 0],
    ![58, 9, -3, 0], ![29, 34, -2, 0], ![-18, 49, -1, 0], ![67, -30, 0, 0],
    ![28, 35, -1, 0], ![69, -12, -1, 0], ![69, -17, -2, 0], ![47, 22, -1, 0],
    ![20, 39, -1, 0], ![67, -8, -3, 0], ![69, -25, 0, 0], ![69, -16, -2, 0]]

theorem candidate12Delta488InitialBlock133_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 133
        candidate12Delta488InitialBlock133 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 134 entry in the finite verification table. -/
def candidate12Delta488InitialBlock134 : Fin 32 → (Fin 4 → ℤ) :=
  ![![68, -6, 0, 0], ![-1, 46, -2, 0], ![68, -27, -1, 0], ![61, -38, 0, 0],
    ![66, -1, 0, 0], ![63, -36, 0, 0], ![64, -23, -9, 0], ![17, 40, -2, 0],
    ![69, -15, -2, 0], ![35, 30, -3, 0], ![38, 29, -1, 0], ![66, -2, -1, 0],
    ![70, -15, 0, 0], ![64, 2, -1, 0], ![69, -9, 0, 0], ![68, -24, -3, 0],
    ![46, 23, -1, 0], ![69, -11, -1, 0], ![67, -3, 0, 0], ![59, 6, -5, 0],
    ![50, -45, -1, 0], ![69, -14, -2, 0], ![68, -7, -1, 0], ![66, -30, -3, 0],
    ![70, -14, 0, 0], ![63, 1, -3, -1], ![66, -3, -2, 0], ![64, 0, -3, 0],
    ![58, 11, -1, 0], ![61, 7, -1, 0], ![57, -41, -2, 0], ![69, -26, 0, 0]]

theorem candidate12Delta488InitialBlock134_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 134
        candidate12Delta488InitialBlock134 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 135 entry in the finite verification table. -/
def candidate12Delta488InitialBlock135 : Fin 32 → (Fin 4 → ℤ) :=
  ![![63, 3, -2, 0], ![59, -40, 0, 0], ![59, 9, -2, 0], ![63, 4, -1, 0],
    ![36, -49, -1, 0], ![63, 2, -3, 0], ![32, 33, -1, 0], ![65, -34, 0, 0],
    ![70, -13, 0, 0], ![45, 24, -1, 0], ![68, -25, -3, 0], ![68, -28, -1, 0],
    ![0, 0, -38, 0], ![69, -10, -1, 0], ![68, -5, 0, 0], ![33, 32, -2, 0],
    ![69, -23, -2, 0], ![69, -8, 0, 0], ![64, -35, -1, 0], ![52, -44, -3, 0],
    ![67, -5, -2, 0], ![41, -48, -4, 0], ![50, -45, -3, 0], ![59, 10, -1, 0],
    ![70, -17, -1, 0], ![27, -50, -2, 0], ![70, -19, -1, 0], ![69, -12, -2, 0],
    ![70, -12, 0, 0], ![53, -44, 0, 0], ![-14, 49, -1, 0], ![21, -50, -8, 0]]

theorem candidate12Delta488InitialBlock135_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 135
        candidate12Delta488InitialBlock135 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 136 entry in the finite verification table. -/
def candidate12Delta488InitialBlock136 : Fin 32 → (Fin 4 → ℤ) :=
  ![![56, 13, -2, 0], ![68, -6, -1, 0], ![34, 31, -3, 0], ![23, 38, -1, 0],
    ![66, 0, 0, 0], ![35, 24, -12, 0], ![55, -43, 0, 0], ![62, 6, -1, 0],
    ![66, -1, -1, 0], ![65, 1, -1, 0], ![66, -7, -5, 0], ![67, -2, 0, 0],
    ![70, -21, -1, 0], ![69, -9, -1, 0], ![40, 27, -3, 0], ![65, 0, -2, 0],
    ![58, -41, -1, 0], ![67, -6, -3, 0], ![64, 1, -2, -1], ![70, -14, -1, 0],
    ![70, -11, 0, 0], ![67, -3, -1, 0], ![60, 9, -1, 0], ![25, -50, 0, 0],
    ![69, -7, 0, 0], ![65, -4, -5, 0], ![68, -9, -3, 0], ![49, -46, 0, 0],
    ![68, -7, -2, 0], ![65, -1, -3, 0], ![46, 23, -2, 0], ![57, -42, 0, 0]]

theorem candidate12Delta488InitialBlock136_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 136
        candidate12Delta488InitialBlock136 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 137 entry in the finite verification table. -/
def candidate12Delta488InitialBlock137 : Fin 32 → (Fin 4 → ℤ) :=
  ![![68, -4, 0, 0], ![56, 14, -1, 0], ![69, -25, -2, 0], ![61, 6, -3, 0],
    ![70, -13, -1, 0], ![63, 3, -2, -1], ![62, -37, -3, 0], ![29, -50, 0, 0],
    ![66, -33, -1, 0], ![67, -32, 0, 0], ![61, 7, -2, 0], ![31, 34, -1, 0],
    ![68, -27, -3, 0], ![69, -28, 0, 0], ![70, -23, -1, 0], ![63, 4, -2, 0],
    ![70, -10, 0, 0], ![69, -8, -1, 0], ![-4, 47, -3, 0], ![62, -38, -1, 0],
    ![36, 31, -1, 0], ![63, 5, -1, 0], ![70, -17, -2, 0], ![45, 24, -2, 0],
    ![42, 14, -16, 0], ![61, 8, -1, 0], ![6, 45, -1, 0], ![71, -18, 0, 0],
    ![71, -17, 0, 0], ![67, -9, -5, 0], ![71, -19, 0, 0], ![64, -36, -1, 0]]

theorem candidate12Delta488InitialBlock137_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 137
        candidate12Delta488InitialBlock137 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 138 entry in the finite verification table. -/
def candidate12Delta488InitialBlock138 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, 43, -1, 0], ![71, -16, 0, 0], ![47, -47, 0, 0], ![69, -6, 0, 0],
    ![64, -35, -3, 0], ![71, -20, 0, 0], ![70, -15, -2, 0], ![60, -40, -1, 0],
    ![67, -1, 0, 0], ![66, 0, -1, 0], ![71, -15, 0, 0], ![56, -32, -15, 0],
    ![42, 27, -1, 0], ![69, -16, -4, 0], ![47, -47, -2, 0], ![67, -2, -1, 0],
    ![70, -9, 0, 0], ![65, 2, -1, 0], ![70, -11, -1, 0], ![68, -28, -3, 0],
    ![40, -49, -1, 0], ![-25, 50, -2, 0], ![68, -3, 0, 0], ![71, -14, 0, 0],
    ![53, 17, -2, 0], ![69, -7, -1, 0], ![69, -29, 0, 0], ![15, 42, -1, 0],
    ![54, 16, -2, 0], ![59, 11, -1, 0], ![67, -3, -2, 0], ![71, -22, 0, 0]]

theorem candidate12Delta488InitialBlock138_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 138
        candidate12Delta488InitialBlock138 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 139 entry in the finite verification table. -/
def candidate12Delta488InitialBlock139 : Fin 32 → (Fin 4 → ℤ) :=
  ![![62, 7, -1, 0], ![63, -36, -4, 0], ![59, -39, -6, 0], ![68, -4, -1, 0],
    ![64, 3, -2, 0], ![53, 14, -6, 0], ![-10, 49, -1, 0], ![64, 4, -1, 0],
    ![71, -13, 0, 0], ![35, -50, -2, 0], ![68, -9, -4, 0], ![66, -34, -1, 0],
    ![58, 8, -6, 0], ![-21, 50, -2, 0], ![52, -45, -3, 0], ![63, -38, 0, 0],
    ![56, 14, -2, 0], ![41, 20, -12, 0], ![69, -5, 0, 0], ![71, -18, -1, 0],
    ![70, -8, 0, 0], ![71, -17, -1, 0], ![48, -47, -1, 0], ![69, -8, -2, 0],
    ![68, -5, -2, 0], ![45, -48, 0, 0], ![53, -45, 0, 0], ![35, -50, 0, 0],
    ![70, -12, -2, 0], ![71, -12, 0, 0], ![68, -31, -1, 0], ![70, -26, -1, 0]]

theorem candidate12Delta488InitialBlock139_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 139
        candidate12Delta488InitialBlock139 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 140 entry in the finite verification table. -/
def candidate12Delta488InitialBlock140 : Fin 32 → (Fin 4 → ℤ) :=
  ![![57, 13, -2, 0], ![61, -40, 0, 0], ![63, 5, -2, 0], ![55, 12, -6, 0],
    ![0, 46, -3, -1], ![69, -6, -1, 0], ![54, 17, -1, 0], ![51, -46, 0, 0],
    ![52, 19, -1, 0], ![67, 0, 0, 0], ![-2, 47, -3, 0], ![69, -30, 0, 0],
    ![70, -15, -3, 0], ![67, -1, -1, 0], ![66, 1, -1, 0], ![51, 20, -1, 0],
    ![68, -2, 0, 0], ![69, -12, -4, 0], ![22, 37, -6, 0], ![71, -14, -1, 0],
    ![56, 15, -1, 0], ![68, -6, -3, 0], ![71, -11, 0, 0], ![63, 2, -5, 0],
    ![42, -49, -1, 0], ![61, 9, -1, 0], ![68, -3, -1, 0], ![70, -14, -3, 0],
    ![70, -7, 0, 0], ![65, 3, -1, 0], ![69, -25, -4, 0], ![55, -44, -2, 0]]

theorem candidate12Delta488InitialBlock140_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 140
        candidate12Delta488InitialBlock140 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 141 entry in the finite verification table. -/
def candidate12Delta488InitialBlock141 : Fin 32 → (Fin 4 → ℤ) :=
  ![![69, -7, -2, 0], ![57, 14, -1, 0], ![70, -27, -1, 0], ![1, 46, -4, 0],
    ![71, -25, 0, 0], ![69, -4, 0, 0], ![-8, 49, -1, 0], ![37, -50, 0, 0],
    ![44, 25, -3, 0], ![49, 22, -1, 0], ![64, 3, -2, -1], ![67, -34, 0, 0],
    ![60, -41, -1, 0], ![63, -38, -2, 0], ![34, 33, -1, 0], ![50, -46, -5, 0],
    ![60, 8, -4, 0], ![25, 38, -1, 0], ![58, 13, -1, 0], ![71, -10, 0, 0],
    ![64, 4, -2, 0], ![69, -5, -1, 0], ![69, -29, -2, 0], ![68, -32, -1, 0],
    ![72, -18, 0, 0], ![55, 15, -3, 0], ![72, -17, 0, 0], ![71, -12, -1, 0],
    ![48, 23, -1, 0], ![62, 8, -1, 0], ![30, 35, -2, 0], ![67, -8, -6, 0]]

theorem candidate12Delta488InitialBlock141_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 141
        candidate12Delta488InitialBlock141 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 142 entry in the finite verification table. -/
def candidate12Delta488InitialBlock142 : Fin 32 → (Fin 4 → ℤ) :=
  ![![72, -16, 0, 0], ![29, 36, -1, 0], ![48, -47, -5, 0], ![71, -26, 0, 0],
    ![54, -45, -1, 0], ![70, -12, -3, 0], ![71, -15, -2, 0], ![59, 12, -1, 0],
    ![70, -6, 0, 0], ![70, -28, -1, 0], ![72, -15, 0, 0], ![69, -10, -4, 0],
    ![14, 43, -1, 0], ![69, -6, -2, 0], ![68, -1, 0, 0], ![67, 0, -1, 0],
    ![68, -28, -5, -1], ![47, -48, 0, 0], ![70, -25, -3, 0], ![47, 24, -1, 0],
    ![71, -9, 0, 0], ![68, -2, -1, 0], ![70, -9, -2, 0], ![66, 2, -1, 0],
    ![72, -14, 0, 0], ![63, 6, -2, 0], ![66, 1, -2, 0], ![39, -50, 0, 0], ![69, -3, 0, 0],
    ![35, 30, -6, 0], ![70, -7, -1, 0], ![51, 20, -2, 0]]

theorem candidate12Delta488InitialBlock142_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 142
        candidate12Delta488InitialBlock142 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 143 entry in the finite verification table. -/
def candidate12Delta488InitialBlock143 : Fin 32 → (Fin 4 → ℤ) :=
  ![![60, 11, -1, 0], ![59, -42, -2, 0], ![32, -51, -1, 0], ![39, 29, -2, -1],
    ![44, -49, -1, 0], ![63, 7, -1, 0], ![71, -27, 0, 0], ![23, 38, -4, 0],
    ![-24, 51, -1, 0], ![69, -4, -1, 0], ![72, -13, 0, 0], ![51, 18, -5, 0],
    ![64, 0, -6, 0], ![65, 4, -1, 0], ![46, 25, -1, 0], ![65, 2, -3, 0], ![40, 29, -2, 0],
    ![72, -18, -1, 0], ![67, -35, 0, 0], ![71, -10, -1, 0], ![72, -17, -1, 0],
    ![71, -18, -3, 0], ![26, -52, -3, -1], ![72, -20, -1, 0], ![70, -5, 0, 0],
    ![71, -8, 0, 0], ![34, 33, -2, 0], ![53, -46, 0, 0], ![70, -8, -2, 0],
    ![61, 10, -1, 0], ![69, -5, -2, 0], ![71, -12, -2, 0]]

theorem candidate12Delta488InitialBlock143_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 143
        candidate12Delta488InitialBlock143 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 144 entry in the finite verification table. -/
def candidate12Delta488InitialBlock144 : Fin 32 → (Fin 4 → ℤ) :=
  ![![72, -12, 0, 0], ![59, 11, -3, 0], ![34, -51, -1, 0], ![54, 18, -1, 0],
    ![56, 12, -6, 0], ![57, -44, 0, 0], ![72, -15, -1, 0], ![21, 40, -2, 0],
    ![38, 31, -1, 0], ![65, -37, -2, -1], ![-12, 49, -5, 0], ![70, -6, -1, 0],
    ![24, 39, -1, 0], ![71, -28, 0, 0], ![51, -47, 0, 0], ![3, 46, -4, 0], ![68, 0, 0, 0],
    ![64, 6, -1, 0], ![28, 37, -1, 0], ![66, -2, -5, 0], ![68, -1, -1, 0],
    ![67, 1, -1, 0], ![34, 31, -6, 0], ![69, -2, 0, 0], ![69, -31, -2, 0],
    ![67, -6, -6, 0], ![72, -11, 0, 0], ![67, 0, -2, 0], ![68, -9, -6, 0],
    ![60, 10, -3, 0], ![62, 9, -1, 0], ![27, 34, -8, 0]]

theorem candidate12Delta488InitialBlock144_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 144
        candidate12Delta488InitialBlock144 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 145 entry in the finite verification table. -/
def candidate12Delta488InitialBlock145 : Fin 32 → (Fin 4 → ℤ) :=
  ![![68, -2, -2, 0], ![69, -3, -1, 0], ![71, -7, 0, 0], ![65, -38, 0, 0],
    ![66, 3, -1, 0], ![62, 0, -9, 0], ![20, 41, -1, 0], ![59, -42, -4, 0],
    ![72, -13, -1, 0], ![63, -40, 0, 0], ![36, -51, -1, 0], ![57, -44, -2, 0],
    ![70, -4, 0, 0], ![63, 6, -3, 0], ![52, 19, -3, 0], ![64, -4, -9, 0],
    ![44, 27, -1, 0], ![49, -48, 0, 0], ![10, 45, -1, 0], ![72, -24, -1, 0],
    ![63, 7, -2, 0], ![59, 13, -1, 0], ![69, -33, 0, 0], ![73, -18, 0, 0],
    ![72, -10, 0, 0], ![71, -10, -2, 0], ![73, -17, 0, 0], ![71, -8, -1, 0],
    ![70, -5, -1, 0], ![73, -20, 0, 0], ![64, -39, -1, 0], ![72, -12, -1, 0]]

theorem candidate12Delta488InitialBlock145_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 145
        candidate12Delta488InitialBlock145 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 146 entry in the finite verification table. -/
def candidate12Delta488InitialBlock146 : Fin 32 → (Fin 4 → ℤ) :=
  ![![50, 21, -3, 0], ![73, -16, 0, 0], ![67, -36, 0, -1], ![63, 8, -1, 0],
    ![4, 47, -1, 0], ![69, -9, -5, 0], ![73, -21, 0, 0], ![57, 14, -3, 0],
    ![56, -45, -1, 0], ![70, -8, -3, 0], ![71, -27, -2, 0], ![60, 12, -1, 0],
    ![73, -15, 0, 0], ![61, 10, -2, 0], ![52, -47, -1, 0], ![71, -6, 0, 0],
    ![62, -41, -1, 0], ![66, -36, -3, 0], ![68, -33, -3, 0], ![73, -22, 0, 0],
    ![70, -6, -2, 0], ![57, -19, -19, 0], ![69, -1, 0, 0], ![68, 0, -1, 0],
    ![72, -14, -2, 0], ![43, -50, -2, 0], ![72, -9, 0, 0], ![73, -14, 0, 0],
    ![71, -9, -2, 0], ![69, -2, -1, 0], ![70, -29, -3, 0], ![67, 2, -1, 0]]

theorem candidate12Delta488InitialBlock146_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 146
        candidate12Delta488InitialBlock146 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 147 entry in the finite verification table. -/
def candidate12Delta488InitialBlock147 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, 43, -1, 0], ![62, 8, -3, 0], ![67, 1, -2, 0], ![63, -40, -2, 0],
    ![70, -3, 0, 0], ![71, -7, -1, 0], ![57, 15, -2, 0], ![71, -30, 0, 0],
    ![59, 7, -8, 0], ![72, -26, -1, 0], ![62, 5, -6, 0], ![23, 40, -1, 0],
    ![64, 7, -1, 0], ![67, 0, -3, 0], ![73, -13, 0, 0], ![71, -28, -2, 0],
    ![52, -47, -3, 0], ![70, -4, -1, 0], ![66, 3, -2, 0], ![65, 0, -6, 0],
    ![-14, 51, -1, 0], ![66, 4, -1, 0], ![56, -45, -3, 0], ![69, -34, 0, 0],
    ![60, 10, -4, 0], ![73, -24, 0, 0], ![68, -35, -1, 0], ![59, 14, 1, -1],
    ![65, -39, 0, 0], ![27, -52, 0, 0], ![57, -45, 0, 0], ![17, 42, -3, 0]]

theorem candidate12Delta488InitialBlock147_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 147
        candidate12Delta488InitialBlock147 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 148 entry in the finite verification table. -/
def candidate12Delta488InitialBlock148 : Fin 32 → (Fin 4 → ℤ) :=
  ![![71, -5, 0, 0], ![61, -42, -2, 0], ![42, 29, -1, 0], ![62, 10, -1, 0],
    ![54, 19, -1, 0], ![73, -12, 0, 0], ![56, 17, -1, 0], ![67, -36, -2, 0],
    ![64, -39, -3, 0], ![73, -15, -1, 0], ![72, -27, -1, 0], ![70, -30, -3, 0],
    ![67, -37, 0, 0], ![57, 16, -1, 0], ![70, -6, -2, -1], ![19, 42, -1, 0],
    ![65, 5, -2, 0], ![68, -34, -3, 0], ![73, -25, 0, 0], ![71, -6, -1, 0],
    ![48, -49, -1, 0], ![59, -44, 0, 0], ![-2, 49, -1, 0], ![65, -36, -6, 0],
    ![58, 15, -1, 0], ![69, 0, 0, 0], ![71, -31, 0, 0], ![64, -40, -1, 0],
    ![72, -9, -1, 0], ![69, -1, -1, 0], ![68, 1, -1, 0], ![51, 22, -1, 0]]

theorem candidate12Delta488InitialBlock148_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 148
        candidate12Delta488InitialBlock148 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 149 entry in the finite verification table. -/
def candidate12Delta488InitialBlock149 : Fin 32 → (Fin 4 → ℤ) :=
  ![![70, -2, 0, 0], ![72, -14, -3, 0], ![57, -45, -2, 0], ![70, -6, -3, 0],
    ![68, 0, -2, 0], ![63, 9, -1, 0], ![-16, 51, -3, 0], ![45, -50, 0, 0],
    ![-12, 51, -1, 0], ![69, -2, -2, 0], ![72, -7, 0, 0], ![51, -48, -2, 0],
    ![28, 37, -3, 0], ![33, -52, 0, 0], ![71, -7, -2, 0], ![73, -26, 0, 0],
    ![50, 23, -1, 0], ![41, 30, -1, 0], ![68, -1, -3, 0], ![73, -20, -2, 0],
    ![58, 13, -4, 0], ![71, -4, 0, 0], ![61, 11, -2, 0], ![62, -42, -1, 0],
    ![74, -18, 0, 0], ![35, -52, -4, 0], ![60, 13, -1, 0], ![-27, 52, -2, 0],
    ![74, -17, 0, 0], ![-7, 50, -2, 0], ![72, -19, -4, 0], ![73, -10, 0, 0]]

theorem candidate12Delta488InitialBlock149_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 149
        candidate12Delta488InitialBlock149 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 150 entry in the finite verification table. -/
def candidate12Delta488InitialBlock150 : Fin 32 → (Fin 4 → ℤ) :=
  ![![26, 39, -1, 0], ![37, 28, -9, 0], ![49, -49, 0, 0], ![72, -8, -1, 0],
    ![74, -16, 0, 0], ![71, -5, -1, 0], ![54, -47, -1, 0], ![-29, 22, -36, 0],
    ![70, -33, -1, 0], ![69, -34, -2, 0], ![66, 5, -1, 0], ![64, 8, -1, 0],
    ![73, -15, -2, 0], ![35, -52, 0, 0], ![22, 41, -1, 0], ![46, -50, -1, 0],
    ![74, -15, 0, 0], ![71, -32, 0, 0], ![30, 37, -1, 0], ![15, 44, -1, 0],
    ![58, -45, -1, 0], ![55, 18, -2, 0], ![54, 19, -2, 0], ![52, -48, -1, 0],
    ![72, -6, 0, 0], ![65, -40, 0, 0], ![60, 1, -12, 0], ![53, 20, -2, 0],
    ![55, 15, -6, 0], ![71, -6, -2, 0], ![48, 25, -1, 0], ![67, -38, 0, 0]]

theorem candidate12Delta488InitialBlock150_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 150
        candidate12Delta488InitialBlock150 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 151 entry in the finite verification table. -/
def candidate12Delta488InitialBlock151 : Fin 32 → (Fin 4 → ℤ) :=
  ![![70, -1, 0, 0], ![69, 0, -1, 0], ![73, -9, 0, 0], ![37, -52, -2, 0],
    ![40, 31, -1, 0], ![65, 5, -3, 0], ![68, -3, -5, 0], ![70, -2, -1, 0],
    ![56, 14, -6, 0], ![68, 2, -1, 0], ![69, -1, -2, 0], ![-9, 50, -4, 0],
    ![62, 11, -1, 0], ![73, -27, 0, -1], ![71, -3, 0, 0], ![66, -38, -3, 0],
    ![72, -14, -4, 0], ![51, 22, -2, 0], ![74, -19, -1, 0], ![63, -42, 0, 0],
    ![74, -13, 0, 0], ![73, -28, 0, 0], ![66, -39, -1, 0], ![68, 0, -3, 0],
    ![74, -17, -1, 0], ![59, 14, -2, 0], ![55, -47, 0, 0], ![57, -46, 0, 0],
    ![74, -21, -1, 0], ![71, -7, -3, 0], ![73, -25, -2, 0], ![67, 4, -1, 0]]

theorem candidate12Delta488InitialBlock151_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 151
        candidate12Delta488InitialBlock151 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 152 entry in the finite verification table. -/
def candidate12Delta488InitialBlock152 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, 2, -24, 0], ![73, -10, -1, 0], ![50, 23, -2, 0], ![54, -46, -7, 0],
    ![34, 35, -1, 0], ![69, -36, 0, 0], ![58, -45, -3, 0], ![74, -22, -1, 0],
    ![54, 18, -4, 0], ![73, -8, 0, 0], ![72, -5, 0, 0], ![63, 10, -1, 0],
    ![74, -12, 0, 0], ![35, 34, -2, 0], ![74, -15, -1, 0], ![45, 26, -4, 0],
    ![68, -37, -1, 0], ![58, 16, -1, 0], ![64, 7, -3, 0], ![73, -19, -3, -1],
    ![69, -3, -4, 0], ![73, -15, -3, 0], ![74, -23, -1, 0], ![49, 24, -2, 0],
    ![72, -17, -5, 0], ![73, -26, -2, 0], ![44, -51, -1, 0], ![39, 32, -1, 0],
    ![46, 27, -1, 0], ![72, -6, -1, 0], ![73, -29, 0, 0], ![74, -14, -1, 0]]

theorem candidate12Delta488InitialBlock152_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 152
        candidate12Delta488InitialBlock152 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 153 entry in the finite verification table. -/
def candidate12Delta488InitialBlock153 : Fin 32 → (Fin 4 → ℤ) :=
  ![![28, -53, -1, 0], ![31, 36, -3, 0], ![62, -43, -1, 0], ![66, 6, -1, 0],
    ![70, 0, 0, 0], ![39, -52, 0, 0], ![24, 27, -20, 0], ![73, -14, -3, 0],
    ![74, -11, 0, 0], ![69, 1, -1, 0], ![70, -33, -3, 0], ![71, -2, 0, 0],
    ![30, -53, -1, 0], ![61, -44, 0, 0], ![64, 9, -1, 0], ![69, 0, -2, 0],
    ![48, 25, -2, 0], ![65, -38, -6, 0], ![74, -19, -2, 0], ![53, 20, -3, 0],
    ![73, -7, 0, 0], ![71, -3, -1, 0], ![67, -39, 0, 0], ![11, 46, -1, 0],
    ![68, 3, -1, 0], ![71, -3, 0, -1], ![75, -19, 0, 0], ![75, -18, 0, 0],
    ![52, 21, -3, 0], ![75, -20, 0, 0], ![62, 11, -2, 0], ![65, 6, -3, 0]]

theorem candidate12Delta488InitialBlock153_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 153
        candidate12Delta488InitialBlock153 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 154 entry in the finite verification table. -/
def candidate12Delta488InitialBlock154 : Fin 32 → (Fin 4 → ℤ) :=
  ![![72, -4, 0, 0], ![61, 13, -1, 0], ![18, 43, -2, 0], ![73, -18, -4, 0],
    ![75, -21, 0, 0], ![63, 8, -4, 0], ![56, -47, -1, 0], ![71, -4, -2, 0],
    ![74, -10, 0, 0], ![75, -16, 0, 0], ![70, -35, -1, 0], ![73, -30, 0, 0],
    ![73, -8, 0, -1], ![73, -8, -1, 0], ![34, -53, -3, 0], ![75, -22, 0, 0],
    ![72, -5, -1, 0], ![66, -40, -1, 0], ![69, -37, 0, 0], ![69, -36, -2, 0],
    ![70, -8, -6, 0], ![67, 5, -1, 0], ![75, -15, 0, 0], ![49, -50, 0, 0],
    ![56, 18, -2, 0], ![62, 12, -1, 0], ![-24, 53, -1, 0], ![74, -26, -1, 0],
    ![34, -53, -1, 0], ![41, -52, 0, 0], ![75, -23, 0, 0], ![-1, 49, -2, -1]]

theorem candidate12Delta488InitialBlock154_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 154
        candidate12Delta488InitialBlock154 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 155 entry in the finite verification table. -/
def candidate12Delta488InitialBlock155 : Fin 32 → (Fin 4 → ℤ) :=
  ![![62, -43, -3, 0], ![68, -38, -1, 0], ![20, 41, -5, 0], ![73, -6, 0, 0],
    ![52, -49, -1, 0], ![-3, 50, -2, 0], ![68, -37, -3, 0], ![75, -14, 0, 0],
    ![60, -45, -1, 0], ![72, -26, -5, 0], ![74, -11, -1, 0], ![72, -32, -1, 0],
    ![71, -1, 0, 0], ![70, 0, -1, 0], ![73, -9, -2, 0], ![49, 24, -3, 0],
    ![59, 15, -2, 0], ![75, -24, 0, 0], ![72, -7, -2, -1], ![71, -2, -1, 0],
    ![-6, 51, -1, 0], ![69, 2, -1, 0], ![70, -1, -2, 0], ![75, -18, -1, 0],
    ![69, 1, -2, 0], ![73, -7, -1, 0], ![72, -3, 0, 0], ![61, 12, -3, 0],
    ![75, -13, 0, 0], ![75, -17, -1, 0], ![24, 41, -1, 0], ![5, 48, -2, 0]]

theorem candidate12Delta488InitialBlock155_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 155
        candidate12Delta488InitialBlock155 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 156 entry in the finite verification table. -/
def candidate12Delta488InitialBlock156 : Fin 32 → (Fin 4 → ℤ) :=
  ![![66, 7, -1, 0], ![55, -48, 0, 0], ![-20, 53, -1, 0], ![69, 0, -3, 0],
    ![42, 29, -4, 0], ![65, -10, -13, 0], ![72, -9, -4, 0], ![59, -46, 0, 0],
    ![75, -25, 0, 0], ![57, 18, -1, 0], ![40, 31, -3, 0], ![68, 4, -1, 0],
    ![54, 19, -4, 0], ![68, 2, -3, 0], ![71, -35, 0, 0], ![69, -6, -7, 0],
    ![70, -17, -9, 0], ![67, -40, 0, 0], ![54, 21, -1, 0], ![45, 28, -2, 0],
    ![74, -8, 0, 0], ![75, -12, 0, 0], ![73, -5, 0, 0], ![59, 16, -1, 0],
    ![69, -15, -10, 0], ![71, -4, -3, 0], ![32, 37, -1, 0], ![33, 36, -2, 0],
    ![72, -5, -2, 0], ![43, -52, 0, 0], ![69, -37, -2, 0], ![65, -42, 0, 0]]

theorem candidate12Delta488InitialBlock156_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 156
        candidate12Delta488InitialBlock156 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 157 entry in the finite verification table. -/
def candidate12Delta488InitialBlock157 : Fin 32 → (Fin 4 → ℤ) :=
  ![![20, 43, -1, 0], ![71, -34, -2, 0], ![61, -45, 0, 0], ![75, -26, 0, 0],
    ![60, 15, -1, 0], ![67, 4, -3, 0], ![67, 5, -2, 0], ![75, -14, -1, 0],
    ![70, -35, -3, 0], ![73, -6, -1, 0], ![53, -49, -2, 0], ![43, 29, -2, -1],
    ![52, 23, -1, 0], ![73, -30, -2, 0], ![10, 45, -6, 0], ![67, 6, -1, 0],
    ![74, -9, -1, 0], ![71, 0, 0, 0], ![75, -11, 0, 0], ![17, 44, -2, 0],
    ![70, -6, -6, 0], ![71, -1, -1, 0], ![70, 1, -1, 0], ![75, -20, -2, 0],
    ![72, -2, 0, 0], ![65, 9, -1, 0], ![74, -25, -3, 0], ![51, -50, 0, 0],
    ![70, 0, -2, 0], ![75, -13, -1, 0], ![76, -19, 0, 0], ![51, 24, -1, 0]]

theorem candidate12Delta488InitialBlock157_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 157
        candidate12Delta488InitialBlock157 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 158 entry in the finite verification table. -/
def candidate12Delta488InitialBlock158 : Fin 32 → (Fin 4 → ℤ) :=
  ![![74, -7, 0, 0], ![71, -2, -2, 0], ![75, -27, 0, 0], ![29, 38, -3, 0],
    ![74, -29, -1, 0], ![69, 3, -1, 0], ![76, -17, 0, 0], ![58, -46, -5, 0],
    ![42, 31, -1, 0], ![51, -50, -2, 0], ![62, 13, -1, 0], ![56, -48, -1, 0],
    ![66, 5, -4, 0], ![73, -4, 0, 0], ![58, -47, -1, 0], ![70, -26, -9, 0],
    ![76, -16, 0, 0], ![55, 12, -11, 0], ![66, 7, -2, 0], ![75, -10, 0, 0],
    ![72, -4, -2, 0], ![71, -36, 0, 0], ![50, 25, -1, 0], ![75, -12, -1, 0],
    ![36, 35, -1, 0], ![74, -8, -1, 0], ![75, -15, -2, 0], ![65, -40, -6, 0],
    ![70, -37, -1, 0], ![73, -5, -1, 0], ![76, -15, 0, 0], ![55, 20, -2, 0]]

theorem candidate12Delta488InitialBlock158_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 158
        candidate12Delta488InitialBlock158 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 159 entry in the finite verification table. -/
def candidate12Delta488InitialBlock159 : Fin 32 → (Fin 4 → ℤ) :=
  ![![40, -53, -1, 0], ![66, 8, -1, 0], ![68, 5, -1, 0], ![63, 12, -1, 0],
    ![75, -22, -2, -1], ![75, -28, 0, 0], ![54, 21, -2, 0], ![73, -8, -3, 0],
    ![64, 10, -2, 0], ![43, 30, -2, 0], ![73, -33, 0, 0], ![31, 38, -1, 0],
    ![74, -15, -4, 0], ![75, -14, -2, 0], ![72, -5, -3, 0], ![27, -54, 0, 0],
    ![74, -6, 0, 0], ![49, 26, -1, 0], ![56, 17, -5, 0], ![29, -54, 0, 0],
    ![62, 11, -4, 0], ![75, -11, -1, 0], ![73, -17, -6, 0], ![59, 16, -1, -1],
    ![75, -9, 0, 0], ![45, -52, -4, 0], ![72, -1, 0, 0], ![71, 0, -1, 0],
    ![38, 33, -3, 0], ![76, -18, -1, 0], ![73, -29, -4, 0], ![31, -54, 0, 0]]

theorem candidate12Delta488InitialBlock159_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 159
        candidate12Delta488InitialBlock159 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 160 entry in the finite verification table. -/
def candidate12Delta488InitialBlock160 : Fin 32 → (Fin 4 → ℤ) :=
  ![![64, 11, -1, 0], ![57, -48, 0, 0], ![69, -37, -4, 0], ![70, 2, -1, 0],
    ![76, -17, -1, 0], ![62, 12, -3, 0], ![76, -13, 0, 0], ![15, 44, -5, 0],
    ![73, -3, 0, 0], ![76, -22, -1, 0], ![72, -33, -3, 0], ![72, -8, -5, 0],
    ![75, -29, 0, 0], ![67, 7, -1, 0], ![71, -7, -6, 0], ![76, -16, -1, 0],
    ![48, 27, -1, 0], ![75, -26, -2, 0], ![73, -9, -4, 0], ![33, -54, 0, 0],
    ![44, 29, -3, 0], ![73, -4, -1, 0], ![76, -23, -1, 0], ![75, -10, -1, 0],
    ![24, 41, -3, 0], ![69, 4, -1, 0], ![42, 31, -2, 0], ![61, -46, 0, 0],
    ![42, -53, -1, 0], ![39, 32, -4, 0], ![76, -15, -1, 0], ![60, 16, -1, 0]]

theorem candidate12Delta488InitialBlock160_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 160
        candidate12Delta488InitialBlock160 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 161 entry in the finite verification table. -/
def candidate12Delta488InitialBlock161 : Fin 32 → (Fin 4 → ℤ) :=
  ![![76, -12, 0, 0], ![75, -8, 0, 0], ![72, -35, -1, 0], ![27, 40, -2, 0],
    ![74, -5, 0, 0], ![75, -15, -3, 0], ![60, 13, -5, 0], ![73, -34, 0, 0],
    ![36, 35, -2, 0], ![73, -14, -6, 0], ![73, -5, -2, 0], ![70, -38, -1, 0],
    ![-16, 53, -3, 0], ![61, 15, -1, 0], ![75, -27, -2, 0], ![35, -54, 0, 0],
    ![67, -41, -2, 0], ![76, -14, -1, 0], ![-12, 53, -1, 0], ![47, 28, -1, 0],
    ![68, 5, -2, 0], ![47, -52, 0, 0], ![40, 33, -1, 0], ![75, -30, 0, 0],
    ![50, -51, -3, 0], ![31, 38, -2, 0], ![68, 3, -4, 0], ![37, 34, -3, 0],
    ![76, -25, -1, 0], ![68, 6, -1, 0], ![76, -11, 0, 0], ![62, 14, -1, 0]]

theorem candidate12Delta488InitialBlock161_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 161
        candidate12Delta488InitialBlock161 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 162 entry in the finite verification table. -/
def candidate12Delta488InitialBlock162 : Fin 32 → (Fin 4 → ℤ) :=
  ![![72, 0, 0, 0], ![64, 10, -3, 0], ![10, 47, -3, 0], ![73, -20, -7, 0],
    ![77, -19, 0, 0], ![77, -20, 0, 0], ![66, 9, -1, 0], ![73, -2, 0, 0],
    ![76, -13, -1, 0], ![-23, 54, -2, 0], ![77, -21, 0, 0], ![71, 0, -2, 0],
    ![22, 43, -1, 0], ![-21, 52, -8, 0], ![75, -7, 0, 0], ![75, -28, -2, 0],
    ![72, -2, -2, 0], ![69, -40, 0, 0], ![51, -51, 0, 0], ![77, -22, 0, 0],
    ![70, 3, -1, 0], ![63, 13, -1, 0], ![62, 12, -3, -1], ![19, 44, -2, 0],
    ![75, -17, -4, 0], ![77, -16, 0, 0], ![46, 29, -1, 0], ![15, 46, -1, 0],
    ![74, -4, 0, 0], ![65, 8, -4, 0], ![60, -47, -1, 0], ![48, -52, -1, 0]]

theorem candidate12Delta488InitialBlock162_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 162
        candidate12Delta488InitialBlock162 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 163 entry in the finite verification table. -/
def candidate12Delta488InitialBlock163 : Fin 32 → (Fin 4 → ℤ) :=
  ![![76, -10, 0, 0], ![75, -10, -2, 0], ![57, 19, -2, 0], ![76, -12, -1, 0],
    ![76, -15, -2, 0], ![65, 9, -3, 0], ![75, -31, 0, 0], ![75, -8, -1, 0],
    ![77, -15, 0, 0], ![25, 40, -5, 0], ![34, 37, -1, 0], ![69, 4, -2, 0],
    ![74, -5, -1, 0], ![39, -54, -2, 0], ![24, 41, -4, 0], ![71, -38, 0, 0],
    ![71, -37, -2, 0], ![77, -24, 0, 0], ![76, -27, -1, 0], ![39, 34, -1, 0],
    ![60, 16, -2, 0], ![65, -44, 0, 0], ![75, -15, -4, 0], ![64, -44, -3, 0],
    ![76, -14, -2, 0], ![-9, 52, -4, 0], ![66, -43, -1, 0], ![77, -14, 0, 0],
    ![66, 10, 1, -1], ![73, -5, -3, 0], ![70, -39, -1, 0], ![75, -6, 0, 0]]

theorem candidate12Delta488InitialBlock163_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 163
        candidate12Delta488InitialBlock163 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 164 entry in the finite verification table. -/
def candidate12Delta488InitialBlock164 : Fin 32 → (Fin 4 → ℤ) :=
  ![![72, -4, -4, 0], ![77, -19, -1, 0], ![76, -11, -1, 0], ![76, -20, -3, 0],
    ![74, -6, -2, 0], ![77, -18, -1, 0], ![76, -9, 0, 0], ![47, 28, -2, 0],
    ![74, -33, -1, 0], ![59, -48, 0, 0], ![73, -1, 0, 0], ![72, 0, -1, 0],
    ![68, 5, -3, 0], ![49, -52, 0, 0], ![30, 39, -2, 0], ![-33, 46, -20, 0],
    ![68, 6, -2, 0], ![73, -2, -1, 0], ![77, -13, 0, 0], ![71, 2, -1, 0],
    ![58, 19, -1, 0], ![75, -7, -1, 0], ![28, -55, -1, 0], ![59, 18, -1, 0],
    ![74, -3, 0, 0], ![75, -32, 0, 0], ![56, 21, -1, 0], ![55, -50, 0, 0],
    ![68, 7, -1, 0], ![75, -30, -2, 0], ![60, 17, -1, 0], ![77, -26, 0, 0]]

theorem candidate12Delta488InitialBlock164_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 164
        candidate12Delta488InitialBlock164 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 165 entry in the finite verification table. -/
def candidate12Delta488InitialBlock165 : Fin 32 → (Fin 4 → ℤ) :=
  ![![73, -3, -2, 0], ![15, 46, -2, 0], ![76, -20, -3, -1], ![55, 22, -1, 0],
    ![74, -7, -3, 0], ![74, -4, -1, 0], ![70, 3, -2, 0], ![76, -24, -3, 0],
    ![64, -45, -1, 0], ![70, 4, -1, 0], ![63, 13, -2, 0], ![65, -44, -2, 0],
    ![46, -53, -1, 0], ![77, -12, 0, 0], ![69, -41, 0, 0], ![66, 10, -1, 0],
    ![76, -8, 0, 0], ![55, -50, -2, 0], ![60, 15, -4, 0], ![41, -54, 0, 0],
    ![75, -5, 0, 0], ![37, 35, -1, -1], ![46, -53, -3, 0], ![63, -46, 0, 0],
    ![62, 15, -1, 0], ![33, 38, -1, 0], ![67, -43, 0, 0], ![75, -16, -5, 0],
    ![77, -27, 0, 0], ![77, -14, -1, 0], ![48, 27, -3, 0], ![58, 18, -3, 0]]

theorem candidate12Delta488InitialBlock165_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 165
        candidate12Delta488InitialBlock165 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 166 entry in the finite verification table. -/
def candidate12Delta488InitialBlock166 : Fin 32 → (Fin 4 → ℤ) :=
  ![![73, -35, -2, 0], ![53, 24, -1, 0], ![71, -39, 0, 0], ![74, -34, -1, 0],
    ![69, 5, -2, 0], ![39, 34, -2, 0], ![8, 49, -1, 0], ![75, -6, -1, 0],
    ![44, 30, -2, -1], ![77, -18, -2, 0], ![75, -31, -2, 0], ![63, 14, -1, 0],
    ![77, -11, 0, 0], ![69, 6, -1, 0], ![73, -9, -6, 0], ![65, 10, -3, 0],
    ![78, -18, 0, 0], ![73, 0, 0, 0], ![77, -17, -2, 0], ![23, 42, -4, 0],
    ![70, -39, -3, 0], ![73, -1, -1, 0], ![72, 1, -1, 0], ![74, -6, -3, 0],
    ![74, -2, 0, 0], ![45, 30, -2, 0], ![36, 35, -4, 0], ![74, -7, -3, -1],
    ![-24, 55, -1, 0], ![77, -28, 0, 0], ![76, -7, 0, 0], ![60, -48, -1, 0]]

theorem candidate12Delta488InitialBlock166_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 166
        candidate12Delta488InitialBlock166 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 167 entry in the finite verification table. -/
def candidate12Delta488InitialBlock167 : Fin 32 → (Fin 4 → ℤ) :=
  ![![40, 33, -3, 0], ![76, -30, -1, 0], ![74, -3, -1, 0], ![75, -14, -5, 0],
    ![78, -16, 0, 0], ![71, 3, -1, 0], ![65, -45, 0, 0], ![43, 32, -1, 0],
    ![65, 5, -8, 0], ![68, 6, -3, 0], ![58, 19, -2, 0], ![57, 20, -2, 0],
    ![76, -27, -3, 0], ![75, -4, 0, 0], ![30, -47, -25, 0], ![77, -10, 0, 0],
    ![-22, 55, -1, 0], ![77, -12, -1, 0], ![69, -41, -2, 0], ![73, -34, -4, 0],
    ![78, -15, 0, 0], ![73, -3, -3, 0], ![73, -37, 0, 0], ![76, -8, -1, 0],
    ![59, 15, -6, 0], ![37, 36, -1, 0], ![54, -51, -1, 0], ![75, -32, -2, 0],
    ![70, 4, -2, 0], ![75, -5, -1, 0], ![70, 3, -3, 0], ![68, 8, -1, 0]]

theorem candidate12Delta488InitialBlock167_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 167
        candidate12Delta488InitialBlock167 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 168 entry in the finite verification table. -/
def candidate12Delta488InitialBlock168 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, 43, -1, 0], ![64, -42, -9, 0], ![77, -29, 0, 0], ![73, -36, -2, 0],
    ![66, 10, -2, 0], ![77, -14, -2, 0], ![54, 23, -2, 0], ![75, -10, -4, 0],
    ![78, -14, 0, 0], ![78, -20, -1, 0], ![78, -19, -1, 0], ![75, -34, 0, 0],
    ![78, -21, -1, 0], ![77, -19, -3, 0], ![76, -31, -1, 0], ![69, -42, 0, 0],
    ![76, -6, 0, 0], ![77, -11, -1, 0], ![74, -31, -5, 0], ![78, -22, -1, 0],
    ![71, -38, -4, -1], ![75, -6, -2, 0], ![77, -9, 0, 0], ![57, -50, 0, 0],
    ![78, -17, -1, 0], ![71, -40, 0, 0], ![65, -45, -2, 0], ![75, -30, -4, 0],
    ![74, -1, 0, 0], ![73, 0, -1, 0], ![78, -23, -1, 0], ![64, 12, -3, 0]]

theorem candidate12Delta488InitialBlock168_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 168
        candidate12Delta488InitialBlock168 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 169 entry in the finite verification table. -/
def candidate12Delta488InitialBlock169 : Fin 32 → (Fin 4 → ℤ) :=
  ![![78, -13, 0, 0], ![60, 18, -1, 0], ![-26, 55, -3, 0], ![74, -2, -1, 0],
    ![76, -21, -5, 0], ![67, -44, 0, 0], ![76, -7, -1, 0], ![57, 0, -19, 0],
    ![72, 1, -2, 0], ![61, 17, -1, 0], ![75, -3, 0, 0], ![77, -30, 0, 0],
    ![77, -27, -2, 0], ![69, 7, -1, 0], ![55, -51, 0, 0], ![65, 10, -4, 0],
    ![70, -41, -1, 0], ![57, -50, -2, 0], ![63, -47, 0, 0], ![45, -54, 0, 0],
    ![42, 31, -5, 0], ![77, -10, -1, 0], ![78, -15, -1, 0], ![75, -4, -1, 0],
    ![71, 3, -2, 0], ![72, -6, -7, 0], ![36, 31, -11, 0], ![71, 4, -1, 0],
    ![78, -12, 0, 0], ![71, 2, -3, 0], ![40, -55, -1, 0], ![67, 10, -1, 0]]

theorem candidate12Delta488InitialBlock169_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 169
        candidate12Delta488InitialBlock169 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 170 entry in the finite verification table. -/
def candidate12Delta488InitialBlock170 : Fin 32 → (Fin 4 → ℤ) :=
  ![![78, -25, -1, 0], ![77, -8, 0, 0], ![36, 37, -1, 0], ![73, -38, 0, 0],
    ![76, -8, -2, 0], ![63, 15, -1, 0], ![76, -5, 0, 0], ![29, -56, -2, 0],
    ![68, 6, -4, 0], ![74, -4, -3, 0], ![75, -35, 0, 0], ![78, -14, -1, 0],
    ![75, -5, -2, 0], ![76, -11, -3, -1], ![72, -39, -1, 0], ![31, -56, -6, 0],
    ![60, 17, -3, 0], ![69, -42, -2, 0], ![48, 29, -1, 0], ![7, 50, -1, 0],
    ![66, -45, -1, 0], ![79, -20, 0, 0], ![79, -19, 0, 0], ![78, -26, -1, 0],
    ![79, -21, 0, 0], ![76, -6, -1, 0], ![77, -21, -4, 0], ![79, -18, 0, 0],
    ![78, -11, 0, 0], ![77, -9, -1, 0], ![78, -17, -2, 0], ![79, -22, 0, 0]]

theorem candidate12Delta488InitialBlock170_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 170
        candidate12Delta488InitialBlock170 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 171 entry in the finite verification table. -/
def candidate12Delta488InitialBlock171 : Fin 32 → (Fin 4 → ℤ) :=
  ![![77, -28, -2, -1], ![72, -2, -5, 0], ![-4, 53, -1, 0], ![31, 40, -1, 0],
    ![74, 0, 0, 0], ![76, -26, -5, 0], ![68, 9, -1, 0], ![33, -56, -2, 0],
    ![74, -1, -1, 0], ![73, 1, -1, 0], ![79, -23, 0, 0], ![75, -2, 0, 0],
    ![78, -16, -2, 0], ![77, -13, -3, 0], ![77, -29, -2, 0], ![73, 0, -2, 0],
    ![77, -7, 0, 0], ![79, -16, 0, 0], ![78, -27, -1, 0], ![53, 24, -3, 0],
    ![71, -41, 0, 0], ![75, -3, -1, 0], ![42, -55, -1, 0], ![59, 16, -6, 0],
    ![72, 3, -1, 0], ![79, -24, 0, 0], ![62, -47, -5, 0], ![47, 30, -1, 0],
    ![68, -43, -3, 0], ![47, -54, -2, 0], ![78, -15, -2, 0], ![47, -54, 0, 0]]

theorem candidate12Delta488InitialBlock171_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 171
        candidate12Delta488InitialBlock171 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 172 entry in the finite verification table. -/
def candidate12Delta488InitialBlock172 : Fin 32 → (Fin 4 → ℤ) :=
  ![![76, -4, 0, 0], ![78, -12, -1, 0], ![79, -15, 0, 0], ![49, 28, -2, 0],
    ![48, 27, -5, 0], ![67, 9, -3, 0], ![77, -25, -4, 0], ![75, -4, -2, 0],
    ![74, -3, -3, 0], ![77, -32, 0, 0], ![26, 41, -5, 0], ![77, -12, -3, 0],
    ![79, -25, 0, 0], ![75, -36, 0, 0], ![75, -7, -4, 0], ![35, 38, -1, 0],
    ![76, -5, -1, 0], ![69, 8, -1, 0], ![10, 49, -2, 0], ![79, -20, -1, 0],
    ![73, -39, 0, 0], ![71, 5, -1, 0], ![64, -47, -1, 0], ![79, -14, 0, 0],
    ![40, 35, -1, 0], ![-9, 54, -2, 0], ![73, -5, -6, 0], ![59, -50, 0, 0],
    ![63, 15, -2, 0], ![-17, 54, -6, 0], ![61, -49, 0, 0], ![19, 46, -1, 0]]

theorem candidate12Delta488InitialBlock172_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 172
        candidate12Delta488InitialBlock172 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 173 entry in the finite verification table. -/
def candidate12Delta488InitialBlock173 : Fin 32 → (Fin 4 → ℤ) :=
  ![![-24, 55, -5, 0], ![35, -56, 0, 0], ![78, -11, -1, 0], ![77, -6, 0, 0],
    ![78, -23, -3, 0], ![79, -17, -1, 0], ![75, -35, -2, 0], ![59, 20, -1, 0],
    ![78, -9, 0, 0], ![74, -36, -3, 0], ![58, 21, -1, 0], ![59, 18, -4, 0],
    ![22, 39, -12, 0], ![67, 11, -1, 0], ![78, -13, -2, 0], ![68, 8, -3, 0],
    ![75, -1, 0, 0], ![63, -48, 0, 0], ![32, 39, -3, 0], ![79, -16, -1, 0],
    ![78, -29, -1, 0], ![75, -20, -8, 0], ![62, 17, -1, 0], ![75, -2, -1, 0],
    ![44, -55, -3, 0], ![73, 2, -1, 0], ![74, -1, -2, 0], ![33, 38, -4, 0],
    ![56, 23, -1, 0], ![61, 16, -4, 0], ![76, -3, 0, 0], ![73, -1, -3, -1]]

theorem candidate12Delta488InitialBlock173_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 173
        candidate12Delta488InitialBlock173 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 174 entry in the finite verification table. -/
def candidate12Delta488InitialBlock174 : Fin 32 → (Fin 4 → ℤ) :=
  ![![70, 7, -1, 0], ![37, -56, 0, 0], ![-2, 53, -1, 0], ![63, 16, -1, 0],
    ![20, 45, -3, 0], ![55, -52, 0, 0], ![75, -3, -2, 0], ![78, -10, -1, 0],
    ![65, 13, -2, 0], ![75, -24, -8, 0], ![65, -45, -6, 0], ![76, -4, -1, 0],
    ![-12, 55, -1, 0], ![79, -12, 0, 0], ![66, 11, -3, 0], ![72, 4, -1, 0],
    ![64, -47, -3, 0], ![68, 10, -1, 0], ![44, -55, -5, 0], ![71, -42, 0, 0],
    ![78, -8, 0, 0], ![49, -54, -2, 0], ![52, -53, -3, 0], ![74, -38, -1, 0],
    ![79, -21, -2, 0], ![45, 32, -1, 0], ![77, -5, 0, 0], ![79, -14, -1, 0],
    ![10, 49, -3, 0], ![79, -28, 0, 0], ![54, 25, -1, 0], ![49, 28, -3, 0]]

theorem candidate12Delta488InitialBlock174_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 174
        candidate12Delta488InitialBlock174 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 175 entry in the finite verification table. -/
def candidate12Delta488InitialBlock175 : Fin 32 → (Fin 4 → ℤ) :=
  ![![80, -20, 0, 0], ![79, -18, -2, 0], ![80, -19, 0, 0], ![78, -14, -3, 0],
    ![6, 51, -1, 0], ![77, -9, -2, -1], ![79, -23, -2, 0], ![69, 8, -2, 0],
    ![80, -18, 0, 0], ![73, -40, 0, 0], ![76, -35, -1, 0], ![13, 48, -3, 0],
    ![79, -17, -2, 0], ![77, -6, -1, 0], ![79, -11, 0, 0], ![77, -32, -2, 0],
    ![78, -9, -1, 0], ![67, 10, -3, 0], ![80, -17, 0, 0], ![71, 6, -1, 0],
    ![74, -6, -6, 0], ![79, -13, -1, 0], ![64, 13, -4, 0], ![77, -34, 0, 0],
    ![62, -49, -1, 0], ![75, 0, 0, 0], ![28, -57, -3, 0], ![79, -16, -2, 0],
    ![72, -41, -1, 0], ![75, -1, -1, 0], ![74, 1, -1, 0], ![50, -54, -1, 0]]

theorem candidate12Delta488InitialBlock175_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 175
        candidate12Delta488InitialBlock175 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 176 entry in the finite verification table. -/
def candidate12Delta488InitialBlock176 : Fin 32 → (Fin 4 → ℤ) :=
  ![![76, -2, 0, 0], ![37, 36, -4, 0], ![66, 13, -1, 0], ![51, 26, -4, 0],
    ![78, -7, 0, 0], ![61, 18, -2, 0], ![78, -31, -1, 0], ![67, -46, 0, 0],
    ![68, -45, -1, 0], ![75, -2, -2, 0], ![76, -3, -1, 0], ![75, -3, -2, -1],
    ![78, -16, -4, 0], ![73, 3, -1, 0], ![44, 33, -1, 0], ![70, 6, -3, 0],
    ![52, 27, -1, 0], ![65, 12, -4, 0], ![80, -15, 0, 0], ![79, -10, 0, 0],
    ![78, -10, -2, 0], ![77, -4, 0, 0], ![70, 7, -2, 0], ![-19, 56, -2, 0],
    ![18, 47, -1, 0], ![41, -56, 0, 0], ![75, -35, -4, 0], ![63, 16, -2, 0],
    ![28, -57, -1, 0], ![78, -8, -1, 0], ![78, -28, -3, -1], ![75, -38, 0, 0]]

theorem candidate12Delta488InitialBlock176_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 176
        candidate12Delta488InitialBlock176 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 177 entry in the finite verification table. -/
def candidate12Delta488InitialBlock177 : Fin 32 → (Fin 4 → ℤ) :=
  ![![80, -21, -1, 0], ![79, -20, -3, 0], ![80, -19, -1, 0], ![55, 24, -2, 0],
    ![72, 4, -2, 0], ![77, -5, -1, 0], ![74, -39, -1, 0], ![79, -30, 0, 0],
    ![80, -14, 0, 0], ![80, -18, -1, 0], ![59, -51, 0, 0], ![76, -36, -1, 0],
    ![54, -53, -1, 0], ![79, -18, -3, 0], ![80, -23, -1, 0], ![51, -54, 0, 0],
    ![72, 2, -4, 0], ![78, -9, -1, -1], ![79, -27, -2, 0], ![60, 20, -1, 0],
    ![77, -35, 0, 0], ![79, -11, -1, 0], ![71, -43, 0, 0], ![73, -40, -2, 0],
    ![78, -6, 0, 0], ![79, -17, -3, 0], ![-12, 55, -3, 0], ![62, 18, -1, 0],
    ![79, -9, 0, 0], ![57, -52, 0, 0], ![66, -47, -1, 0], ![3, 52, -2, 0]]

theorem candidate12Delta488InitialBlock177_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 177
        candidate12Delta488InitialBlock177 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 178 entry in the finite verification table. -/
def candidate12Delta488InitialBlock178 : Fin 32 → (Fin 4 → ℤ) :=
  ![![68, 11, -1, 0], ![65, 14, -2, 0], ![80, -13, 0, 0], ![80, -16, -1, 0],
    ![8, 50, -2, -1], ![63, 17, -1, 0], ![76, -1, 0, 0], ![75, 0, -1, 0],
    ![77, -15, -6, 0], ![71, 6, -2, 0], ![69, -45, 0, 0], ![64, -48, -3, 0],
    ![80, -25, -1, 0], ![76, -2, -1, 0], ![78, -7, -1, 0], ![74, 2, -1, 0],
    ![75, -1, -2, 0], ![65, -48, 0, 0], ![79, -31, 0, 0], ![64, 16, -1, 0],
    ![77, -3, 0, 0], ![71, 7, -1, 0], ![80, -15, -1, 0], ![11, 48, -6, 0],
    ![48, -55, -3, 0], ![72, -42, -1, 0], ![66, 13, -2, 0], ![79, -10, -1, 0],
    ![36, -57, -1, 0], ![74, 0, -3, 0], ![-26, 57, -1, 0], ![79, -12, -2, 0]]

theorem candidate12Delta488InitialBlock178_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 178
        candidate12Delta488InitialBlock178 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 179 entry in the finite verification table. -/
def candidate12Delta488InitialBlock179 : Fin 32 → (Fin 4 → ℤ) :=
  ![![80, -12, 0, 0], ![77, -4, -1, 0], ![73, 3, -2, 0], ![61, 18, -3, 0],
    ![80, -20, -2, 0], ![73, 4, -1, 0], ![48, 29, -4, 0], ![11, 50, -1, 0],
    ![78, -33, -1, 0], ![79, -8, 0, 0], ![-12, 53, -9, 0], ![-7, 54, -4, 0],
    ![78, -8, -2, 0], ![81, -20, 0, 0], ![81, -21, 0, 0], ![78, -26, -5, 0],
    ![78, -5, 0, 0], ![79, -20, -4, 0], ![70, 7, -3, 0], ![81, -22, 0, 0],
    ![73, 1, -4, 0], ![77, -36, 0, 0], ![14, 49, -1, 0], ![81, -18, 0, 0],
    ![22, 45, -3, 0], ![49, 30, -1, 0], ![80, -27, -1, 0], ![66, 14, -1, 0],
    ![81, -23, 0, 0], ![17, 47, -2, -1], ![67, -47, 0, 0], ![62, -50, -1, 0]]

theorem candidate12Delta488InitialBlock179_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 179
        candidate12Delta488InitialBlock179 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 180 entry in the finite verification table. -/
def candidate12Delta488InitialBlock180 : Fin 32 → (Fin 4 → ℤ) :=
  ![![28, 43, -1, 0], ![79, -32, 0, 0], ![80, -11, 0, 0], ![78, -6, -1, 0],
    ![42, 35, -1, 0], ![79, -9, -1, 0], ![-22, 57, -1, 0], ![51, 28, -2, 0],
    ![80, -13, -1, 0], ![81, -24, 0, 0], ![64, 15, -3, 0], ![45, 32, -3, 0],
    ![80, -16, -2, 0], ![55, 22, -6, 0], ![70, 9, -1, 0], ![47, 30, -4, 0],
    ![76, 0, 0, 0], ![81, -16, 0, 0], ![24, 45, -1, 0], ![53, -54, 0, 0],
    ![76, -1, -1, 0], ![75, 1, -1, 0], ![75, -19, -10, 0], ![77, -2, 0, 0],
    ![68, 11, -2, 0], ![21, 46, -2, 0], ![79, -7, 0, 0], ![75, 0, -2, 0],
    ![75, -37, -4, 0], ![71, -44, 0, 0], ![78, -7, -2, 0], ![73, -42, 0, 0]]

theorem candidate12Delta488InitialBlock180_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 180
        candidate12Delta488InitialBlock180 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 181 entry in the finite verification table. -/
def candidate12Delta488InitialBlock181 : Fin 32 → (Fin 4 → ℤ) :=
  ![![56, -53, -1, 0], ![77, -3, -1, 0], ![40, -57, -3, 0], ![59, -50, -8, 0],
    ![81, -15, 0, 0], ![71, 6, -3, 0], ![50, -55, -1, 0], ![80, -12, -1, 0],
    ![80, -10, 0, 0], ![79, -10, -2, 0], ![50, 29, -2, 0], ![53, 26, -3, 0],
    ![78, -4, 0, 0], ![81, -20, -1, 0], ![80, -21, -3, 0], ![81, -26, 0, 0],
    ![-6, 55, -1, 0], ![81, -19, -1, 0], ![67, -47, -2, 0], ![79, -8, -1, 0],
    ![79, -33, 0, 0], ![-17, 56, -4, 0], ![66, 13, -2, -1], ![9, 50, -4, 0],
    ![80, -29, -1, 0], ![81, -18, -1, 0], ![77, -37, 0, 0], ![81, -14, 0, 0],
    ![78, -5, -1, 0], ![59, -52, 0, 0], ![65, 15, -2, 0], ![75, -2, -4, 0]]

theorem candidate12Delta488InitialBlock181_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 181
        candidate12Delta488InitialBlock181 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 182 entry in the finite verification table. -/
def candidate12Delta488InitialBlock182 : Fin 32 → (Fin 4 → ℤ) :=
  ![![44, 33, -3, 0], ![75, -40, 0, 0], ![60, 21, -1, 0], ![80, -24, -3, 0],
    ![62, 19, -1, 0], ![81, -17, -1, 0], ![52, 27, -3, 0], ![59, 22, -1, 0],
    ![81, -27, 0, 0], ![78, -9, -3, -1], ![80, -11, -1, 0], ![63, 18, -1, 0],
    ![64, 13, -6, 0], ![77, -5, -3, 0], ![-18, 57, -1, 0], ![79, -6, 0, 0],
    ![58, 23, -1, 0], ![49, 30, -2, 0], ![80, -9, 0, 0], ![47, 32, -1, 0],
    ![78, -6, -2, 0], ![69, 11, -1, 0], ![81, -13, 0, 0], ![59, -52, -2, 0],
    ![77, -31, -6, 0], ![47, -56, 0, 0], ![78, -35, -1, 0], ![80, -16, -3, 0],
    ![72, 5, -3, 0], ![57, 24, -1, 0], ![77, -1, 0, 0], ![76, 0, -1, 0]]

theorem candidate12Delta488InitialBlock182_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 182
        candidate12Delta488InitialBlock182 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 183 entry in the finite verification table. -/
def candidate12Delta488InitialBlock183 : Fin 32 → (Fin 4 → ℤ) :=
  ![![42, -57, -1, 0], ![63, -50, -2, 0], ![68, 9, -5, 0], ![54, -54, -3, 0],
    ![-22, 57, -3, 0], ![81, -28, 0, 0], ![70, 9, -2, 0], ![75, 2, -1, 0],
    ![76, -1, -2, 0], ![81, -15, -1, 0], ![75, 1, -2, 0], ![79, -34, 0, 0],
    ![78, -3, 0, 0], ![61, 19, -3, 0], ![56, 25, -1, 0], ![77, -6, -4, 0],
    ![80, -15, -3, 0], ![80, -10, -1, 0], ![81, -21, -2, 0], ![81, -20, -2, 0],
    ![10, 51, -1, 0], ![81, -12, 0, 0], ![68, 11, -3, 0], ![-11, 56, -2, 0],
    ![66, 15, -1, 0], ![67, -48, 0, 0], ![74, 3, -2, 0], ![70, 10, -1, 0],
    ![82, -20, 0, 0], ![74, 4, -1, 0], ![-16, 57, -1, 0], ![55, -54, 0, 0]]

theorem candidate12Delta488InitialBlock183_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 183
        candidate12Delta488InitialBlock183 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 184 entry in the finite verification table. -/
def candidate12Delta488InitialBlock184 : Fin 32 → (Fin 4 → ℤ) :=
  ![![80, -8, 0, 0], ![81, -14, -1, 0], ![66, -35, -17, 0], ![77, -38, 0, 0],
    ![69, -43, -8, 0], ![-7, 54, -6, 0], ![81, -29, 0, 0], ![81, -24, -2, 0],
    ![79, -5, 0, 0], ![-1, 54, -2, 0], ![40, 37, -1, 0], ![60, -52, -1, 0],
    ![-4, 55, -1, 0], ![55, -54, -2, 0], ![78, -5, -2, 0], ![33, -58, 0, 0],
    ![36, 39, -2, 0], ![76, -14, -9, 0], ![4, 53, -1, 0], ![71, 8, -2, 0],
    ![82, -17, 0, 0], ![73, -1, -7, 0], ![16, 49, -1, 0], ![73, 4, -3, 0],
    ![81, -11, 0, 0], ![78, -36, -1, 0], ![44, -57, -3, 0], ![79, -6, -1, 0],
    ![80, -9, -1, 0], ![81, -13, -1, 0], ![62, 19, -2, 0], ![72, -44, -1, 0]]

theorem candidate12Delta488InitialBlock184_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 184
        candidate12Delta488InitialBlock184 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 185 entry in the finite verification table. -/
def candidate12Delta488InitialBlock185 : Fin 32 → (Fin 4 → ℤ) :=
  ![![2, 53, -3, 0], ![73, 6, -1, 0], ![44, 33, -4, 0], ![35, -58, 0, 0],
    ![82, -16, 0, 0], ![71, 9, -1, 0], ![79, -35, 0, 0], ![49, -56, -2, 0],
    ![81, -24, -2, -1], ![77, 0, 0, 0], ![68, 13, -1, 0], ![81, -30, 0, 0],
    ![60, 19, -5, 0], ![77, -1, -1, 0], ![76, 1, -1, 0], ![49, 30, -3, 0],
    ![78, -2, 0, 0], ![61, 18, -5, 0], ![80, -7, 0, 0], ![80, -32, -1, 0],
    ![76, 0, -2, 0], ![57, 22, -5, 0], ![-14, 57, -1, 0], ![57, 24, -2, 0],
    ![82, -15, 0, 0], ![53, 28, -1, 0], ![78, -3, -1, 0], ![32, -40, -33, 0],
    ![82, -21, -1, 0], ![75, 3, -1, 0], ![58, -53, -3, 0], ![81, -10, 0, 0]]

theorem candidate12Delta488InitialBlock185_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 185
        candidate12Delta488InitialBlock185 =
      true :=
  by decide +kernel

/-- The candidate 12 delta 488 initial block 186 entry in the finite verification table. -/
def candidate12Delta488InitialBlock186 : Fin 32 → (Fin 4 → ℤ) :=
  ![![80, -10, -2, 0], ![77, -19, -9, 0], ![82, -19, -1, 0], ![-9, 56, -2, 0],
    ![72, 7, -2, 0], ![79, -4, 0, 0], ![63, -51, 0, 0], ![80, -12, -3, 0],
    ![56, 25, -2, 0], ![69, 12, -1, 0], ![71, -43, -6, 0], ![80, -8, -1, 0],
    ![30, 43, -1, 0], ![81, -14, -2, 0], ![76, -3, -4, -1], ![81, -18, -3, 0],
    ![82, -14, 0, 0], ![62, 20, -1, 0], ![26, 45, -1, 0], ![72, 8, -1, 0],
    ![81, -31, 0, 0], ![79, -5, -1, 0], ![74, 3, -3, 0], ![65, -50, 0, 0],
    ![82, -17, -1, 0], ![79, -8, -3, 0], ![74, 5, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem candidate12Delta488InitialBlock186_checked :
    periodicTailInitialBlockCheck candidate12Delta488Matrix 5978 186
        candidate12Delta488InitialBlock186 =
      true :=
  by decide +kernel

end Freely290
