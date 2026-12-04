/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Delta385Core

/-! # Generated candidate 32 delta 385 initial

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The candidate 32 delta 385 initial block 000 entry in the finite verification table. -/
def candidate32Delta385InitialBlock000 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![1, -1, 0, 0], ![2, 0, 0, 0],
    ![0, 0, -1, 0], ![2, -1, 0, 0], ![1, -1, -1, 0], ![0, -2, 0, 0], ![3, 0, 0, 0],
    ![2, -1, -1, 0], ![3, -1, 0, 0], ![2, -2, 0, 0], ![0, 0, 0, -1], ![3, 0, -1, 0],
    ![3, -1, -1, 0], ![4, 0, 0, 0], ![3, -2, 0, 0], ![4, -1, 0, 0], ![1, -3, 0, 0],
    ![3, -2, -1, 0], ![4, 0, -1, 0], ![2, -3, 0, 0], ![0, -2, 2, -1], ![4, -2, 0, 0],
    ![5, 0, 0, 0], ![0, 3, -1, 0], ![5, -1, 0, 0], ![2, -2, -2, 0], ![3, -3, -1, 0],
    ![5, 0, -1, 0], ![5, -1, -1, 0]]

theorem candidate32Delta385InitialBlock000_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 0
        candidate32Delta385InitialBlock000 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 001 entry in the finite verification table. -/
def candidate32Delta385InitialBlock001 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, -4, 0, 0], ![5, -2, 0, 0], ![4, -3, 0, 0], ![3, 3, -1, 0], ![6, 0, 0, 0],
    ![2, -4, -1, 0], ![6, -1, 0, 0], ![2, -4, 0, -1], ![5, 2, -1, 0], ![3, -4, 0, 0],
    ![6, -1, -1, 0], ![5, -3, 0, 0], ![6, -2, 0, 0], ![5, -3, -1, 0], ![1, 0, -3, 0],
    ![6, -2, -1, 0], ![4, -4, 0, 0], ![7, 0, 0, 0], ![0, -5, 0, 0], ![7, -1, 0, 0],
    ![4, -3, 0, -1], ![3, -4, -2, 0], ![6, -3, 0, 0], ![7, -1, -1, 0], ![6, -3, -1, 0],
    ![7, -2, 0, 0], ![5, -4, -1, 0], ![3, -5, 0, 0], ![7, -2, -1, 0], ![1, 5, -1, 0],
    ![6, 3, -1, 0], ![4, -2, -3, 0]]

theorem candidate32Delta385InitialBlock001_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 1
        candidate32Delta385InitialBlock001 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 002 entry in the finite verification table. -/
def candidate32Delta385InitialBlock002 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, 0, 0, 0], ![0, -4, -3, 0], ![8, -1, 0, 0], ![7, -3, 0, 0], ![6, -4, 0, 0],
    ![8, 0, -1, 0], ![8, -1, -1, 0], ![0, -6, -1, 0], ![8, -2, 0, 0], ![1, -6, 0, 0],
    ![3, -4, -3, 0], ![5, -5, 0, 0], ![2, -6, 0, 0], ![6, 4, -1, 0], ![0, -1, -4, 0],
    ![8, 2, -1, 0], ![3, -6, -1, 0], ![9, 0, 0, 0], ![8, -3, 0, 0], ![9, -1, 0, 0],
    ![8, -3, -1, 0], ![5, 5, -1, 0], ![6, -5, 0, 0], ![9, -1, -1, 0], ![4, -6, 0, 0],
    ![9, -2, 0, 0], ![8, 3, -1, 0], ![6, -4, 0, -1], ![9, -2, -1, 0], ![7, -4, -2, 0],
    ![7, 0, -3, 0], ![6, 2, -3, 0]]

theorem candidate32Delta385InitialBlock002_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 2
        candidate32Delta385InitialBlock002 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 003 entry in the finite verification table. -/
def candidate32Delta385InitialBlock003 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, -4, 0, 0], ![5, -6, 0, 0], ![0, -7, 0, 0], ![9, -3, 0, 0], ![10, 0, 0, 0],
    ![9, -3, -1, 0], ![10, -1, 0, 0], ![7, -3, -3, 0], ![0, -7, -2, 0], ![10, 0, -1, 0],
    ![10, -1, -1, 0], ![3, -7, 0, 0], ![10, -2, 0, 0], ![7, 5, -1, 0], ![0, 7, -1, 0],
    ![10, -2, -1, 0], ![4, -7, -1, 0], ![9, -4, 0, 0], ![8, -5, 0, 0], ![10, 2, -1, 0],
    ![6, -6, -2, 0], ![8, 0, 0, -1], ![10, -3, 0, 0], ![6, 6, -1, 0], ![10, -3, -1, 0],
    ![11, 0, 0, 0], ![9, 4, -1, 0], ![11, -1, 0, 0], ![8, 5, -1, 0], ![0, -8, -1, 0],
    ![11, 0, -1, 0], ![11, -1, -1, 0]]

theorem candidate32Delta385InitialBlock003_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 3
        candidate32Delta385InitialBlock003 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 004 entry in the finite verification table. -/
def candidate32Delta385InitialBlock004 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, -8, 0, 0], ![11, -2, 0, 0], ![7, 3, 0, -1], ![9, -5, 0, 0], ![10, -4, 0, 0],
    ![10, -4, -1, 0], ![6, -7, 0, 0], ![8, -6, -1, 0], ![8, -6, 0, 0], ![3, -8, 0, 0],
    ![7, 4, -3, 0], ![11, -3, 0, 0], ![6, -7, -2, 0], ![11, -3, -1, 0], ![1, 8, -1, 0],
    ![0, 2, -5, 0], ![12, 0, 0, 0], ![7, -7, -1, 0], ![12, -1, 0, 0], ![7, -7, 0, 0],
    ![4, -8, -2, 0], ![12, 0, -1, 0], ![10, -5, 0, 0], ![4, 6, -3, 0], ![12, -2, 0, 0],
    ![11, -4, 0, 0], ![11, -4, -1, 0], ![12, -2, -1, 0], ![3, -9, -1, -1], ![4, 8, -1, 0],
    ![0, -9, -1, 0], ![12, 2, -1, 0]]

theorem candidate32Delta385InitialBlock004_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 4
        candidate32Delta385InitialBlock004 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 005 entry in the finite verification table. -/
def candidate32Delta385InitialBlock005 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, -7, -1, 0], ![6, -8, -1, 0], ![12, -3, 0, 0], ![1, -9, 0, 0], ![6, -8, 0, 0],
    ![11, -4, -2, 0], ![2, -9, 0, 0], ![3, -9, -1, 0], ![12, -2, -2, 0], ![13, 0, 0, 0],
    ![12, 3, -1, 0], ![13, -1, 0, 0], ![10, -6, 0, 0], ![3, -9, -2, 0], ![13, 0, -1, 0],
    ![13, -1, -1, 0], ![12, -4, 0, 0], ![13, -2, 0, 0], ![4, -9, 0, 0], ![9, -7, 0, 0],
    ![13, -2, -1, 0], ![11, 5, -1, 0], ![4, 7, 0, -1], ![10, 6, -1, 0], ![13, 2, -1, 0],
    ![12, 4, -1, 0], ![11, -4, -3, 0], ![13, -3, 0, 0], ![12, -4, -2, 0],
    ![13, -3, -1, 0], ![7, 8, -1, 0], ![9, 7, -1, 0]]

theorem candidate32Delta385InitialBlock005_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 5
        candidate32Delta385InitialBlock005 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 006 entry in the finite verification table. -/
def candidate32Delta385InitialBlock006 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, -8, 0, 0], ![11, -6, 0, 0], ![12, -5, 0, 0], ![13, 3, -1, 0], ![14, 0, 0, 0],
    ![0, 8, -3, 0], ![14, -1, 0, 0], ![2, -10, -1, 0], ![0, -10, 0, 0], ![13, -4, 0, 0],
    ![14, -1, -1, 0], ![12, 2, -3, 0], ![14, -2, 0, 0], ![8, 8, -1, 0], ![9, -8, -1, 0],
    ![14, -2, -1, 0], ![11, -4, -1, -1], ![9, -8, 0, 0], ![13, 4, -1, 0], ![7, -9, 0, 0],
    ![6, 9, -1, 0], ![13, -4, -2, 0], ![14, -3, 0, 0], ![12, -6, -1, 0], ![12, -6, 0, 0],
    ![11, -7, -1, 0], ![9, -4, -5, 0], ![13, -5, 0, 0], ![5, -10, -1, 0],
    ![11, 0, -2, -1], ![14, 3, -1, 0], ![13, -3, -3, 0]]

theorem candidate32Delta385InitialBlock006_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 6
        candidate32Delta385InitialBlock006 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 007 entry in the finite verification table. -/
def candidate32Delta385InitialBlock007 : Fin 32 → (Fin 4 → ℤ) :=
  ![![3, 10, -1, 0], ![15, 0, 0, 0], ![8, -9, 0, 0], ![15, -1, 0, 0], ![14, -4, 0, 0],
    ![14, -4, -1, 0], ![15, 0, -1, 0], ![15, -1, -1, 0], ![10, -8, -2, 0],
    ![15, -2, 0, 0], ![13, -4, -3, 0], ![10, 6, -3, 0], ![6, -10, 0, 0], ![14, 4, -1, 0],
    ![2, 9, -3, 0], ![9, -9, -1, 0], ![15, 2, -1, 0], ![13, -6, 0, 0], ![12, -7, 0, 0],
    ![15, -3, 0, 0], ![7, -10, -1, 0], ![15, -3, -1, 0], ![14, -5, 0, 0],
    ![13, -1, -4, 0], ![12, -7, -2, 0], ![11, -8, 0, 0], ![14, -3, -3, 0],
    ![3, -11, 0, 0], ![13, 6, -1, 0], ![11, -8, -2, 0], ![12, 7, -1, 0], ![14, 2, -3, 0]]

theorem candidate32Delta385InitialBlock007_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 7
        candidate32Delta385InitialBlock007 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 008 entry in the finite verification table. -/
def candidate32Delta385InitialBlock008 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, 0, 0, 0], ![15, -4, 0, 0], ![16, -1, 0, 0], ![8, -10, -1, 0], ![0, -8, -6, 0],
    ![16, 0, -1, 0], ![10, -9, 0, 0], ![3, -11, -3, 0], ![16, -2, 0, 0], ![13, -7, -1, 0],
    ![15, 4, -1, 0], ![13, -7, 0, 0], ![14, -6, 0, 0], ![12, -8, -1, 0], ![15, 0, -3, 0],
    ![16, 2, -1, 0], ![12, -8, 0, 0], ![13, -7, -2, 0], ![16, -3, 0, 0], ![15, -5, 0, 0],
    ![16, -3, -1, 0], ![8, -8, -5, 0], ![6, -11, 0, 0], ![14, 6, -1, 0], ![16, -2, -2, 0],
    ![9, -10, 0, 0], ![16, 3, -1, 0], ![11, -9, 0, 0], ![0, -12, -2, 0], ![15, 5, -1, 0],
    ![14, 1, 0, -1], ![9, -9, -4, 0]]

theorem candidate32Delta385InitialBlock008_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 8
        candidate32Delta385InitialBlock008 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 009 entry in the finite verification table. -/
def candidate32Delta385InitialBlock009 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -4, 0, 0], ![17, 0, 0, 0], ![3, -12, -1, 0], ![17, -1, 0, 0], ![2, -12, 0, 0],
    ![3, -12, -2, 0], ![14, -7, 0, 0], ![17, -1, -1, 0], ![15, -6, -1, 0],
    ![17, -2, 0, 0], ![8, 9, -3, 0], ![13, 4, 0, -1], ![10, -10, 0, 0], ![13, -8, -2, 0],
    ![12, -9, -1, 0], ![16, -2, -3, 0], ![4, -12, 0, 0], ![0, 12, -1, 0], ![16, -5, 0, 0],
    ![17, -3, 0, 0], ![15, 6, -1, 0], ![17, -3, -1, 0], ![13, 8, -1, 0], ![6, 10, -3, 0],
    ![13, 2, -5, 0], ![5, -12, 0, 0], ![3, 12, -1, 0], ![17, 3, -1, 0], ![16, 5, -1, 0],
    ![9, -11, -1, 0], ![14, -7, -3, 0], ![13, -7, -4, 0]]

theorem candidate32Delta385InitialBlock009_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 9
        candidate32Delta385InitialBlock009 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 010 entry in the finite verification table. -/
def candidate32Delta385InitialBlock010 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, 9, -1, 0], ![17, -4, 0, 0], ![17, -4, -1, 0], ![15, -7, 0, 0], ![18, 0, 0, 0],
    ![15, -4, 0, -1], ![18, -1, 0, 0], ![16, -6, -1, 0], ![16, -6, 0, 0], ![18, 0, -1, 0],
    ![18, -1, -1, 0], ![13, -9, 0, 0], ![18, -2, 0, 0], ![17, -4, -2, 0],
    ![2, -13, -1, 0], ![18, -2, -1, 0], ![10, -11, -1, 0], ![7, -12, 0, 0],
    ![0, -13, 0, 0], ![17, -5, 0, 0], ![10, -11, -2, 0], ![6, 12, -1, 0], ![18, -3, 0, 0],
    ![17, -3, -3, 0], ![12, -10, 0, 0], ![13, 9, -1, 0], ![4, -13, -1, 0],
    ![3, -13, 0, 0], ![18, -2, -2, 0], ![17, 5, -1, 0], ![18, 3, -1, 0],
    ![13, -8, -2, -1]]

theorem candidate32Delta385InitialBlock010_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 10
        candidate32Delta385InitialBlock010 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 011 entry in the finite verification table. -/
def candidate32Delta385InitialBlock011 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, -12, 0, 0], ![15, -8, 0, 0], ![16, -7, 0, 0], ![5, -13, -1, 0], ![18, -4, 0, 0],
    ![18, -4, -1, 0], ![14, -9, 0, 0], ![12, 10, -1, 0], ![17, -6, -1, 0], ![19, 0, 0, 0],
    ![9, -12, -1, 0], ![19, -1, 0, 0], ![13, -10, -1, 0], ![18, 4, -1, 0],
    ![19, 0, -1, 0], ![19, -1, -1, 0], ![18, -4, -2, 0], ![19, -2, 0, 0], ![1, 12, -3, 0],
    ![18, -2, -3, 0], ![19, -2, -1, 0], ![2, 12, -3, 0], ![18, -5, 0, 0],
    ![11, -11, -3, 0], ![19, 2, -1, 0], ![16, -4, 2, -1], ![18, -3, -3, 0],
    ![19, -3, 0, 0], ![12, -11, -1, 0], ![19, -3, -1, 0], ![4, -13, -4, 0],
    ![15, -9, -1, 0]]

theorem candidate32Delta385InitialBlock011_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 11
        candidate32Delta385InitialBlock011 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 012 entry in the finite verification table. -/
def candidate32Delta385InitialBlock012 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -8, 0, 0], ![17, -7, -1, 0], ![12, -11, 0, 0], ![17, -7, 0, 0],
    ![10, -12, 0, 0], ![15, -9, -2, 0], ![17, -3, 0, -1], ![14, -10, -1, 0],
    ![0, -14, 0, 0], ![19, -4, 0, 0], ![19, -4, -1, 0], ![18, -6, -1, 0], ![18, -6, 0, 0],
    ![16, 8, -1, 0], ![12, -11, -3, 0], ![17, 7, -1, 0], ![20, 0, 0, 0], ![3, -14, 0, 0],
    ![20, -1, 0, 0], ![13, 9, -3, 0], ![18, -6, -2, 0], ![20, 0, -1, 0], ![20, -1, -1, 0],
    ![18, 6, -1, 0], ![20, -2, 0, 0], ![11, -12, 0, 0], ![18, -3, -4, 0], ![19, -5, 0, 0],
    ![1, 14, -1, 0], ![9, -13, -2, 0], ![17, -8, -1, 0], ![20, 2, -1, 0]]

theorem candidate32Delta385InitialBlock012_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 12
        candidate32Delta385InitialBlock012 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 013 entry in the finite verification table. -/
def candidate32Delta385InitialBlock013 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, -14, -4, 0], ![17, -8, 0, 0], ![20, -3, 0, 0], ![9, -13, 0, 0], ![20, -3, -1, 0],
    ![19, 5, -1, 0], ![18, -7, 0, 0], ![18, -6, -3, 0], ![20, -2, -2, 0],
    ![15, -10, 0, 0], ![20, 3, -1, 0], ![13, 11, -1, 0], ![6, -14, 0, 0],
    ![13, -8, -6, 0], ![17, 8, -1, 0], ![6, -14, -3, 0], ![20, -4, 0, 0], ![19, -6, 0, 0],
    ![18, 7, -1, 0], ![14, -2, -7, 0], ![5, 14, -1, 0], ![9, 13, -1, 0], ![14, -11, 0, 0],
    ![19, -1, -4, 0], ![15, 10, -1, 0], ![21, 0, 0, 0], ![18, -4, 1, -1], ![21, -1, 0, 0],
    ![19, 6, -1, 0], ![20, 0, -3, 0], ![21, 0, -1, 0], ![21, -1, -1, 0]]

theorem candidate32Delta385InitialBlock013_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 13
        candidate32Delta385InitialBlock013 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 014 entry in the finite verification table. -/
def candidate32Delta385InitialBlock014 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, -14, -2, 0], ![21, -2, 0, 0], ![20, -5, 0, 0], ![17, -9, 0, 0], ![18, -8, 0, 0],
    ![17, -9, -2, 0], ![2, -15, 0, 0], ![18, -4, 2, -1], ![16, -10, 0, 0],
    ![13, -12, 0, 0], ![6, 13, -3, 0], ![21, -3, 0, 0], ![20, 5, -1, 0], ![21, -3, -1, 0],
    ![16, -9, -4, 0], ![4, -14, -5, 0], ![9, -14, -1, 0], ![18, 8, -1, 0],
    ![4, -15, 0, 0], ![15, -11, 0, 0], ![16, -9, -1, -1], ![17, -9, -3, 0],
    ![0, 15, -1, 0], ![20, -6, -1, 0], ![20, -6, 0, 0], ![21, -4, 0, 0], ![21, -4, -1, 0],
    ![5, -15, 0, 0], ![6, -15, -1, 0], ![14, -12, -1, 0], ![20, -1, -4, 0],
    ![3, 15, -1, 0]]

theorem candidate32Delta385InitialBlock014_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 14
        candidate32Delta385InitialBlock014 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 015 entry in the finite verification table. -/
def candidate32Delta385InitialBlock015 : Fin 32 → (Fin 4 → ℤ) :=
  ![![20, -6, -2, 0], ![13, -11, -5, 0], ![12, -13, 0, 0], ![20, 6, -1, 0],
    ![22, 0, 0, 0], ![21, -4, -2, 0], ![22, -1, 0, 0], ![11, -13, -4, 0],
    ![18, -9, -2, 0], ![19, -8, 0, 0], ![22, -1, -1, 0], ![21, -5, 0, 0], ![22, -2, 0, 0],
    ![19, -8, -2, 0], ![19, -5, 0, -1], ![22, -2, -1, 0], ![20, -7, -1, 0],
    ![9, -14, -4, 0], ![20, -7, 0, 0], ![7, -15, 0, 0], ![18, 9, -1, 0], ![21, 5, -1, 0],
    ![22, -3, 0, 0], ![9, 13, -3, 0], ![22, -3, -1, 0], ![2, -16, -1, 0],
    ![15, -12, -1, 0], ![13, -13, 0, 0], ![22, -2, -2, 0], ![15, -12, -2, 0],
    ![22, 3, -1, 0], ![10, 14, -1, 0]]

theorem candidate32Delta385InitialBlock015_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 15
        candidate32Delta385InitialBlock015 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 016 entry in the finite verification table. -/
def candidate32Delta385InitialBlock016 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, -16, 0, 0], ![21, -6, 0, 0], ![8, -15, 0, 0], ![6, 14, -3, 0], ![22, -4, 0, 0],
    ![22, -4, -1, 0], ![3, -16, -3, 0], ![19, -9, -1, 0], ![20, 1, 0, -1],
    ![3, -16, 0, 0], ![20, -7, -3, 0], ![19, -9, 0, 0], ![18, -10, 0, 0], ![22, 4, -1, 0],
    ![14, -13, -1, 0], ![12, -14, -1, 0], ![20, -8, 0, 0], ![23, 0, 0, 0],
    ![15, 12, -1, 0], ![23, -1, 0, 0], ![11, 14, -1, 0], ![0, 16, -1, 0], ![22, -5, 0, 0],
    ![23, -1, -1, 0], ![12, -14, 0, 0], ![23, -2, 0, 0], ![22, -3, -3, 0],
    ![21, -7, 0, 0], ![23, -2, -1, 0], ![20, 8, -1, 0], ![3, 16, -1, 0], ![22, 2, -3, 0]]

theorem candidate32Delta385InitialBlock016_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 16
        candidate32Delta385InitialBlock016 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 017 entry in the finite verification table. -/
def candidate32Delta385InitialBlock017 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -12, 0, 0], ![21, -7, -2, 0], ![20, 3, 0, -1], ![23, -3, 0, 0], ![6, -16, 0, 0],
    ![23, -3, -1, 0], ![10, -15, 0, 0], ![21, 7, -1, 0], ![13, -14, -1, 0],
    ![23, -2, -2, 0], ![9, 12, -5, 0], ![23, 3, -1, 0], ![22, -6, 0, 0],
    ![15, -13, -2, 0], ![20, -9, -1, 0], ![21, 0, 0, -1], ![18, -11, -1, 0],
    ![23, -4, 0, 0], ![20, -9, 0, 0], ![15, -13, 0, 0], ![22, -6, -2, 0],
    ![8, -16, -1, 0], ![18, -11, 0, 0], ![22, 6, -1, 0], ![2, -17, -2, 0],
    ![21, -8, 0, 0], ![23, 4, -1, 0], ![11, -15, 0, 0], ![0, -17, -3, 0],
    ![23, -4, -2, 0], ![23, 0, -3, 0], ![3, -17, -1, 0]]

theorem candidate32Delta385InitialBlock017_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 17
        candidate32Delta385InitialBlock017 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 018 entry in the finite verification table. -/
def candidate32Delta385InitialBlock018 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, 0, 0, 0], ![17, -12, 0, 0], ![24, -1, 0, 0], ![23, -5, 0, 0], ![22, -7, -1, 0],
    ![24, 0, -1, 0], ![22, -7, 0, 0], ![23, -3, -3, 0], ![24, -2, 0, 0],
    ![13, -14, -4, 0], ![16, -13, -1, 0], ![3, -17, 0, 0], ![14, -14, 0, 0],
    ![23, 5, -1, 0], ![21, -8, -3, 0], ![24, 2, -1, 0], ![8, -16, -4, 0], ![9, -16, 0, 0],
    ![24, -3, 0, 0], ![20, -10, -1, 0], ![24, -3, -1, 0], ![19, -11, -1, 0],
    ![13, 8, -7, 0], ![21, -9, -1, 0], ![20, -10, 0, 0], ![23, -6, 0, 0], ![24, 3, -1, 0],
    ![21, -9, 0, 0], ![2, 17, -1, 0], ![18, -12, -1, 0], ![22, -7, -3, 0],
    ![14, 14, -1, 0]]

theorem candidate32Delta385InitialBlock018_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 18
        candidate32Delta385InitialBlock018 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 019 entry in the finite verification table. -/
def candidate32Delta385InitialBlock019 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -4, 0, 0], ![24, -4, -1, 0], ![19, -4, -7, 0], ![0, -6, -11, 0],
    ![22, -8, 0, 0], ![7, -17, -2, 0], ![6, -17, 0, 0], ![20, 10, -1, 0], ![4, 17, -1, 0],
    ![15, -14, 0, 0], ![23, 4, -3, 0], ![13, -15, 0, 0], ![24, -4, -2, 0],
    ![17, -13, -2, 0], ![11, -16, -1, 0], ![24, -2, -3, 0], ![18, -11, 1, -1],
    ![25, 0, 0, 0], ![24, -5, 0, 0], ![25, -1, 0, 0], ![8, -17, -2, 0], ![18, 12, -1, 0],
    ![25, 0, -1, 0], ![25, -1, -1, 0], ![0, -18, -2, 0], ![25, -2, 0, 0], ![20, 9, -3, 0],
    ![0, -18, -1, 0], ![25, -2, -1, 0], ![19, 8, 0, -1], ![21, 8, -3, 0], ![23, 7, -1, 0]]

theorem candidate32Delta385InitialBlock019_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 19
        candidate32Delta385InitialBlock019 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 020 entry in the finite verification table. -/
def candidate32Delta385InitialBlock020 : Fin 32 → (Fin 4 → ℤ) :=
  ![![25, 2, -1, 0], ![21, -10, 0, 0], ![20, -11, 0, 0], ![25, -3, 0, 0],
    ![3, -18, -1, 0], ![25, -3, -1, 0], ![22, -9, 0, 0], ![24, -6, -1, 0],
    ![24, -6, 0, 0], ![19, -12, 0, 0], ![0, 15, -5, 0], ![25, 3, -1, 0], ![2, -18, 0, 0],
    ![12, -16, -3, 0], ![23, -8, -1, 0], ![4, -18, -3, 0], ![12, -16, 0, 0],
    ![25, -4, 0, 0], ![25, -4, -1, 0], ![9, -17, 0, 0], ![22, 9, -1, 0], ![23, -8, -2, 0],
    ![18, -13, 0, 0], ![20, -10, 0, -1], ![4, -18, 0, 0], ![15, -15, -1, 0],
    ![25, 4, -1, 0], ![16, 14, -1, 0], ![6, -18, -2, 0], ![25, -4, -2, 0],
    ![23, 8, -1, 0], ![6, -18, -1, 0]]

theorem candidate32Delta385InitialBlock020_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 20
        candidate32Delta385InitialBlock020 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 021 entry in the finite verification table. -/
def candidate32Delta385InitialBlock021 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -7, -1, 0], ![5, -18, 0, 0], ![24, -7, 0, 0], ![25, -5, 0, 0], ![26, 0, 0, 0],
    ![21, -11, -1, 0], ![26, -1, 0, 0], ![22, -10, -1, 0], ![18, 13, -1, 0],
    ![17, -14, 0, 0], ![26, -1, -1, 0], ![21, -11, 0, 0], ![26, -2, 0, 0],
    ![25, 5, -1, 0], ![24, 7, -1, 0], ![26, -2, -1, 0], ![20, -12, 0, 0], ![7, 16, 0, -1],
    ![25, -4, -3, 0], ![23, -9, 0, 0], ![6, -18, -4, 0], ![23, -9, -2, 0],
    ![26, -3, 0, 0], ![15, 15, -1, 0], ![26, -3, -1, 0], ![25, -6, 0, 0],
    ![24, -7, -3, 0], ![19, -13, 0, 0], ![17, 14, -1, 0], ![24, -8, -1, 0],
    ![26, 3, -1, 0], ![8, -18, -3, 0]]

theorem candidate32Delta385InitialBlock021_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 21
        candidate32Delta385InitialBlock021 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 022 entry in the finite verification table. -/
def candidate32Delta385InitialBlock022 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -8, 0, 0], ![23, 9, -1, 0], ![16, -15, 0, 0], ![18, -14, -1, 0],
    ![26, -4, 0, 0], ![26, -4, -1, 0], ![12, -17, -1, 0], ![24, 6, -3, 0],
    ![8, -18, 0, 0], ![9, -18, -2, 0], ![25, 4, -3, 0], ![19, -10, 4, -1],
    ![18, -14, 0, 0], ![26, 4, -1, 0], ![22, 9, -3, 0], ![18, -14, -3, 0],
    ![22, -11, -1, 0], ![25, -7, -1, 0], ![12, -17, 0, 0], ![25, -7, 0, 0],
    ![23, -10, -1, 0], ![21, -12, -2, 0], ![26, -5, 0, 0], ![19, -13, -4, 0],
    ![24, -4, -1, -1], ![27, 0, 0, 0], ![20, -13, -1, 0], ![27, -1, 0, 0],
    ![20, -13, -2, 0], ![5, -19, -1, 0], ![27, 0, -1, 0], ![27, -1, -1, 0]]

theorem candidate32Delta385InitialBlock022_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 22
        candidate32Delta385InitialBlock022 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 023 entry in the finite verification table. -/
def candidate32Delta385InitialBlock023 : Fin 32 → (Fin 4 → ℤ) :=
  ![![26, 5, -1, 0], ![27, -2, 0, 0], ![24, -9, 0, 0], ![17, -15, 0, 0], ![27, -2, -1, 0],
    ![26, -4, -3, 0], ![22, 11, -1, 0], ![24, -6, -5, 0], ![27, 2, -1, 0],
    ![19, -14, -2, 0], ![21, 12, -1, 0], ![27, -3, 0, 0], ![26, -6, 0, 0],
    ![27, -3, -1, 0], ![25, -8, -1, 0], ![2, 18, -3, 0], ![24, 9, -1, 0], ![25, -8, 0, 0],
    ![26, -1, -4, 0], ![27, 3, -1, 0], ![20, 13, -1, 0], ![16, -16, -1, 0],
    ![6, -19, 0, 0], ![26, 6, -1, 0], ![14, -17, -2, 0], ![27, -4, 0, 0],
    ![27, -4, -1, 0], ![23, 9, -3, 0], ![18, -15, -1, 0], ![23, -11, -1, 0],
    ![25, 8, -1, 0], ![0, -18, -7, 0]]

theorem candidate32Delta385InitialBlock023_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 23
        candidate32Delta385InitialBlock023 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 024 entry in the finite verification table. -/
def candidate32Delta385InitialBlock024 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -16, 0, 0], ![11, -18, 0, 0], ![27, 4, -1, 0], ![23, -11, 0, 0],
    ![22, -12, 0, 0], ![27, -4, -2, 0], ![26, -7, 0, 0], ![26, -6, -3, 0],
    ![24, -10, 0, 0], ![19, -14, -4, 0], ![23, -4, -7, 0], ![27, -5, 0, 0],
    ![26, -7, -2, 0], ![1, -20, -2, 0], ![6, 19, -1, 0], ![25, -9, -1, 0], ![28, 0, 0, 0],
    ![0, -20, -1, 0], ![28, -1, 0, 0], ![25, -9, 0, 0], ![27, 2, -3, 0], ![28, 0, -1, 0],
    ![28, -1, -1, 0], ![24, 10, -1, 0], ![28, -2, 0, 0], ![24, -4, 4, -1],
    ![18, 15, -1, 0], ![28, -2, -1, 0], ![14, 17, -1, 0], ![21, 13, -1, 0],
    ![26, -7, -3, 0], ![28, 2, -1, 0]]

theorem candidate32Delta385InitialBlock024_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 24
        candidate32Delta385InitialBlock024 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 025 entry in the finite verification table. -/
def candidate32Delta385InitialBlock025 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, -20, 0, 0], ![27, -6, 0, 0], ![28, -3, 0, 0], ![15, -17, 0, 0], ![26, -8, 0, 0],
    ![5, -20, -2, 0], ![15, -17, 0, -1], ![27, -1, -4, 0], ![10, -19, -1, 0],
    ![3, -20, 0, 0], ![28, 3, -1, 0], ![19, -15, 0, 0], ![27, 6, -1, 0],
    ![23, -12, -2, 0], ![22, -13, -1, 0], ![12, 18, -1, 0], ![28, -4, 0, 0],
    ![23, -12, 0, 0], ![24, -11, 0, 0], ![26, 2, -5, 0], ![25, -10, -1, 0],
    ![6, -20, -1, 0], ![22, -13, 0, 0], ![23, -7, -7, 0], ![21, -14, -1, 0],
    ![25, -10, 0, 0], ![1, 20, -1, 0], ![27, -7, 0, 0], ![28, -4, -2, 0],
    ![11, -19, -1, 0], ![24, -11, -3, 0], ![19, 15, -1, 0]]

theorem candidate32Delta385InitialBlock025_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 25
        candidate32Delta385InitialBlock025 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 026 entry in the finite verification table. -/
def candidate32Delta385InitialBlock026 : Fin 32 → (Fin 4 → ℤ) :=
  ![![21, -13, 0, -1], ![21, -14, 0, 0], ![28, -5, 0, 0], ![14, -18, -3, 0],
    ![18, -16, 0, 0], ![22, -12, -5, 0], ![26, -9, 0, 0], ![27, 7, -1, 0],
    ![25, 10, -1, 0], ![29, 0, 0, 0], ![15, 12, -7, 0], ![29, -1, 0, 0], ![14, -18, 0, 0],
    ![0, 0, -13, 0], ![29, 0, -1, 0], ![29, -1, -1, 0], ![12, -19, -2, 0],
    ![29, -2, 0, 0], ![20, -15, 0, 0], ![27, -7, -3, 0], ![29, -2, -1, 0],
    ![17, -17, -2, 0], ![27, -8, -1, 0], ![28, -6, -1, 0], ![28, -6, 0, 0],
    ![27, -8, 0, 0], ![25, -8, 1, -1], ![29, -3, 0, 0], ![15, -18, -1, 0],
    ![29, -3, -1, 0], ![19, -16, -1, 0], ![21, 13, -3, 0]]

theorem candidate32Delta385InitialBlock026_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 26
        candidate32Delta385InitialBlock026 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 027 entry in the finite verification table. -/
def candidate32Delta385InitialBlock027 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -12, 0, 0], ![29, -2, -2, 0], ![12, -19, 0, 0], ![25, -11, 0, 0],
    ![22, -14, -2, 0], ![3, -21, -2, 0], ![27, 8, -1, 0], ![26, -10, -1, 0],
    ![27, 2, -5, 0], ![29, -4, 0, 0], ![29, -4, -1, 0], ![3, -21, -1, 0],
    ![26, -10, 0, 0], ![13, -19, -1, 0], ![27, -8, -3, 0], ![25, -11, -3, 0],
    ![28, -7, -1, 0], ![9, -20, 0, 0], ![28, -7, 0, 0], ![1, -21, 0, 0], ![27, 1, 0, -1],
    ![23, 13, -1, 0], ![2, -21, 0, 0], ![27, -9, -1, 0], ![28, -7, -2, 0],
    ![17, 17, -1, 0], ![18, -17, -1, 0], ![29, -5, 0, 0], ![26, -6, -6, 0],
    ![27, -9, -2, 0], ![28, 7, -1, 0], ![22, 14, -1, 0]]

theorem candidate32Delta385InitialBlock027_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 27
        candidate32Delta385InitialBlock027 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 028 entry in the finite verification table. -/
def candidate32Delta385InitialBlock028 : Fin 32 → (Fin 4 → ℤ) :=
  ![![15, 18, -1, 0], ![25, 6, 4, -1], ![4, -21, 0, 0], ![15, 17, -3, 0], ![30, 0, 0, 0],
    ![29, 5, -1, 0], ![30, -1, 0, 0], ![25, -11, -4, 0], ![16, -18, 0, 0],
    ![30, 0, -1, 0], ![30, -1, -1, 0], ![5, -21, 0, 0], ![30, -2, 0, 0], ![28, -8, -1, 0],
    ![26, 9, -3, 0], ![30, -2, -1, 0], ![28, -8, 0, 0], ![29, -6, 0, 0], ![24, -13, 0, 0],
    ![30, 2, -1, 0], ![28, -8, -2, 0], ![3, 21, -1, 0], ![30, -3, 0, 0], ![28, 6, -3, 0],
    ![30, -3, -1, 0], ![23, -14, 0, 0], ![25, -12, -3, 0], ![0, 14, -9, 0],
    ![29, 6, -1, 0], ![28, 8, -1, 0], ![30, 3, -1, 0], ![19, -17, -1, 0]]

theorem candidate32Delta385InitialBlock028_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 28
        candidate32Delta385InitialBlock028 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 029 entry in the finite verification table. -/
def candidate32Delta385InitialBlock029 : Fin 32 → (Fin 4 → ℤ) :=
  ![![17, -18, -3, 0], ![27, -10, 0, 0], ![25, 12, -1, 0], ![7, -21, 0, 0],
    ![30, -4, 0, 0], ![30, -4, -1, 0], ![22, -15, 0, 0], ![15, -19, -3, 0],
    ![26, -8, -6, 0], ![17, -18, 0, 0], ![6, -21, -5, 0], ![29, -7, 0, 0],
    ![23, 14, -1, 0], ![30, 4, -1, 0], ![28, -9, -1, 0], ![14, 18, -3, 0],
    ![12, -20, 0, 0], ![29, -7, -2, 0], ![28, -9, 0, 0], ![15, -19, 0, 0],
    ![28, -9, -2, 0], ![13, -20, -2, 0], ![30, -5, 0, 0], ![29, 7, -1, 0],
    ![1, -22, -1, 0], ![21, -16, 0, 0], ![22, 15, -1, 0], ![25, -13, -1, 0],
    ![18, -18, -2, 0], ![26, -12, -1, 0], ![4, 19, -5, 0], ![24, -14, -1, 0]]

theorem candidate32Delta385InitialBlock029_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 29
        candidate32Delta385InitialBlock029 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 030 entry in the finite verification table. -/
def candidate32Delta385InitialBlock030 : Fin 32 → (Fin 4 → ℤ) :=
  ![![30, 5, -1, 0], ![31, 0, 0, 0], ![28, -5, 0, -1], ![31, -1, 0, 0], ![26, -12, 0, 0],
    ![27, -11, -1, 0], ![31, 0, -1, 0], ![31, -1, -1, 0], ![24, -14, 0, 0],
    ![31, -2, 0, 0], ![26, -7, -7, 0], ![27, -11, 0, 0], ![30, -6, 0, 0],
    ![29, -8, -2, 0], ![21, 16, -1, 0], ![20, 14, 0, -1], ![31, 2, -1, 0],
    ![3, -22, 0, 0], ![20, -17, 0, 0], ![31, -3, 0, 0], ![30, -6, -2, 0],
    ![31, -3, -1, 0], ![10, -21, 0, 0], ![30, 6, -1, 0], ![28, -10, 0, 0],
    ![22, -16, -1, 0], ![9, 20, -3, 0], ![31, 3, -1, 0], ![26, -11, -5, 0],
    ![9, 21, -1, 0], ![29, -8, -3, 0], ![1, 21, -3, 0]]

theorem candidate32Delta385InitialBlock030_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 30
        candidate32Delta385InitialBlock030 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 031 entry in the finite verification table. -/
def candidate32Delta385InitialBlock031 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -14, -4, 0], ![31, -4, 0, 0], ![31, -4, -1, 0], ![18, 18, -1, 0],
    ![22, -16, 0, 0], ![17, -19, -1, 0], ![30, -7, 0, 0], ![29, -9, -1, 0],
    ![20, 17, -1, 0], ![25, 10, 2, -1], ![31, 4, -1, 0], ![29, -9, 0, 0], ![6, -22, 0, 0],
    ![31, -4, -2, 0], ![26, -13, -1, 0], ![21, -17, -1, 0], ![25, -14, -1, 0],
    ![19, -18, 0, 0], ![30, 7, -1, 0], ![31, -5, 0, 0], ![22, -16, -4, 0],
    ![27, -12, -2, 0], ![26, -13, 0, 0], ![8, -22, -1, 0], ![24, -15, -1, 0],
    ![27, -12, 0, 0], ![28, 9, -3, 0], ![21, -17, 0, 0], ![28, -11, -1, 0],
    ![31, 5, -1, 0], ![30, -7, -3, 0], ![30, -2, -5, 0]]

theorem candidate32Delta385InitialBlock031_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 31
        candidate32Delta385InitialBlock031 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 032 entry in the finite verification table. -/
def candidate32Delta385InitialBlock032 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, 0, 0, 0], ![15, -20, 0, 0], ![32, -1, 0, 0], ![27, -10, 0, -1], ![30, -8, 0, 0],
    ![32, 0, -1, 0], ![32, -1, -1, 0], ![6, 22, -1, 0], ![32, -2, 0, 0], ![31, -6, 0, 0],
    ![27, 12, -1, 0], ![32, -2, -1, 0], ![29, -10, -1, 0], ![30, -4, -5, 0],
    ![29, 8, -3, 0], ![32, 2, -1, 0], ![0, -23, -1, 0], ![29, -10, 0, 0], ![32, -3, 0, 0],
    ![3, -23, -3, 0], ![32, -3, -1, 0], ![26, 12, -3, 0], ![18, -19, 0, 0],
    ![25, 13, -3, 0], ![20, -18, 0, 0], ![9, -22, 0, 0], ![32, 3, -1, 0],
    ![13, -21, 0, 0], ![12, 21, -1, 0], ![29, 2, -2, -1], ![8, 21, -3, 0],
    ![24, 14, -3, 0]]

theorem candidate32Delta385InitialBlock032_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 32
        candidate32Delta385InitialBlock032 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 033 entry in the finite verification table. -/
def candidate32Delta385InitialBlock033 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -4, 0, 0], ![32, -4, -1, 0], ![0, -23, 0, 0], ![31, -7, 0, 0],
    ![26, -14, -2, 0], ![27, -13, -2, 0], ![30, -9, 0, 0], ![11, 19, -5, 0],
    ![30, -9, -2, 0], ![32, 4, -1, 0], ![30, -3, 0, -1], ![27, -13, 0, 0],
    ![26, -14, 0, 0], ![19, -19, -1, 0], ![18, 19, -1, 0], ![31, 7, -1, 0],
    ![28, -12, 0, 0], ![21, -18, -2, 0], ![32, -5, 0, 0], ![25, -15, 0, 0],
    ![30, 9, -1, 0], ![29, -11, -1, 0], ![14, -21, 0, 0], ![0, 22, -3, 0],
    ![30, -9, -3, 0], ![16, 20, -1, 0], ![6, -23, -4, 0], ![29, -11, 0, 0],
    ![32, 5, -1, 0], ![27, 13, -1, 0], ![31, -8, -1, 0], ![26, 14, -1, 0]]

theorem candidate32Delta385InitialBlock033_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 33
        candidate32Delta385InitialBlock033 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 034 entry in the finite verification table. -/
def candidate32Delta385InitialBlock034 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -16, 0, 0], ![33, 0, 0, 0], ![2, 23, -1, 0], ![33, -1, 0, 0], ![26, -14, -4, 0],
    ![31, -8, -2, 0], ![6, -23, 0, 0], ![33, -1, -1, 0], ![32, -6, 0, 0], ![33, -2, 0, 0],
    ![27, 12, -3, 0], ![29, 11, -1, 0], ![30, -10, 0, 0], ![23, -17, -3, 0],
    ![31, 8, -1, 0], ![15, -21, -4, 0], ![33, 2, -1, 0], ![13, -21, -6, 0],
    ![30, -9, -4, 0], ![33, -3, 0, 0], ![20, -19, -1, 0], ![33, -3, -1, 0],
    ![31, -8, -3, 0], ![5, 23, -1, 0], ![12, -22, 0, 0], ![33, -2, -2, 0],
    ![28, -13, -1, 0], ![33, 3, -1, 0], ![26, -15, -1, 0], ![20, 16, -5, 0],
    ![0, -19, -11, 0], ![31, -9, -1, 0]]

theorem candidate32Delta385InitialBlock034_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 34
        candidate32Delta385InitialBlock034 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 035 entry in the finite verification table. -/
def candidate32Delta385InitialBlock035 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -7, -1, 0], ![33, -4, 0, 0], ![32, -7, 0, 0], ![31, -9, 0, 0], ![18, -20, 0, 0],
    ![31, -9, -2, 0], ![26, -15, 0, 0], ![9, -23, -4, 0], ![32, -7, -2, 0],
    ![29, -12, 0, 0], ![33, 4, -1, 0], ![12, 18, -4, -1], ![22, -18, 0, 0],
    ![15, 21, -1, 0], ![32, 7, -1, 0], ![7, 23, -1, 0], ![30, -11, -1, 0],
    ![25, -16, 0, 0], ![16, -21, 0, 0], ![33, -5, 0, 0], ![28, 13, -1, 0],
    ![19, -20, -2, 0], ![30, -11, 0, 0], ![33, -3, -3, 0], ![28, 9, 0, -1],
    ![21, -19, -2, 0], ![29, 12, -1, 0], ![14, -22, -1, 0], ![33, 2, -3, 0],
    ![33, 5, -1, 0], ![8, 23, -1, 0], ![27, 13, -3, 0]]

theorem candidate32Delta385InitialBlock035_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 35
        candidate32Delta385InitialBlock035 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 036 entry in the finite verification table. -/
def candidate32Delta385InitialBlock036 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -8, 0, 0], ![1, -24, 0, 0], ![24, -17, 0, 0], ![22, 18, -1, 0], ![34, 0, 0, 0],
    ![0, -24, -5, 0], ![34, -1, 0, 0], ![32, 6, -3, 0], ![33, -6, -1, 0], ![33, -6, 0, 0],
    ![34, -1, -1, 0], ![21, -19, 0, 0], ![34, -2, 0, 0], ![32, 8, -1, 0],
    ![24, -17, -4, 0], ![34, -2, -1, 0], ![4, -24, 0, 0], ![27, -15, -1, 0],
    ![31, 1, -2, -1], ![17, -21, 0, 0], ![33, 6, -1, 0], ![29, -13, -2, 0],
    ![34, -3, 0, 0], ![30, 10, -3, 0], ![28, -14, 0, 0], ![23, -18, 0, 0],
    ![33, 4, -3, 0], ![29, -13, 0, 0], ![34, -2, -2, 0], ![30, -12, -1, 0],
    ![34, 3, -1, 0], ![13, -13, -13, 0]]

theorem candidate32Delta385InitialBlock036_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 36
        candidate32Delta385InitialBlock036 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 037 entry in the finite verification table. -/
def candidate32Delta385InitialBlock037 : Fin 32 → (Fin 4 → ℤ) :=
  ![![12, -23, -1, 0], ![33, -7, -1, 0], ![32, -9, 0, 0], ![33, -7, 0, 0],
    ![34, -4, 0, 0], ![34, -4, -1, 0], ![18, -21, -1, 0], ![25, -17, -1, 0],
    ![22, -19, -1, 0], ![15, -22, 0, 0], ![22, -19, -3, 0], ![28, 14, -1, 0],
    ![30, 7, 0, -1], ![34, 4, -1, 0], ![16, 19, -5, 0], ![33, 7, -1, 0], ![20, -20, 0, 0],
    ![7, -24, 0, 0], ![12, -23, 0, 0], ![31, -11, 0, 0], ![32, -9, -3, 0],
    ![30, 12, -1, 0], ![34, -5, 0, 0], ![16, -22, -1, 0], ![24, -18, -2, 0],
    ![26, 16, -1, 0], ![34, -3, -3, 0], ![24, -18, -1, 0], ![33, -2, -5, 0],
    ![5, -24, -6, 0], ![33, -8, -1, 0], ![34, 2, -3, 0]]

theorem candidate32Delta385InitialBlock037_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 37
        candidate32Delta385InitialBlock037 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 038 entry in the finite verification table. -/
def candidate32Delta385InitialBlock038 : Fin 32 → (Fin 4 → ℤ) :=
  ![![8, -24, 0, 0], ![33, -8, 0, 0], ![25, -4, -11, 0], ![32, -10, -1, 0],
    ![15, 22, -1, 0], ![33, -8, -2, 0], ![32, -5, 0, -1], ![12, 22, -3, 0],
    ![32, -10, 0, 0], ![35, 0, 0, 0], ![21, -20, -1, 0], ![35, -1, 0, 0], ![34, -6, 0, 0],
    ![27, -16, -2, 0], ![35, 0, -1, 0], ![35, -1, -1, 0], ![18, 21, -1, 0],
    ![35, -2, 0, 0], ![28, -15, 0, 0], ![0, -26, 0, -1], ![35, -2, -1, 0],
    ![23, -19, -1, 0], ![30, -13, 0, 0], ![34, 6, -1, 0], ![35, 2, -1, 0],
    ![27, -16, 0, 0], ![31, -12, -1, 0], ![35, -3, 0, 0], ![30, -13, -3, 0],
    ![35, -3, -1, 0], ![4, -25, -1, 0], ![33, -9, -1, 0]]

theorem candidate32Delta385InitialBlock038_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 38
        candidate32Delta385InitialBlock038 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 039 entry in the finite verification table. -/
def candidate32Delta385InitialBlock039 : Fin 32 → (Fin 4 → ℤ) :=
  ![![26, -17, -3, 0], ![31, -12, 0, 0], ![0, -25, 0, 0], ![33, -9, 0, 0],
    ![10, -24, 0, 0], ![33, -9, -2, 0], ![34, -7, 0, 0], ![5, -25, -1, 0],
    ![30, 13, -1, 0], ![35, -4, 0, 0], ![35, -4, -1, 0], ![3, -25, 0, 0],
    ![32, -11, -1, 0], ![26, -12, -9, 0], ![27, 16, -1, 0], ![29, 13, -3, 0],
    ![32, -11, -2, 0], ![33, 9, -1, 0], ![32, -11, 0, 0], ![8, 22, -5, 0],
    ![18, -22, -2, 0], ![22, -20, -1, 0], ![35, 0, -3, 0], ![18, -22, -3, 0],
    ![35, -2, -3, 0], ![25, -18, 0, 0], ![0, 21, -7, 0], ![35, -5, 0, 0],
    ![26, 17, -1, 0], ![12, -24, -1, 0], ![34, -7, -3, 0], ![7, -25, -1, 0]]

theorem candidate32Delta385InitialBlock039_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 39
        candidate32Delta385InitialBlock039 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 040 entry in the finite verification table. -/
def candidate32Delta385InitialBlock040 : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 25, -1, 0], ![34, -8, -1, 0], ![20, -21, 0, 0], ![15, -23, 0, 0],
    ![34, -8, 0, 0], ![35, 5, -1, 0], ![6, -25, 0, 0], ![26, -6, -11, 0],
    ![34, -8, -2, 0], ![33, -10, 0, 0], ![35, -4, -3, 0], ![29, -15, 0, 0],
    ![30, -14, 0, 0], ![31, -13, -2, 0], ![8, -25, -1, 0], ![27, -17, -1, 0],
    ![36, 0, 0, 0], ![35, -6, 0, 0], ![36, -1, 0, 0], ![31, -13, 0, 0], ![33, 3, 0, -1],
    ![36, 0, -1, 0], ![36, -1, -1, 0], ![35, -1, -4, 0], ![36, -2, 0, 0],
    ![32, -12, -1, 0], ![34, -7, -4, 0], ![27, -17, 0, 0], ![35, 6, -1, 0],
    ![22, 20, -1, 0], ![30, -11, -7, 0], ![36, 2, -1, 0]]

theorem candidate32Delta385InitialBlock040_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 40
        candidate32Delta385InitialBlock040 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 041 entry in the finite verification table. -/
def candidate32Delta385InitialBlock041 : Fin 32 → (Fin 4 → ℤ) :=
  ![![32, -12, 0, 0], ![30, 10, 0, -1], ![36, -3, 0, 0], ![26, -18, -3, 0],
    ![36, -3, -1, 0], ![31, 13, -1, 0], ![34, -9, 0, 0], ![18, 22, -1, 0],
    ![36, -2, -2, 0], ![13, -24, 0, 0], ![36, 3, -1, 0], ![35, -7, 0, 0],
    ![26, -18, 0, 0], ![33, -11, -1, 0], ![26, 15, -5, 0], ![31, -13, -4, 0],
    ![36, -4, 0, 0], ![23, -20, 0, 0], ![10, -25, -1, 0], ![33, -11, 0, 0],
    ![34, 9, -1, 0], ![25, -19, -1, 0], ![27, 16, -3, 0], ![35, 7, -1, 0],
    ![4, -26, -2, 0], ![36, 4, -1, 0], ![33, -4, -7, 0], ![34, 0, 0, -1],
    ![30, -15, -1, 0], ![29, -16, -2, 0], ![29, -16, -1, 0], ![36, -2, -3, 0]]

theorem candidate32Delta385InitialBlock041_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 41
        candidate32Delta385InitialBlock041 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 042 entry in the finite verification table. -/
def candidate32Delta385InitialBlock042 : Fin 32 → (Fin 4 → ℤ) :=
  ![![31, -14, -1, 0], ![31, -14, -2, 0], ![36, -5, 0, 0], ![25, -19, 0, 0],
    ![14, -24, 0, 0], ![21, 21, -1, 0], ![30, -15, 0, 0], ![34, -10, -1, 0],
    ![0, -26, 0, 0], ![35, -8, 0, 0], ![32, -13, -1, 0], ![36, 2, -3, 0],
    ![34, -10, 0, 0], ![35, -8, -2, 0], ![15, -24, -1, 0], ![31, -13, -5, 0],
    ![35, 6, -3, 0], ![3, -26, 0, 0], ![32, -13, 0, 0], ![4, -26, -5, 0],
    ![27, -18, -1, 0], ![32, 8, 0, -1], ![22, -21, 0, 0], ![36, -6, -1, 0],
    ![36, -6, 0, 0], ![37, 0, 0, 0], ![33, -12, -1, 0], ![37, -1, 0, 0], ![31, 14, -1, 0],
    ![33, -12, -2, 0], ![37, 0, -1, 0], ![37, -1, -1, 0]]

theorem candidate32Delta385InitialBlock042_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 42
        candidate32Delta385InitialBlock042 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 043 entry in the finite verification table. -/
def candidate32Delta385InitialBlock043 : Fin 32 → (Fin 4 → ℤ) :=
  ![![24, -20, 0, 0], ![37, -2, 0, 0], ![26, -3, -12, 0], ![36, 6, -1, 0],
    ![37, -2, -1, 0], ![29, 15, -3, 0], ![18, -23, 0, 0], ![35, -9, -1, 0],
    ![37, 2, -1, 0], ![21, -22, -2, 0], ![33, -12, -3, 0], ![37, -3, 0, 0],
    ![6, -26, 0, 0], ![37, -3, -1, 0], ![34, 9, -3, 0], ![34, 4, 0, -1], ![36, -7, -1, 0],
    ![37, -2, -2, 0], ![36, -7, 0, 0], ![37, 3, -1, 0], ![34, -11, -2, 0],
    ![15, 23, -3, 0], ![34, -11, 0, 0], ![13, -25, -1, 0], ![27, 18, -1, 0],
    ![37, -4, 0, 0], ![37, -4, -1, 0], ![27, 17, -3, 0], ![32, 9, 0, -1],
    ![29, -17, -2, 0], ![36, 7, -1, 0], ![32, -14, -1, 0]]

theorem candidate32Delta385InitialBlock043_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 43
        candidate32Delta385InitialBlock043 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 044 entry in the finite verification table. -/
def candidate32Delta385InitialBlock044 : Fin 32 → (Fin 4 → ℤ) :=
  ![![16, -24, 0, 0], ![21, -22, 0, 0], ![37, 4, -1, 0], ![31, -15, 0, 0],
    ![30, -16, 0, 0], ![37, -4, -2, 0], ![34, 11, -1, 0], ![30, 10, -7, 0],
    ![32, -14, 0, 0], ![13, -22, -10, 0], ![36, -7, -3, 0], ![37, -5, 0, 0],
    ![35, -10, -1, 0], ![36, -8, -1, 0], ![26, 19, -1, 0], ![37, -3, -3, 0],
    ![36, -8, 0, 0], ![35, -10, 0, 0], ![14, -25, -1, 0], ![33, -13, 0, 0],
    ![36, -8, -2, 0], ![37, 5, -1, 0], ![0, -27, -4, 0], ![31, 15, -1, 0],
    ![28, -18, 0, 0], ![9, -26, 0, 0], ![37, -4, -3, 0], ![32, 14, -1, 0],
    ![21, 22, -1, 0], ![36, 8, -1, 0], ![13, 24, -3, 0], ![27, -19, -3, 0]]

theorem candidate32Delta385InitialBlock044_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 44
        candidate32Delta385InitialBlock044 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 045 entry in the finite verification table. -/
def candidate32Delta385InitialBlock045 : Fin 32 → (Fin 4 → ℤ) :=
  ![![37, -6, -1, 0], ![37, -6, 0, 0], ![24, -21, -1, 0], ![26, -18, -7, 0],
    ![38, 0, 0, 0], ![33, 13, -1, 0], ![38, -1, 0, 0], ![19, 23, -1, 0],
    ![18, -24, -2, 0], ![38, 0, -1, 0], ![38, -1, -1, 0], ![27, -19, 0, 0],
    ![38, -2, 0, 0], ![34, -12, -3, 0], ![36, -9, -1, 0], ![38, -2, -1, 0],
    ![26, -20, -2, 0], ![18, -24, -1, 0], ![36, -9, 0, 0], ![1, -27, 0, 0],
    ![36, -9, -2, 0], ![35, -11, -1, 0], ![38, -3, 0, 0], ![12, -26, -3, 0],
    ![38, -3, -1, 0], ![37, -7, -1, 0], ![30, -17, -1, 0], ![37, -7, 0, 0],
    ![38, -2, -2, 0], ![27, 16, 0, -1], ![38, 3, -1, 0], ![7, -27, -3, 0]]

theorem candidate32Delta385InitialBlock045_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 45
        candidate32Delta385InitialBlock045 =
      true :=
  by decide +kernel

/-- The candidate 32 delta 385 initial block 046 entry in the finite verification table. -/
def candidate32Delta385InitialBlock046 : Fin 32 → (Fin 4 → ℤ) :=
  ![![36, 9, -1, 0], ![31, -16, 0, 0], ![32, -15, 0, 0], ![15, -25, 0, 0],
    ![38, -4, 0, 0], ![38, -4, -1, 0], ![30, -17, 0, 0], ![37, 7, -1, 0],
    ![23, -22, -1, 0], ![33, -14, 0, 0], ![26, 17, 0, -1], ![5, -27, 0, 0],
    ![24, 21, -1, 0], ![38, 4, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem candidate32Delta385InitialBlock046_checked :
    periodicTailInitialBlockCheck candidate32Delta385Matrix 1485 46
        candidate32Delta385InitialBlock046 =
      true :=
  by decide +kernel

end Freely290
