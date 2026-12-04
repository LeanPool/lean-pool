/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CosetParity
public import LeanPool.Freely290.Candidate25PrimeRational281Packed

/-! # Candidate 32 coset parity 108

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the candidate 32 coset parity 108 table. -/
def candidate32CosetParity108Code : OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  (4, 9, 8)

/-- The candidate 32 coset parity 108 source data used in the quadratic-form certificates. -/
abbrev candidate32CosetParity108Source :=
  candidate25PrimeRational281Matrix

private theorem candidate32CosetParity108Source_universal :
    Universal candidate32CosetParity108Source.toQuadraticForm' :=
  by
  refine candidate25PrimeRational281Packed_universal_of_comp ?_ LinearMap.id rfl
  intro n hn
  simp only [critical, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · refine ⟨![1, 0, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![0, -1, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![1, -1, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![0, 0, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![2, -1, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![0, -2, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![2, -1, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![2, -2, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![0, -3, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![-1, -2, -2, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![3, -2, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![1, -3, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![1, 2, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![2, -3, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![1, -3, -2, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![3, -3, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![0, 0, 0, -1], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![4, 1, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![2, -4, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![4, -3, 0, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![5, 0, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![5, -2, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![1, -5, -1, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![-2, -3, -4, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![-1, -4, -5, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![6, 1, -3, 0], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![-1, -9, -2, -1], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![6, 6, 0, -1], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel
  · refine ⟨![1, -12, 0, -1], ?_⟩
    rw [← matrixValue_eq_form]
    decide +kernel

private def candidate32CosetParity108Witnesses00 : Array (Fin 4 → ℤ) :=
  #[![1, 0, 0, 0], ![1, -1, 0, 0], ![0, 0, -1, 0], ![1, -1, -1, 0],
    ![3, 0, 0, 0], ![3, -1, 0, 0], ![0, 0, 0, -1], ![3, -1, -1, 0],
    ![3, -2, 0, 0], ![1, -3, 0, 0], ![4, 0, -1, 0], ![1, -2, -2, -1],
    ![5, 0, 0, 0], ![5, -1, 0, 0], ![3, -3, -1, 0], ![5, -1, -1, 0]]

private def candidate32CosetParity108Witnesses01 : Array (Fin 4 → ℤ) :=
  #[![5, -2, 0, 0], ![3, 3, -1, 0], ![2, -4, -1, 0], ![-1, -4, 0, -1],
    ![3, -4, 0, 0], ![5, -3, 0, 0], ![5, -3, -1, 0], ![6, -2, -1, 0],
    ![7, 0, 0, 0], ![7, -1, 0, 0], ![3, -4, -2, 0], ![7, -1, -1, 0],
    ![7, -2, 0, 0], ![3, -5, 0, 0], ![1, 5, -1, 0], ![4, -2, -3, 0]]

private def candidate32CosetParity108Witnesses02 : Array (Fin 4 → ℤ) :=
  #[![0, -4, -3, 0], ![7, -3, 0, 0], ![8, 0, -1, 0], ![0, -6, -1, 0],
    ![1, -6, 0, 0], ![5, -5, 0, 0], ![6, 4, -1, 0], ![8, 2, -1, 0],
    ![9, 0, 0, 0], ![9, -1, 0, 0], ![5, 5, -1, 0], ![9, -1, -1, 0],
    ![9, -2, 0, 0], ![6, -4, -2, -1], ![7, -4, -2, 0], ![6, 2, -3, 0]]

private def candidate32CosetParity108Witnesses03 : Array (Fin 4 → ℤ) :=
  #[![5, -6, 0, 0], ![9, -3, 0, 0], ![9, -3, -1, 0], ![7, -3, -3, 0],
    ![10, 0, -1, 0], ![3, -7, 0, 0], ![7, 5, -1, 0], ![10, -2, -1, 0],
    ![9, -4, 0, 0], ![10, 2, -1, 0], ![2, 6, -2, -1], ![6, 6, -1, 0],
    ![11, 0, 0, 0], ![11, -1, 0, 0], ![0, -8, -1, 0], ![11, -1, -1, 0]]

private def candidate32CosetParity108Witnesses04 : Array (Fin 4 → ℤ) :=
  #[![11, -2, 0, 0], ![9, -5, 0, 0], ![10, -4, -1, 0], ![8, -6, -1, 0],
    ![3, -8, 0, 0], ![11, -3, 0, 0], ![11, -3, -1, 0], ![0, 2, -5, 0],
    ![7, -7, -1, 0], ![7, -7, 0, 0], ![12, 0, -1, 0], ![4, 6, -3, 0],
    ![11, -4, 0, 0], ![12, -2, -1, 0], ![4, 8, -1, 0], ![12, 2, -1, 0]]

private def candidate32CosetParity108Witnesses05 : Array (Fin 4 → ℤ) :=
  #[![6, -8, -1, 0], ![1, -9, 0, 0], ![11, -4, -2, 0], ![3, -9, -1, 0],
    ![13, 0, 0, 0], ![13, -1, 0, 0], ![3, -9, -2, 0], ![13, -1, -1, 0],
    ![13, -2, 0, 0], ![9, -7, 0, 0], ![11, 5, -1, 0], ![10, 6, -1, 0],
    ![12, 4, -1, 0], ![13, -3, 0, 0], ![13, -3, -1, 0], ![9, 7, -1, 0]]

private def candidate32CosetParity108Witnesses06 : Array (Fin 4 → ℤ) :=
  #[![11, -6, 0, 0], ![13, 3, -1, 0], ![0, 8, -3, 0], ![2, -10, -1, 0],
    ![13, -4, 0, 0], ![12, 2, -3, 0], ![8, 8, -1, 0], ![14, -2, -1, 0],
    ![9, -8, 0, 0], ![7, -9, 0, 0], ![13, -4, -2, 0], ![12, -6, -1, 0],
    ![11, -7, -1, 0], ![13, -5, 0, 0], ![13, 0, 0, -1], ![13, -3, -3, 0]]

private def candidate32CosetParity108Witnesses07 : Array (Fin 4 → ℤ) :=
  #[![15, 0, 0, 0], ![15, -1, 0, 0], ![14, -4, -1, 0], ![15, -1, -1, 0],
    ![15, -2, 0, 0], ![10, 6, -3, 0], ![14, 4, -1, 0], ![9, -9, -1, 0],
    ![13, -6, 0, 0], ![15, -3, 0, 0], ![15, -3, -1, 0], ![13, -1, -4, 0],
    ![11, -8, 0, 0], ![3, -11, 0, 0], ![11, -8, -2, 0], ![14, 2, -3, 0]]

private def candidate32CosetParity108Witnesses08 : Array (Fin 4 → ℤ) :=
  #[![15, -4, 0, 0], ![8, -10, -1, 0], ![16, 0, -1, 0], ![3, -11, -3, 0],
    ![13, -7, -1, 0], ![13, -7, 0, 0], ![12, -8, -1, 0], ![16, 2, -1, 0],
    ![13, -7, -2, 0], ![15, -5, 0, 0], ![8, -8, -5, 0], ![14, 6, -1, 0],
    ![9, -10, 0, 0], ![11, -9, 0, 0], ![15, 5, -1, 0], ![9, -9, -4, 0]]

private def candidate32CosetParity108Witnesses09 : Array (Fin 4 → ℤ) :=
  #[![17, 0, 0, 0], ![17, -1, 0, 0], ![3, -12, -2, 0], ![17, -1, -1, 0],
    ![17, -2, 0, 0], ![14, 4, -2, -1], ![13, -8, -2, 0], ![16, -2, -3, 0],
    ![0, 12, -1, 0], ![17, -3, 0, 0], ![17, -3, -1, 0], ![6, 10, -3, 0],
    ![5, -12, 0, 0], ![17, 3, -1, 0], ![9, -11, -1, 0], ![13, -7, -4, 0]]

private def candidate32CosetParity108Witnesses10 : Array (Fin 4 → ℤ) :=
  #[![17, -4, 0, 0], ![15, -7, 0, 0], ![15, 2, 2, -1], ![16, -6, -1, 0],
    ![18, 0, -1, 0], ![13, -9, 0, 0], ![17, -4, -2, 0], ![18, -2, -1, 0],
    ![7, -12, 0, 0], ![17, -5, 0, 0], ![6, 12, -1, 0], ![17, -3, -3, 0],
    ![13, 9, -1, 0], ![3, -13, 0, 0], ![17, 5, -1, 0], ![2, 12, -2, -1]]

private def candidate32CosetParity108Witnesses11 : Array (Fin 4 → ℤ) :=
  #[![15, -8, 0, 0], ![5, -13, -1, 0], ![18, -4, -1, 0], ![12, 10, -1, 0],
    ![19, 0, 0, 0], ![19, -1, 0, 0], ![18, 4, -1, 0], ![19, -1, -1, 0],
    ![19, -2, 0, 0], ![18, -2, -3, 0], ![2, 12, -3, 0], ![11, -11, -3, 0],
    ![17, -4, -2, -1], ![19, -3, 0, 0], ![19, -3, -1, 0], ![15, -9, -1, 0]]

private def candidate32CosetParity108Witnesses12 : Array (Fin 4 → ℤ) :=
  #[![17, -7, -1, 0], ![17, -7, 0, 0], ![15, -9, -2, 0], ![14, -10, -1, 0],
    ![19, -4, 0, 0], ![18, -6, -1, 0], ![16, 8, -1, 0], ![17, 7, -1, 0],
    ![3, -14, 0, 0], ![13, 9, -3, 0], ![20, 0, -1, 0], ![18, 6, -1, 0],
    ![11, -12, 0, 0], ![19, -5, 0, 0], ![9, -13, -2, 0], ![20, 2, -1, 0]]

private def candidate32CosetParity108Witnesses13 : Array (Fin 4 → ℤ) :=
  #[![17, -8, 0, 0], ![9, -13, 0, 0], ![19, 5, -1, 0], ![18, -6, -3, 0],
    ![15, -10, 0, 0], ![13, 11, -1, 0], ![13, -8, -6, 0], ![6, -14, -3, 0],
    ![19, -6, 0, 0], ![14, -2, -7, 0], ![9, 13, -1, 0], ![19, -1, -4, 0],
    ![21, 0, 0, 0], ![21, -1, 0, 0], ![20, 0, -3, 0], ![21, -1, -1, 0]]

private def candidate32CosetParity108Witnesses14 : Array (Fin 4 → ℤ) :=
  #[![21, -2, 0, 0], ![17, -9, 0, 0], ![17, -9, -2, 0], ![19, -4, -2, -1],
    ![13, -12, 0, 0], ![21, -3, 0, 0], ![21, -3, -1, 0], ![4, -14, -5, 0],
    ![18, 8, -1, 0], ![15, -11, 0, 0], ![17, -9, -3, 0], ![20, -6, -1, 0],
    ![21, -4, 0, 0], ![5, -15, 0, 0], ![14, -12, -1, 0], ![3, 15, -1, 0]]

private def candidate32CosetParity108Witnesses15 : Array (Fin 4 → ℤ) :=
  #[![13, -11, -5, 0], ![20, 6, -1, 0], ![21, -4, -2, 0], ![11, -13, -4, 0],
    ![19, -8, 0, 0], ![21, -5, 0, 0], ![19, -8, -2, 0], ![22, -2, -1, 0],
    ![9, -14, -4, 0], ![7, -15, 0, 0], ![21, 5, -1, 0], ![9, 13, -3, 0],
    ![2, -16, -1, 0], ![13, -13, 0, 0], ![15, -12, -2, 0], ![10, 14, -1, 0]]

private def candidate32CosetParity108Witnesses16 : Array (Fin 4 → ℤ) :=
  #[![21, -6, 0, 0], ![6, 14, -3, 0], ![22, -4, -1, 0], ![19, -9, -1, 0],
    ![3, -16, 0, 0], ![19, -9, 0, 0], ![22, 4, -1, 0], ![12, -14, -1, 0],
    ![23, 0, 0, 0], ![23, -1, 0, 0], ![0, 16, -1, 0], ![23, -1, -1, 0],
    ![23, -2, 0, 0], ![21, -7, 0, 0], ![20, 8, -1, 0], ![22, 2, -3, 0]]

private def candidate32CosetParity108Witnesses17 : Array (Fin 4 → ℤ) :=
  #[![21, -7, -2, 0], ![23, -3, 0, 0], ![23, -3, -1, 0], ![21, 7, -1, 0],
    ![23, -2, -2, 0], ![23, 3, -1, 0], ![15, -13, -2, 0], ![9, 14, -2, -1],
    ![23, -4, 0, 0], ![15, -13, 0, 0], ![8, -16, -1, 0], ![22, 6, -1, 0],
    ![21, -8, 0, 0], ![11, -15, 0, 0], ![23, -4, -2, 0], ![3, -17, -1, 0]]

private def candidate32CosetParity108Witnesses18 : Array (Fin 4 → ℤ) :=
  #[![17, -12, 0, 0], ![23, -5, 0, 0], ![24, 0, -1, 0], ![23, -3, -3, 0],
    ![13, -14, -4, 0], ![3, -17, 0, 0], ![23, 5, -1, 0], ![24, 2, -1, 0],
    ![9, -16, 0, 0], ![20, -10, -1, 0], ![19, -11, -1, 0], ![21, -9, -1, 0],
    ![23, -6, 0, 0], ![21, -9, 0, 0], ![18, -12, -1, 0], ![14, 14, -1, 0]]

private def candidate32CosetParity108Witnesses19 : Array (Fin 4 → ℤ) :=
  #[![24, -4, -1, 0], ![0, -6, -11, 0], ![7, -17, -2, 0], ![20, 10, -1, 0],
    ![15, -14, 0, 0], ![13, -15, 0, 0], ![17, -13, -2, 0], ![24, -2, -3, 0],
    ![25, 0, 0, 0], ![25, -1, 0, 0], ![18, 12, -1, 0], ![25, -1, -1, 0],
    ![25, -2, 0, 0], ![0, -18, -1, 0], ![15, -14, -2, -1], ![23, 7, -1, 0]]

private def candidate32CosetParity108Witnesses20 : Array (Fin 4 → ℤ) :=
  #[![21, -10, 0, 0], ![25, -3, 0, 0], ![25, -3, -1, 0], ![24, -6, -1, 0],
    ![19, -12, 0, 0], ![25, 3, -1, 0], ![12, -16, -3, 0], ![4, -18, -3, 0],
    ![25, -4, 0, 0], ![9, -17, 0, 0], ![23, -8, -2, 0], ![20, -10, 0, -1],
    ![15, -15, -1, 0], ![16, 14, -1, 0], ![25, -4, -2, 0], ![6, -18, -1, 0]]

private def candidate32CosetParity108Witnesses21 : Array (Fin 4 → ℤ) :=
  #[![5, -18, 0, 0], ![25, -5, 0, 0], ![21, -11, -1, 0], ![22, -10, -1, 0],
    ![17, -14, 0, 0], ![21, -11, 0, 0], ![25, 5, -1, 0], ![26, -2, -1, 0],
    ![13, -16, -2, -1], ![23, -9, 0, 0], ![23, -9, -2, 0], ![15, 15, -1, 0],
    ![25, -6, 0, 0], ![19, -13, 0, 0], ![24, -8, -1, 0], ![8, -18, -3, 0]]

private def candidate32CosetParity108Witnesses22 : Array (Fin 4 → ℤ) :=
  #[![23, 9, -1, 0], ![18, -14, -1, 0], ![26, -4, -1, 0], ![24, 6, -3, 0],
    ![9, -18, -2, 0], ![21, -10, -4, -1], ![26, 4, -1, 0], ![18, -14, -3, 0],
    ![25, -7, -1, 0], ![25, -7, 0, 0], ![21, -12, -2, 0], ![19, -13, -4, 0],
    ![27, 0, 0, 0], ![27, -1, 0, 0], ![5, -19, -1, 0], ![27, -1, -1, 0]]

private def candidate32CosetParity108Witnesses23 : Array (Fin 4 → ℤ) :=
  #[![27, -2, 0, 0], ![17, -15, 0, 0], ![26, -4, -3, 0], ![24, -6, -5, 0],
    ![19, -14, -2, 0], ![27, -3, 0, 0], ![27, -3, -1, 0], ![2, 18, -3, 0],
    ![25, -8, 0, 0], ![27, 3, -1, 0], ![16, -16, -1, 0], ![26, 6, -1, 0],
    ![27, -4, 0, 0], ![23, 9, -3, 0], ![23, -11, -1, 0], ![0, -18, -7, 0]]

private def candidate32CosetParity108Witnesses24 : Array (Fin 4 → ℤ) :=
  #[![11, -18, 0, 0], ![23, -11, 0, 0], ![27, -4, -2, 0], ![26, -6, -3, 0],
    ![19, -14, -4, 0], ![27, -5, 0, 0], ![1, -20, -2, 0], ![25, -9, -1, 0],
    ![0, -20, -1, 0], ![25, -9, 0, 0], ![28, 0, -1, 0], ![24, 10, -1, 0],
    ![21, -12, 0, -1], ![28, -2, -1, 0], ![21, 13, -1, 0], ![28, 2, -1, 0]]

private def candidate32CosetParity108Witnesses25 : Array (Fin 4 → ℤ) :=
  #[![27, -6, 0, 0], ![15, -17, 0, 0], ![5, -20, -2, 0], ![27, -1, -4, 0],
    ![3, -20, 0, 0], ![19, -15, 0, 0], ![23, -12, -2, 0], ![12, 18, -1, 0],
    ![23, -12, 0, 0], ![26, 2, -5, 0], ![6, -20, -1, 0], ![23, -7, -7, 0],
    ![25, -10, 0, 0], ![27, -7, 0, 0], ![11, -19, -1, 0], ![19, 15, -1, 0]]

private def candidate32CosetParity108Witnesses26 : Array (Fin 4 → ℤ) :=
  #[![21, -14, 0, 0], ![14, -18, -3, 0], ![22, -12, -5, 0], ![27, 7, -1, 0],
    ![29, 0, 0, 0], ![29, -1, 0, 0], ![0, 0, -13, 0], ![29, -1, -1, 0],
    ![29, -2, 0, 0], ![27, -7, -3, 0], ![17, -17, -2, 0], ![28, -6, -1, 0],
    ![27, -8, 0, 0], ![29, -3, 0, 0], ![29, -3, -1, 0], ![21, 13, -3, 0]]

private def candidate32CosetParity108Witnesses27 : Array (Fin 4 → ℤ) :=
  #[![29, -2, -2, 0], ![25, -11, 0, 0], ![3, -21, -2, 0], ![26, -10, -1, 0],
    ![29, -4, 0, 0], ![3, -21, -1, 0], ![13, -19, -1, 0], ![25, -11, -3, 0],
    ![9, -20, 0, 0], ![1, -21, 0, 0], ![23, 13, -1, 0], ![27, -9, -1, 0],
    ![17, 17, -1, 0], ![29, -5, 0, 0], ![27, -9, -2, 0], ![22, 14, -1, 0]]

private def candidate32CosetParity108Witnesses28 : Array (Fin 4 → ℤ) :=
  #[![4, -20, 2, -1], ![15, 17, -3, 0], ![29, 5, -1, 0], ![25, -11, -4, 0],
    ![30, 0, -1, 0], ![5, -21, 0, 0], ![28, -8, -1, 0], ![30, -2, -1, 0],
    ![29, -6, 0, 0], ![30, 2, -1, 0], ![3, 21, -1, 0], ![28, 6, -3, 0],
    ![23, -14, 0, 0], ![0, 14, -9, 0], ![28, 8, -1, 0], ![19, -17, -1, 0]]

private def candidate32CosetParity108Witnesses29 : Array (Fin 4 → ℤ) :=
  #[![27, -10, 0, 0], ![7, -21, 0, 0], ![30, -4, -1, 0], ![15, -19, -3, 0],
    ![17, -18, 0, 0], ![29, -7, 0, 0], ![30, 4, -1, 0], ![14, 18, -3, 0],
    ![29, -7, -2, 0], ![15, -19, 0, 0], ![13, -20, -2, 0], ![29, 7, -1, 0],
    ![21, -16, 0, 0], ![25, -13, -1, 0], ![26, -12, -1, 0], ![24, -14, -1, 0]]

private def candidate32CosetParity108Witnesses30 : Array (Fin 4 → ℤ) :=
  #[![31, 0, 0, 0], ![31, -1, 0, 0], ![27, -11, -1, 0], ![31, -1, -1, 0],
    ![31, -2, 0, 0], ![27, -11, 0, 0], ![29, -8, -2, 0], ![28, 6, -2, -1],
    ![3, -22, 0, 0], ![31, -3, 0, 0], ![31, -3, -1, 0], ![30, 6, -1, 0],
    ![22, -16, -1, 0], ![31, 3, -1, 0], ![9, 21, -1, 0], ![1, 21, -3, 0]]

private def candidate32CosetParity108Witnesses31 : Array (Fin 4 → ℤ) :=
  #[![31, -4, 0, 0], ![18, 18, -1, 0], ![17, -19, -1, 0], ![29, -9, -1, 0],
    ![26, 10, -2, -1], ![29, -9, 0, 0], ![31, -4, -2, 0], ![21, -17, -1, 0],
    ![19, -18, 0, 0], ![31, -5, 0, 0], ![27, -12, -2, 0], ![8, -22, -1, 0],
    ![27, -12, 0, 0], ![21, -17, 0, 0], ![31, 5, -1, 0], ![30, -2, -5, 0]]

private def candidate32CosetParity108Witnesses32 : Array (Fin 4 → ℤ) :=
  #[![15, -20, 0, 0], ![30, -4, -2, -1]]

private def candidate32CosetParity108Witness (n : ℕ) : Fin 4 → ℤ :=
  let i := n / 2
  if i < 256 then
    if i < 128 then
      if i < 64 then
        if i < 32 then
          if i < 16 then
            candidate32CosetParity108Witnesses00.getD i 0
          else
            candidate32CosetParity108Witnesses01.getD (i - 16) 0
        else
          if i < 48 then
            candidate32CosetParity108Witnesses02.getD (i - 32) 0
          else
            candidate32CosetParity108Witnesses03.getD (i - 48) 0
      else
        if i < 96 then
          if i < 80 then
            candidate32CosetParity108Witnesses04.getD (i - 64) 0
          else
            candidate32CosetParity108Witnesses05.getD (i - 80) 0
        else
          if i < 112 then
            candidate32CosetParity108Witnesses06.getD (i - 96) 0
          else
            candidate32CosetParity108Witnesses07.getD (i - 112) 0
    else
      if i < 192 then
        if i < 160 then
          if i < 144 then
            candidate32CosetParity108Witnesses08.getD (i - 128) 0
          else
            candidate32CosetParity108Witnesses09.getD (i - 144) 0
        else
          if i < 176 then
            candidate32CosetParity108Witnesses10.getD (i - 160) 0
          else
            candidate32CosetParity108Witnesses11.getD (i - 176) 0
      else
        if i < 224 then
          if i < 208 then
            candidate32CosetParity108Witnesses12.getD (i - 192) 0
          else
            candidate32CosetParity108Witnesses13.getD (i - 208) 0
        else
          if i < 240 then
            candidate32CosetParity108Witnesses14.getD (i - 224) 0
          else
            candidate32CosetParity108Witnesses15.getD (i - 240) 0
  else
    if i < 384 then
      if i < 320 then
        if i < 288 then
          if i < 272 then
            candidate32CosetParity108Witnesses16.getD (i - 256) 0
          else
            candidate32CosetParity108Witnesses17.getD (i - 272) 0
        else
          if i < 304 then
            candidate32CosetParity108Witnesses18.getD (i - 288) 0
          else
            candidate32CosetParity108Witnesses19.getD (i - 304) 0
      else
        if i < 352 then
          if i < 336 then
            candidate32CosetParity108Witnesses20.getD (i - 320) 0
          else
            candidate32CosetParity108Witnesses21.getD (i - 336) 0
        else
          if i < 368 then
            candidate32CosetParity108Witnesses22.getD (i - 352) 0
          else
            candidate32CosetParity108Witnesses23.getD (i - 368) 0
    else
      if i < 448 then
        if i < 416 then
          if i < 400 then
            candidate32CosetParity108Witnesses24.getD (i - 384) 0
          else
            candidate32CosetParity108Witnesses25.getD (i - 400) 0
        else
          if i < 432 then
            candidate32CosetParity108Witnesses26.getD (i - 416) 0
          else
            candidate32CosetParity108Witnesses27.getD (i - 432) 0
      else
        if i < 480 then
          if i < 464 then
            candidate32CosetParity108Witnesses28.getD (i - 448) 0
          else
            candidate32CosetParity108Witnesses29.getD (i - 464) 0
        else
          if i < 496 then
            candidate32CosetParity108Witnesses30.getD (i - 480) 0
          else
            if i < 512 then
              candidate32CosetParity108Witnesses31.getD (i - 496) 0
            else
              candidate32CosetParity108Witnesses32.getD (i - 512) 0

private theorem candidate32CosetParity108Witness_checked (r : Fin 1028)
    (h : r.val % 2 = 1) :
    matrixValue (oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32CosetParity108Code)
        (candidate32CosetParity108Witness r.val) =
      (r.val : ℤ) :=
  by
  let b : Fin 33 := ⟨r.val / 32, by omega⟩
  let j : Fin 32 := ⟨r.val % 32, by omega⟩
  have he : 32 * b.val + j.val = r.val := by dsimp [b, j]; omega
  have hc :
    ∀ t : Fin 33,
      ∀ u : Fin 32,
        32 * t.val + u.val < 1028 →
          (32 * t.val + u.val) % 2 = 1 →
            matrixValue
                (oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32CosetParity108Code)
                (candidate32CosetParity108Witness (32 * t.val + u.val)) =
              ((32 * t.val + u.val : ℕ) : ℤ) :=
    by
    intro t
    fin_cases t <;> decide +kernel
  have hl : 32 * b.val + j.val < 1028 := by rw [he]; exact r.isLt
  have hh : (32 * b.val + j.val) % 2 = 1 := by rw [he]; exact h
  simpa only [he] using hc b j hl hh

theorem candidate32CosetParity108_universal :
    Universal (oneTwoFiveNeighborThirtyTwoUpgradeForm candidate32CosetParity108Code) :=
  by
  refine
    candidate32_universal_of_coset_odd_and_even candidate32CosetParity108Code 1113 1028
      (by decide +kernel) ![0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] (by decide +kernel) ?_ ?_
  · intro r hr; refine ⟨candidate32CosetParity108Witness r.val, ?_⟩
    change
      (oneTwoFiveNeighborThirtyTwoUpgradeMatrix
              candidate32CosetParity108Code).toQuadraticForm'
          (candidate32CosetParity108Witness r.val) =
        (r.val : ℤ)
    rw [← matrixValue_eq_form]
    exact candidate32CosetParity108Witness_checked r hr
  · exact
      represents_even_of_checked_double (A :=
        oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32CosetParity108Code) (B :=
        candidate32CosetParity108Source) (T :=
        ![![0, 2, 0, 0], ![1, 0, 0, -4], ![0, 0, 1, -1], ![0, 0, 1, 1]])
        (by decide +kernel) candidate32CosetParity108Source_universal

end Freely290
