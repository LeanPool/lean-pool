/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CosetParity
public import LeanPool.Freely290.Candidate21FastShiftMask155

/-! # Candidate 32 coset parity 023

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the candidate 32 coset parity 023 table. -/
def candidate32CosetParity023Code : OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  (4, 3, 14)

/-- The candidate 32 coset parity 023 source data used in the quadratic-form certificates. -/
abbrev candidate32CosetParity023Source :=
  candidate21FullUpgradeQuadTarget 155

private theorem candidate32CosetParity023Source_universal :
    Universal candidate32CosetParity023Source.toQuadraticForm' := by
  exact candidate21FastShiftMask155_target_universal

private def candidate32CosetParity023Witnesses00 : Array (Fin 4 → ℤ) :=
  #[![1, 0, 0, 0], ![1, -1, 0, 0], ![0, 0, -1, 0], ![1, -1, -1, 0],
    ![3, 0, 0, 0], ![3, -1, 0, 0], ![0, 0, 0, -1], ![3, -1, -1, 0],
    ![3, -2, 0, 0], ![1, -3, 0, 0], ![4, 0, -1, 0], ![-1, -4, -2, -1],
    ![5, 0, 0, 0], ![5, -1, 0, 0], ![3, -3, -1, 0], ![5, -1, -1, 0]]

private def candidate32CosetParity023Witnesses01 : Array (Fin 4 → ℤ) :=
  #[![5, -2, 0, 0], ![3, 3, -1, 0], ![2, -4, -1, 0], ![2, 0, -2, -1],
    ![3, -4, 0, 0], ![5, -3, 0, 0], ![5, -3, -1, 0], ![6, -2, -1, 0],
    ![7, 0, 0, 0], ![7, -1, 0, 0], ![3, -4, -2, 0], ![7, -1, -1, 0],
    ![7, -2, 0, 0], ![3, -5, 0, 0], ![1, 5, -1, 0], ![4, -2, -3, 0]]

private def candidate32CosetParity023Witnesses02 : Array (Fin 4 → ℤ) :=
  #[![0, -4, -3, 0], ![7, -3, 0, 0], ![8, 0, -1, 0], ![0, -6, -1, 0],
    ![1, -6, 0, 0], ![5, -5, 0, 0], ![6, 4, -1, 0], ![8, 2, -1, 0],
    ![9, 0, 0, 0], ![9, -1, 0, 0], ![5, 5, -1, 0], ![9, -1, -1, 0],
    ![9, -2, 0, 0], ![3, 4, 0, -1], ![7, -4, -2, 0], ![6, 2, -3, 0]]

private def candidate32CosetParity023Witnesses03 : Array (Fin 4 → ℤ) :=
  #[![5, -6, 0, 0], ![9, -3, 0, 0], ![9, -3, -1, 0], ![7, -3, -3, 0],
    ![10, 0, -1, 0], ![3, -7, 0, 0], ![7, 5, -1, 0], ![10, -2, -1, 0],
    ![9, -4, 0, 0], ![10, 2, -1, 0], ![7, -6, -2, -1], ![6, 6, -1, 0],
    ![11, 0, 0, 0], ![11, -1, 0, 0], ![0, -8, -1, 0], ![11, -1, -1, 0]]

private def candidate32CosetParity023Witnesses04 : Array (Fin 4 → ℤ) :=
  #[![11, -2, 0, 0], ![9, -5, 0, 0], ![10, -4, -1, 0], ![8, -6, -1, 0],
    ![3, -8, 0, 0], ![11, -3, 0, 0], ![11, -3, -1, 0], ![0, 2, -5, 0],
    ![7, -7, -1, 0], ![7, -7, 0, 0], ![12, 0, -1, 0], ![4, 6, -3, 0],
    ![11, -4, 0, 0], ![12, -2, -1, 0], ![4, 8, -1, 0], ![12, 2, -1, 0]]

private def candidate32CosetParity023Witnesses05 : Array (Fin 4 → ℤ) :=
  #[![6, -8, -1, 0], ![1, -9, 0, 0], ![11, -4, -2, 0], ![3, -9, -1, 0],
    ![13, 0, 0, 0], ![13, -1, 0, 0], ![3, -9, -2, 0], ![13, -1, -1, 0],
    ![13, -2, 0, 0], ![9, -7, 0, 0], ![11, 5, -1, 0], ![10, 6, -1, 0],
    ![12, 4, -1, 0], ![13, -3, 0, 0], ![13, -3, -1, 0], ![9, 7, -1, 0]]

private def candidate32CosetParity023Witnesses06 : Array (Fin 4 → ℤ) :=
  #[![11, -6, 0, 0], ![13, 3, -1, 0], ![0, 8, -3, 0], ![2, -10, -1, 0],
    ![13, -4, 0, 0], ![12, 2, -3, 0], ![8, 8, -1, 0], ![14, -2, -1, 0],
    ![9, -8, 0, 0], ![7, -9, 0, 0], ![13, -4, -2, 0], ![12, -6, -1, 0],
    ![11, -7, -1, 0], ![13, -5, 0, 0], ![13, 0, 0, -1], ![13, -3, -3, 0]]

private def candidate32CosetParity023Witnesses07 : Array (Fin 4 → ℤ) :=
  #[![15, 0, 0, 0], ![15, -1, 0, 0], ![14, -4, -1, 0], ![15, -1, -1, 0],
    ![15, -2, 0, 0], ![10, 6, -3, 0], ![14, 4, -1, 0], ![9, -9, -1, 0],
    ![13, -6, 0, 0], ![15, -3, 0, 0], ![15, -3, -1, 0], ![13, -1, -4, 0],
    ![11, -8, 0, 0], ![3, -11, 0, 0], ![11, -8, -2, 0], ![14, 2, -3, 0]]

private def candidate32CosetParity023Witnesses08 : Array (Fin 4 → ℤ) :=
  #[![15, -4, 0, 0], ![8, -10, -1, 0], ![16, 0, -1, 0], ![3, -11, -3, 0],
    ![13, -7, -1, 0], ![13, -7, 0, 0], ![12, -8, -1, 0], ![16, 2, -1, 0],
    ![13, -7, -2, 0], ![15, -5, 0, 0], ![8, -8, -5, 0], ![14, 6, -1, 0],
    ![9, -10, 0, 0], ![11, -9, 0, 0], ![15, 5, -1, 0], ![9, -9, -4, 0]]

private def candidate32CosetParity023Witnesses09 : Array (Fin 4 → ℤ) :=
  #[![17, 0, 0, 0], ![17, -1, 0, 0], ![3, -12, -2, 0], ![17, -1, -1, 0],
    ![17, -2, 0, 0], ![15, 0, -2, -1], ![13, -8, -2, 0], ![16, -2, -3, 0],
    ![0, 12, -1, 0], ![17, -3, 0, 0], ![17, -3, -1, 0], ![6, 10, -3, 0],
    ![5, -12, 0, 0], ![17, 3, -1, 0], ![9, -11, -1, 0], ![13, -7, -4, 0]]

private def candidate32CosetParity023Witnesses10 : Array (Fin 4 → ℤ) :=
  #[![17, -4, 0, 0], ![15, -7, 0, 0], ![15, 2, -2, -1], ![16, -6, -1, 0],
    ![18, 0, -1, 0], ![13, -9, 0, 0], ![17, -4, -2, 0], ![18, -2, -1, 0],
    ![7, -12, 0, 0], ![17, -5, 0, 0], ![6, 12, -1, 0], ![17, -3, -3, 0],
    ![13, 9, -1, 0], ![3, -13, 0, 0], ![17, 5, -1, 0], ![16, -6, -2, -1]]

private def candidate32CosetParity023Witnesses11 : Array (Fin 4 → ℤ) :=
  #[![15, -8, 0, 0], ![5, -13, -1, 0], ![18, -4, -1, 0], ![12, 10, -1, 0],
    ![19, 0, 0, 0], ![19, -1, 0, 0], ![18, 4, -1, 0], ![19, -1, -1, 0],
    ![19, -2, 0, 0], ![18, -2, -3, 0], ![2, 12, -3, 0], ![11, -11, -3, 0],
    ![14, -10, -2, -1], ![19, -3, 0, 0], ![19, -3, -1, 0], ![15, -9, -1, 0]]

private def candidate32CosetParity023Witnesses12 : Array (Fin 4 → ℤ) :=
  #[![17, -7, -1, 0], ![17, -7, 0, 0], ![15, -9, -2, 0], ![14, -10, -1, 0],
    ![19, -4, 0, 0], ![18, -6, -1, 0], ![16, 8, -1, 0], ![17, 7, -1, 0],
    ![3, -14, 0, 0], ![13, 9, -3, 0], ![20, 0, -1, 0], ![18, 6, -1, 0],
    ![11, -12, 0, 0], ![19, -5, 0, 0], ![9, -13, -2, 0], ![20, 2, -1, 0]]

private def candidate32CosetParity023Witnesses13 : Array (Fin 4 → ℤ) :=
  #[![17, -8, 0, 0], ![9, -13, 0, 0], ![19, 5, -1, 0], ![18, -6, -3, 0],
    ![15, -10, 0, 0], ![13, 11, -1, 0], ![13, -8, -6, 0], ![6, -14, -3, 0],
    ![19, -6, 0, 0], ![14, -2, -7, 0], ![9, 13, -1, 0], ![19, -1, -4, 0],
    ![21, 0, 0, 0], ![21, -1, 0, 0], ![20, 0, -3, 0], ![21, -1, -1, 0]]

private def candidate32CosetParity023Witnesses14 : Array (Fin 4 → ℤ) :=
  #[![21, -2, 0, 0], ![17, -9, 0, 0], ![17, -9, -2, 0], ![14, -12, 0, -1],
    ![13, -12, 0, 0], ![21, -3, 0, 0], ![21, -3, -1, 0], ![4, -14, -5, 0],
    ![18, 8, -1, 0], ![15, -11, 0, 0], ![17, -9, -3, 0], ![20, -6, -1, 0],
    ![21, -4, 0, 0], ![5, -15, 0, 0], ![14, -12, -1, 0], ![3, 15, -1, 0]]

private def candidate32CosetParity023Witnesses15 : Array (Fin 4 → ℤ) :=
  #[![13, -11, -5, 0], ![20, 6, -1, 0], ![21, -4, -2, 0], ![11, -13, -4, 0],
    ![19, -8, 0, 0], ![21, -5, 0, 0], ![19, -8, -2, 0], ![22, -2, -1, 0],
    ![9, -14, -4, 0], ![7, -15, 0, 0], ![21, 5, -1, 0], ![9, 13, -3, 0],
    ![2, -16, -1, 0], ![13, -13, 0, 0], ![15, -12, -2, 0], ![10, 14, -1, 0]]

private def candidate32CosetParity023Witnesses16 : Array (Fin 4 → ℤ) :=
  #[![21, -6, 0, 0], ![6, 14, -3, 0], ![22, -4, -1, 0], ![19, -9, -1, 0],
    ![3, -16, 0, 0], ![19, -9, 0, 0], ![22, 4, -1, 0], ![12, -14, -1, 0],
    ![23, 0, 0, 0], ![23, -1, 0, 0], ![0, 16, -1, 0], ![23, -1, -1, 0],
    ![23, -2, 0, 0], ![21, -7, 0, 0], ![20, 8, -1, 0], ![22, 2, -3, 0]]

private def candidate32CosetParity023Witnesses17 : Array (Fin 4 → ℤ) :=
  #[![21, -7, -2, 0], ![23, -3, 0, 0], ![23, -3, -1, 0], ![21, 7, -1, 0],
    ![23, -2, -2, 0], ![23, 3, -1, 0], ![15, -13, -2, 0], ![21, 2, -2, -1],
    ![23, -4, 0, 0]]

private def candidate32CosetParity023Witness (n : ℕ) : Fin 4 → ℤ :=
  let i := n / 2
  if i < 144 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          candidate32CosetParity023Witnesses00.getD i 0
        else
          candidate32CosetParity023Witnesses01.getD (i - 16) 0
      else
        if i < 48 then
          candidate32CosetParity023Witnesses02.getD (i - 32) 0
        else
          candidate32CosetParity023Witnesses03.getD (i - 48) 0
    else
      if i < 96 then
        if i < 80 then
          candidate32CosetParity023Witnesses04.getD (i - 64) 0
        else
          candidate32CosetParity023Witnesses05.getD (i - 80) 0
      else
        if i < 112 then
          candidate32CosetParity023Witnesses06.getD (i - 96) 0
        else
          if i < 128 then
            candidate32CosetParity023Witnesses07.getD (i - 112) 0
          else
            candidate32CosetParity023Witnesses08.getD (i - 128) 0
  else
    if i < 208 then
      if i < 176 then
        if i < 160 then
          candidate32CosetParity023Witnesses09.getD (i - 144) 0
        else
          candidate32CosetParity023Witnesses10.getD (i - 160) 0
      else
        if i < 192 then
          candidate32CosetParity023Witnesses11.getD (i - 176) 0
        else
          candidate32CosetParity023Witnesses12.getD (i - 192) 0
    else
      if i < 240 then
        if i < 224 then
          candidate32CosetParity023Witnesses13.getD (i - 208) 0
        else
          candidate32CosetParity023Witnesses14.getD (i - 224) 0
      else
        if i < 256 then
          candidate32CosetParity023Witnesses15.getD (i - 240) 0
        else
          if i < 272 then
            candidate32CosetParity023Witnesses16.getD (i - 256) 0
          else
            candidate32CosetParity023Witnesses17.getD (i - 272) 0

private theorem candidate32CosetParity023Witness_checked (r : Fin 563)
    (h : r.val % 2 = 1) :
    matrixValue (oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32CosetParity023Code)
        (candidate32CosetParity023Witness r.val) =
      (r.val : ℤ) :=
  by
  let b : Fin 18 := ⟨r.val / 32, by omega⟩
  let j : Fin 32 := ⟨r.val % 32, by omega⟩
  have he : 32 * b.val + j.val = r.val := by dsimp [b, j]; omega
  have hc :
    ∀ t : Fin 18,
      ∀ u : Fin 32,
        32 * t.val + u.val < 563 →
          (32 * t.val + u.val) % 2 = 1 →
            matrixValue
                (oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32CosetParity023Code)
                (candidate32CosetParity023Witness (32 * t.val + u.val)) =
              ((32 * t.val + u.val : ℕ) : ℤ) :=
    by
    intro t
    fin_cases t <;> decide +kernel
  have hl : 32 * b.val + j.val < 563 := by rw [he]; exact r.isLt
  have hh : (32 * b.val + j.val) % 2 = 1 := by rw [he]; exact h
  simpa only [he] using hc b j hl hh

theorem candidate32CosetParity023_universal :
    Universal (oneTwoFiveNeighborThirtyTwoUpgradeForm candidate32CosetParity023Code) :=
  by
  refine
    candidate32_universal_of_coset_odd_and_even candidate32CosetParity023Code 609 563
      (by decide +kernel) ![0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] (by decide +kernel) ?_ ?_
  · intro r hr; refine ⟨candidate32CosetParity023Witness r.val, ?_⟩
    change
      (oneTwoFiveNeighborThirtyTwoUpgradeMatrix
              candidate32CosetParity023Code).toQuadraticForm'
          (candidate32CosetParity023Witness r.val) =
        (r.val : ℤ)
    rw [← matrixValue_eq_form]
    exact candidate32CosetParity023Witness_checked r hr
  · exact
      represents_even_of_checked_double (A :=
        oneTwoFiveNeighborThirtyTwoUpgradeMatrix candidate32CosetParity023Code) (B :=
        candidate32CosetParity023Source) (T :=
        ![![0, 2, 0, -6], ![1, 0, 1, -4], ![0, 0, 1, 1], ![0, 0, 1, -1]])
        (by decide +kernel) candidate32CosetParity023Source_universal

end Freely290
