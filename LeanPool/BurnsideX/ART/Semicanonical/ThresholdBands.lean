/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega

/-! # Disjoint half-open threshold bands determine their binary labels -/

@[expose] public section

namespace ART

/-- The two adjacent half-open bands have no common point. The strict
lower endpoint retains the equality boundary between the bands. -/
theorem threshold_bit_eq_of_common_halfopen_band
    (base gap value : ℚ) (left right : Bool)
    (hleftLow : base + (if left then gap else 0) - gap < value)
    (hleftHigh : value ≤ base + (if left then gap else 0))
    (hrightLow : base + (if right then gap else 0) - gap < value)
    (hrightHigh : value ≤ base + (if right then gap else 0)) :
    left = right := by
  cases left with
  | false =>
    cases right with
    | false => rfl
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at hleftHigh hrightLow
      linarith only [hleftHigh, hrightLow]
  | true =>
    cases right with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at hleftLow hrightHigh
      linarith only [hleftLow, hrightHigh]
    | true => rfl

/-- A repeated window of actual numerical values in these bands forces
the corresponding binary overlap, including its last comparison. -/
theorem threshold_sequence_overlap_of_repeated_band_values
    (sequence : ℕ → Bool) (values : ℕ → ℚ) (base gap : ℚ)
    (start period : ℕ)
    (hband : ∀ q, start ≤ q → q ≤ start + 2 * period →
      base + (if sequence q then gap else 0) - gap < values q ∧
        values q ≤ base + (if sequence q then gap else 0))
    (hrepeat : ∀ j, j ≤ period → values (start + j) = values (start + period + j)) :
    ∀ j, j ≤ period → sequence (start + j) = sequence (start + period + j) := by
  intro j hj
  obtain ⟨hleftLow, hleftHigh⟩ := hband (start + j) (by omega) (by omega)
  obtain ⟨hrightLow, hrightHigh⟩ := hband (start + period + j) (by omega) (by omega)
  rw [← hrepeat j hj] at hrightLow hrightHigh
  exact threshold_bit_eq_of_common_halfopen_band base gap (values (start + j))
    (sequence (start + j)) (sequence (start + period + j))
      hleftLow hleftHigh hrightLow hrightHigh

end ART
