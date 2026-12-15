/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Cover

/-! # Numerical data of actual certification measure tables -/

@[expose] public section

namespace BurnsideX.Proof

/-- Realization and additive geometry of the local measure rows. -/
structure RankCertificationMeasureRows (m N : ℕ)
    (lengths : Fin N → ℕ)
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (cost : Fin N → Bool → Bool → Bool → ℚ) : Prop where
  period_pos : ∀ j, 0 < lengths j
  represents : ∀ j own T l q, T ⊆ Finset.univ.erase j →
    (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) →
    (∀ i, j ⋖ i → (i ∈ T ↔ q = true)) →
    ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) /
      (lengths j : ℚ) = cost j l own q
  rectangle : ∀ j own, cost j false own false + cost j true own true =
    cost j true own false + cost j false own true
  left_boundary : ∀ j, (∀ i, ¬i ⋖ j) → ∀ own q, cost j false own q = cost j true own q
  right_boundary : ∀ j, (∀ i, ¬j ⋖ i) → ∀ l own, cost j l own false = cost j l own true

/-- A fixed orientation retains the integral part of any one row's measure
up to the two-ended allowance. -/
def RankCertificationCoupledReserve {N : ℕ} (cost : Fin N → Bool → Bool → Bool → ℚ) : Prop :=
  ∀ j own l q l' q' (k : ℕ), (k : ℚ) + 61 ≤ cost j l own q → (k : ℚ) < cost j l' own q'

/-- The bounds and reserve laws for the eight signed measure rows at each label. -/
structure RankCertificationMeasureTablesHypotheses (m n N : ℕ)
    (lengths : Fin N → ℕ)
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (cost : Fin N → Bool → Bool → Bool → ℚ) : Prop extends
      RankCertificationMeasureRows m N lengths signedOcc cost where
  lower : ∀ j l own q, 16 ≤ cost j l own q
  complement_budget : ∀ j l q,
    (n : ℚ) - 30 < cost j l false q + cost j l true q ∧
    cost j l false q + cost j l true q < (n : ℚ) + 30
  diameter : ∀ j own l q l' q',
    cost j l own q < cost j l' own q' + 62 ∧
    cost j l' own q' < cost j l own q + 62
  coupled_reserve : RankCertificationCoupledReserve cost

end BurnsideX.Proof
