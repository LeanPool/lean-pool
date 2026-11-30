/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

/-!
Exact normal-form interface. This file defines the target structure and Prop;
the existence proof is in `C149.ProjectionPlaneNormalForm`.
-/

@[expose] public section

noncomputable section
open Matrix

namespace C149.ProjectionPlaneInterface

/-- Exactly N high/low planes for an actual projection on C^N+C^N.
All fields here are desired constructed outputs, not source assumptions. -/
structure PairedNormalForm {N : ℕ}
    (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) where
  /-- Unitary frame for the high block. -/
  high : Matrix.unitaryGroup (Fin N) ℂ
  /-- Unitary frame for the low block. -/
  low : Matrix.unitaryGroup (Fin N) ℂ
  /-- Diagonal coordinates in the high frame. -/
  h : Fin N → ℝ
  /-- Diagonal coordinates in the low frame. -/
  l : Fin N → ℝ
  /-- Off-diagonal couplings between the paired coordinates. -/
  r : Fin N → ℝ
  high_mem : ∀ i, 0 ≤ h i ∧ h i ≤ 1
  low_mem : ∀ i, 0 ≤ l i ∧ l i ≤ 1
  coupling_nonneg : ∀ i, 0 ≤ r i
  coupling_square : ∀ i, (r i)^2 = h i * (1 - h i)
  paired_or_singleton : ∀ i,
    (0 < h i ∧ h i < 1 ∧ l i = 1 - h i) ∨
      (r i = 0 ∧ (h i = 0 ∨ h i = 1) ∧ (l i = 0 ∨ l i = 1))
  conjugation :
    let U : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
      fromBlocks (high : Matrix (Fin N) (Fin N) ℂ) 0 0
        (low : Matrix (Fin N) (Fin N) ℂ)
    Uᴴ * P * U =
      fromBlocks (diagonal (fun i => (h i : ℂ))) (diagonal (fun i => (r i : ℂ)))
        (diagonal (fun i => (r i : ℂ))) (diagonal (fun i => (l i : ℂ)))

/-- The exact decomposition goal. Defining this Prop does not assert that it
holds; `C149.ProjectionPlaneNormalForm` proves it. -/
def ActualTwoProjectionDecompositionClaim : Prop :=
  ∀ (N : ℕ) (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ),
    P.IsHermitian → P * P = P → Nonempty (PairedNormalForm P)

end C149.ProjectionPlaneInterface
