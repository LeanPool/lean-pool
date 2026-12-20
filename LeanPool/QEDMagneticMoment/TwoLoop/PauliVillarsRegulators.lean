/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pauli–Villars regulators for the two-loop model -/

public section

namespace QED.TwoLoop

/-- The electron mass and regulator threshold admit two heavier masses whose coefficients
satisfy both Pauli–Villars moment conditions. -/
theorem exists_pauliVillars_regulators (m RM : ℝ) :
    ∃ M₁ M₂ c₁ c₂ : ℝ, m < M₁ ∧ m < M₂ ∧ RM < M₁ ∧ RM < M₂ ∧ 1 + c₁ + c₂ = 0 ∧
      m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 := by
  have hM : 0 < |m| + |RM| + 1 := by positivity
  refine ⟨|m| + |RM| + 1, 2 * (|m| + |RM| + 1),
    -1 - ((|m| + |RM| + 1) ^ 2 - m ^ 2) / (3 * (|m| + |RM| + 1) ^ 2),
    ((|m| + |RM| + 1) ^ 2 - m ^ 2) / (3 * (|m| + |RM| + 1) ^ 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [le_abs_self m, abs_nonneg RM]
  · linarith [le_abs_self m, abs_nonneg RM]
  · linarith [le_abs_self RM, abs_nonneg m]
  · linarith [le_abs_self RM, abs_nonneg m]
  · ring
  · field_simp
    ring

end QED.TwoLoop

end
