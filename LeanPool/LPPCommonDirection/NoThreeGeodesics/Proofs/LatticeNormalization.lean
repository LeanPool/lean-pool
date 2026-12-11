/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Tactic

/-!
# Bounds for normalized lattice points

Dividing a signed lattice point by its taxicab norm places both coordinates in the closed
interval [−1, 1]. This bound gives a compact set for the passage-limit argument in Theorem 3.4
of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- Every normalized signed lattice point lies in the closed unit box (`eq:buslim`). -/
theorem normalizedLatticePoint_mem_box (z : Lattice) :
    normalizedLatticePoint z ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  -- Each coordinate is bounded in absolute value by the taxicab norm.
  have hnorm : 0 ≤ latticeNorm z := by
    dsimp [latticeNorm]
    positivity
  have hfirst : |(z.1 : ℝ)| ≤ latticeNorm z := by
    dsimp [latticeNorm]
    nlinarith [abs_nonneg (z.2 : ℝ)]
  have hsecond : |(z.2 : ℝ)| ≤ latticeNorm z := by
    dsimp [latticeNorm]
    nlinarith [abs_nonneg (z.1 : ℝ)]
  -- Dividing by the norm places both normalized coordinates in [-1, 1].
  have hfirstRatio : |(z.1 : ℝ) / latticeNorm z| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hnorm]
    exact div_le_one_of_le₀ hfirst hnorm
  have hsecondRatio : |(z.2 : ℝ) / latticeNorm z| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hnorm]
    exact div_le_one_of_le₀ hsecond hnorm
  change normalizedLatticePoint z ∈
    Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  exact ⟨abs_le.mp hfirstRatio, abs_le.mp hsecondRatio⟩

end LPP.NoThreeGeodesics
