/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.CellSeries

/-! # MeshCosh

Part of the certified ternary Goldbach development. -/

@[expose] public section

open Real
namespace GoldbachEnergy

theorem mesh_cosh_series (h : ℝ) (j : ℕ) :
    Real.cosh (π * ((j : ℝ) * h)) =
      (Real.exp (π * h) ^ j + ((Real.exp (π * h))⁻¹) ^ j) / 2 := by
  rw [Real.cosh_eq, show π * ((j : ℝ) * h) = (j : ℝ) * (π * h) by ring,
    show - ((j : ℝ) * (π * h)) = (j : ℝ) * (-(π * h)) by ring,
    Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_neg]

end GoldbachEnergy
