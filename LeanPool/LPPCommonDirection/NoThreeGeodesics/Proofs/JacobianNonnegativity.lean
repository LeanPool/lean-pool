/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DiscreteJacobian
import Mathlib.Tactic

/-!
# Nonnegative Jacobians for ordered cocycles

Three lattice fields in southeast order have a nonnegative discrete Jacobian at every vertex.
This is the nonnegativity stated at the start of Section 5 of *Geodesics with a common direction
in the planar corner growth model*, display `Jz>0`.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- Ordered adjacent cocycles give a nonnegative Jacobian at every vertex (Section 5, `Jz>0`). -/
theorem discreteJacobian_nonneg_of_southeast_order
    (B₁ B₂ B₃ : LatticeField)
    (horder₁₂ : cocycleSoutheastLE B₁ B₂)
    (horder₂₃ : cocycleSoutheastLE B₂ B₃) (z : Lattice) :
    0 ≤ J[B₁,B₂,B₃] z := by
  change 0 ≤
    (B₁ (z - e₁) z - B₂ (z - e₁) z) *
      (B₃ (z - e₂) z - B₂ (z - e₂) z)
  have heastTarget : (z - e₁) + e₁ = z := by
    ext <;> simp [latticeEast]
  have hnorthTarget : (z - e₂) + e₂ = z := by
    ext <;> simp [latticeNorth]
  have heast : B₂ (z - e₁) z ≤ B₁ (z - e₁) z := by
    simpa only [heastTarget] using (horder₁₂ (z - e₁)).1
  have hnorth : B₂ (z - e₂) z ≤ B₃ (z - e₂) z := by
    simpa only [hnorthTarget] using (horder₂₃ (z - e₂)).2
  exact mul_nonneg (sub_nonneg.mpr heast) (sub_nonneg.mpr hnorth)

end LPP.NoThreeGeodesics
