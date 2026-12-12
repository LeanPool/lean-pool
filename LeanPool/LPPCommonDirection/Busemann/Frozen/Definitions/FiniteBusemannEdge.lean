/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteTiltedPotential
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteTiltCoordinate

/-!
# Finite Busemann edge

The finite Busemann edge value; the inactive source boundary value is zero.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The finite Busemann edge value; the inactive source boundary value is zero. -/
noncomputable def finiteBusemannEdge (ω : Environment) (h : ℝ × ℝ)
    (x : Lattice) (n : ℤ) (i : Fin 2) : ℝ := by
  classical
  by_cases hx : x.1 + x.2 < n
  · have hx1 : (x + finiteEdgeStep i).1 + (x + finiteEdgeStep i).2 ≤ n := by
      simp [finiteEdgeStep]
      split_ifs <;> simp <;> omega
    exact (finiteTiltedPotential ω h x n).toReal -
      (finiteTiltedPotential ω h (x + finiteEdgeStep i) n).toReal -
      finiteTiltCoordinate h i
  · exact 0

end LPP.Busemann
