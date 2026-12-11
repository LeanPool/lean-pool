/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.PathWeight
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Fintype
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Nonempty
public import Mathlib.Data.Finset.Max

/-!
# Last passage

The maximum of all path weights from u to u + d; its family is proved finite and nonempty.
-/

@[expose] public section

namespace LPPDifferentiability

/-- The maximum of all path weights from u to u + d; its family is proved finite and nonempty. -/
noncomputable def lastPassage (ω : Environment) (u : Lattice) (d : ℕ × ℕ) : ℝ := by
  classical
  exact (Finset.univ.image (pathWeight ω : Path u d → ℝ)).max'
    (Finset.Nonempty.image (Finset.univ_nonempty) _)

end LPPDifferentiability
