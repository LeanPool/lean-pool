/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.LastPassage
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice
public import Mathlib.Data.EReal.Basic

/-!
# Finite tilted potential

The source finite tilted point-to-line value, including its stated -infinity case.
-/

@[expose] public section

open LPPDifferentiability
open scoped ENNReal

namespace LPP.Busemann

/-- The source finite tilted point-to-line value, including its stated -infinity case. -/
noncomputable def finiteTiltedPotential (ω : Environment) (h : ℝ × ℝ)
    (x : Lattice) (n : ℤ) : EReal := by
  classical
  if hx : x.1 + x.2 ≤ n then
    let m : ℕ := (n - (x.1 + x.2)).toNat
    let f : Fin (m + 1) → ℝ := fun k =>
      lastPassage ω x (k.val, m - k.val) +
        h.1 * (k.val : ℝ) + h.2 * ((m - k.val : ℕ) : ℝ)
    let values : Finset ℝ := Finset.univ.image f
    have hvalues : values.Nonempty :=
      Finset.Nonempty.image Finset.univ_nonempty f
    let maximum : ℝ := values.max' hvalues
    exact (maximum : EReal)
  else
    exact ⊥

end LPP.Busemann
