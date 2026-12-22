/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import LeanPool.LiYau.DirichletForms.Forms.Basic

/-!
# Shifted energies

The energy norm is not the inherited norm on the submodule.
For now we work with its square; a separate energy Hilbert space is future work.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The shifted bilinear expression E(u,v) + α ⟪u,v⟫. -/
noncomputable def shifted (E : SymmetricForm H) (α : ℝ)
    (u v : E.domain) : ℝ :=
  E.form u v + α * inner ℝ (u : H) (v : H)

/-- The square of the energy norm for α = 1. -/
noncomputable def energyOne (E : SymmetricForm H) (u : E.domain) : ℝ :=
  E.energy u + ‖(u : H)‖ ^ 2

/-- The ambient norm is controlled by the shifted energy. -/
theorem norm_sq_le_energyOne (E : SymmetricForm H) (u : E.domain) :
    ‖(u : H)‖ ^ 2 ≤ E.energyOne u := by
  unfold energyOne
  linarith [E.energy_nonneg u]

/-- The squared energy norm is nonnegative. -/
theorem energyOne_nonneg (E : SymmetricForm H) (u : E.domain) :
    0 ≤ E.energyOne u :=
  le_trans (sq_nonneg ‖(u : H)‖) (E.norm_sq_le_energyOne u)

end DirichletForms.SymmetricForm
