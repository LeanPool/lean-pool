/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerDerivation at
27c3d0b032cb0b7c6a372ef8279217545df042cf. -/
module

public import LeanPool.SchrodingerPoissonConvergence.MassShell.SchrodingerDefinitions

/-! SCHRODINGER-001: c40 root-action mass handoff. -/

@[expose] public section

namespace SchrodingerFormal

noncomputable section


theorem c40_native_rest_mass_square (chi : ℝ) :
    c40NativeRestMass chi ^ 2 = c40OnsiteMassSquared chi := by
  unfold c40NativeRestMass c40OnsiteMassSquared
  exact sq_abs chi

theorem c40_vacuum_rest_mass :
    c40NativeRestMass c40Chi0 = 19 := by
  norm_num [c40NativeRestMass, c40Chi0]

theorem schrodinger_stage01 : SchrodingerStage01 := by
  intro chi
  exact c40_native_rest_mass_square chi

end
end SchrodingerFormal
