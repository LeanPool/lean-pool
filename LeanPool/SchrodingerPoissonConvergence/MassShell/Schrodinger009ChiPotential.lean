/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerDerivation at
27c3d0b032cb0b7c6a372ef8279217545df042cf. -/
module

public import LeanPool.SchrodingerPoissonConvergence.MassShell.Schrodinger008StrictCertificate

/-! SCHRODINGER-009: derive the potential from a chi rest-energy difference. -/

@[expose] public section

namespace SchrodingerFormal

noncomputable section


theorem c40_native_mass_is_reference_mass_plus_potential
    (chi referenceChi : ℝ) :
    c40NativeRestMass chi =
      c40NativeRestMass referenceChi + c40ChiDerivedPotential chi referenceChi := by
  unfold c40ChiDerivedPotential
  ring

theorem schrodinger_stage09 : SchrodingerStage09 := by
  intro chi referenceChi
  exact c40_native_mass_is_reference_mass_plus_potential chi referenceChi

end
end SchrodingerFormal
