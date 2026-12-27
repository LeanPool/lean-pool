/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Carrier
public import LeanPool.C19RadiationRecoil.ImpulseFront

/-!
# Live-slab recoil and axial momentum balance on a cubic lattice

Source: url:https://github.com/gpartin/LeanRadiationPressureDerivation/tree/82f7d0f0da6f9a3c935c184cb531a795aafa9206
Authors: G. D. Partin
Status: verified
Main declarations: `RadiationPressure.recoil_experiment`,
  `RadiationPressure.Wide.first_interval_on_nine`, `RadiationPressure.Wide.next_interval_controls`,
  `RadiationPressure.Wide.followup_not_cleared_at_one_percent`,
  `StressEnergy.Momentum.native_ring_momentum_balance`,
  `RadiationPressure.Impulse.matched_impulse_over_window`,
  `RadiationPressure.Impulse.front_impulse_mismatch`
Tags: mathematical-physics, maxwell-equations, waves, lattice-field-theory
MSC: 78A25, 81T25
-/
