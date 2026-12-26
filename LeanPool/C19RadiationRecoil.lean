/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Carrier
public import LeanPool.C19RadiationRecoil.ClearanceCheck

/-!
# Two recoil displacements of a material slab under a light pulse

Source: url:https://github.com/gpartin/LeanRadiationPressureDerivation/tree/b873e63f69c92bf80e6c5880820b53bd0ac0ee67
Authors: G. D. Partin
Status: verified
Main declarations: `RadiationPressure.recoil_experiment`,
  `RadiationPressure.Wide.first_interval_on_nine`, `RadiationPressure.Wide.next_interval_controls`,
  `RadiationPressure.Wide.followup_not_cleared_at_one_percent`
Tags: mathematical-physics, maxwell-equations, waves, lattice-field-theory
MSC: 78A25, 81T25
-/
