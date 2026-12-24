/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryKernel
public import LeanPool.KPZDirectedLandscape.Airy.Vertical.Ai
import LeanPool.KPZDirectedLandscape.Airy.MqrFree.PositiveTimeScale
import LeanPool.KPZDirectedLandscape.Airy.Rays.RayDeformation

/-!
# Free Airy scaling at zero spatial argument

The normalized Airy ray integral supplies the input to positive-time scaling.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The free Airy kernel at zero spatial argument has the standard Airy scaling. -/
theorem freeAiry_zeroSpace_eq (r : Ioi (0 : ℝ)) (z v : ℝ) :
    airyKernel r 0 z v = r.val ^ (-(1 / 3) : ℝ) *
      airyAi (r.val ^ (-(1 / 3) : ℝ) * (v - z)) :=
  freeAiry_zeroSpace_eq_of_inputs airyAi_ray_integral r z v

end KPZDirectedLandscape.Airy
