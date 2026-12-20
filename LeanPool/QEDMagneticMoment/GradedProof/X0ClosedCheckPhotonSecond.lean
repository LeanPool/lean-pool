/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedCheck

/-! # Closed-loop criterion certificates for order-five contractions -/

@[expose] public section

namespace QED.GradedProof.X0

open QED.TwoLoop.Enumeration (involutionsGpgg invs_gpgg_invol)

theorem closedCheck_gpgg : ClosedCheck involutionsGpgg invs_gpgg_invol := by
  decide +kernel

end QED.GradedProof.X0

end
