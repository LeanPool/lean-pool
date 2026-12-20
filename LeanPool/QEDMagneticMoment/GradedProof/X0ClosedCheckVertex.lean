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

open QED.TwoLoop.Enumeration (involutionsGgC invs_ggC_invol involutionsGCg invs_gCg_invol
  involutionsCgg
  invs_Cgg_invol)

theorem closedCheck_ggC : ClosedCheck involutionsGgC invs_ggC_invol := by
  decide +kernel

theorem closedCheck_gCg : ClosedCheck involutionsGCg invs_gCg_invol := by
  decide +kernel

theorem closedCheck_Cgg : ClosedCheck involutionsCgg invs_Cgg_invol := by
  decide +kernel

end QED.GradedProof.X0

end
