/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitParametricDerivatives
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Strict differentiability of the actual fixed-control capacity supports
its local inverse. Strict antitonicity below concerns the accepted scalar
slope itself, with no physical-profile hypothesis. -/

@[expose] public section


noncomputable section
namespace C149.QubitParametricDerivatives
open C149.DRE46Scalar C149.QubitLateScalar

theorem hasStrictDerivAt_R (v : ℝ) (hv : d < v) :
    HasStrictDerivAt R ((2*v-d)/(2*R v)) v := by
  have hv0 : 0 < v := by dsimp [d] at hv; linarith
  have hp : 0 < v*(v-d) := mul_pos hv0 (sub_pos.mpr hv)
  have hpoly : HasStrictDerivAt (fun z : ℝ => z*(z-d)) (2*v-d) v := by
    convert (hasStrictDerivAt_id v).mul ((hasStrictDerivAt_id v).sub_const d) using 1
    · rfl
    · dsimp
      ring
  change HasStrictDerivAt (fun z : ℝ => Real.sqrt (z*(z-d)))
    ((2*v-d)/(2*Real.sqrt (v*(v-d)))) v
  exact hpoly.sqrt (ne_of_gt hp)

theorem hasStrictDerivAt_mcap (v : ℝ) (hv : d < v) :
    HasStrictDerivAt mcap (mp v) v := by
  have hR := R_pos v hv
  change HasStrictDerivAt (fun z : ℝ => (z+R z)/2) (mp v) v
  convert ((hasStrictDerivAt_id v).add (hasStrictDerivAt_R v hv)).div_const 2 using 1
  · rfl
  · unfold mp
    field_simp [ne_of_gt hR]
    ring

theorem hasStrictDerivAt_C (v : ℝ) (hv : d < v) :
    HasStrictDerivAt C (1+mp v) v := by
  exact (hasStrictDerivAt_id v).add (hasStrictDerivAt_mcap v hv)

theorem slope_strictAnti : StrictAntiOn C149.DRE46Scalar.slope (Set.Ioi d) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi d)
  · intro v hv
    exact (continuousAt_slope v hv).continuousWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    exact slope_deriv_neg v hv

theorem slope_strictAntiOn_Ioc :
    StrictAntiOn C149.DRE46Scalar.slope (Set.Ioc d 1) :=
  slope_strictAnti.mono (by intro v hv; exact hv.1)

end C149.QubitParametricDerivatives
