/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.Assembly.HeatStartLog
public import LeanPool.CriticalKPZ.LocalSobolev.Inputs
public import LeanPool.CriticalKPZ.Provider.ThmToyJoint

/-! # Joint lattice convergence for the assembly of the critical KPZ process -/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped BoundedContinuousFunction

universe u

namespace Critical2DKPZ.Assembly

open Critical2DKPZ.LocalSobolev

/-- Reversed lattice fields converge jointly to the critical stochastic heat flow. -/
theorem toyJointAt_of_isCriticalSHF (ϑ : ℝ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → ℝ → Ω → Measure (Plane × Plane))
    (hZ : IsCriticalSHF ϑ P Z) : ToyJointAt ϑ P Z :=
  fun T hT => Critical2DKPZ.Provider.thm_toy_joint ϑ P Z hZ T hT

end Critical2DKPZ.Assembly

end

end
