/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalPolymerMoments.Definitions.RescaledP2Plane
public import LeanPool.CriticalPolymerMoments.SHF.Moments.PairingFubini

/-! # The polymer random measure -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Critical2DKPZ.SHF.Limit

/-- The rescaled point-to-point partition function defines a random measure on the product plane. -/
def polymerMeasure (ϑ : ℝ) (N : ℕ) (s t : ℝ) (ω : Disorder) : Measure (Plane × Plane) :=
  (volume : Measure (Plane × Plane)).withDensity fun p =>
    ENNReal.ofReal (rescaledP2P ϑ N s t p ω)

end Critical2DKPZ.SHF.Limit

end
