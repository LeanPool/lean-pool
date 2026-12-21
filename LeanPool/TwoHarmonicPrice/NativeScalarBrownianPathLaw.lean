/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeBrownianStationaryPath
public import TauCeti.Probability.BrownianMotion.WienerMeasure

/-! # The actual scalar continuous Brownian path law -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace C201.AppendixB

/-- The genuine scalar law induced by Tau Ceti’s Wiener measure. -/
def nativeScalarBrownianPathLaw : Measure ScalarBrownianPath :=
  Classical.choose
    (exists_basedBrownianLaw TauCeti.isBrownianReal_eval_wienerMeasure
      (fun t => ContinuousMap.measurable_eval t))

/-- The map to based paths preserves every evaluation off a single null set. -/
theorem nativeScalarBrownianPathLaw_readback :
    ∃ F : C(ℝ≥0, ℝ) → ScalarBrownianPath,
      Measurable F ∧
        TauCeti.wienerMeasure.map F = nativeScalarBrownianPathLaw ∧
          (∀ᵐ ω ∂TauCeti.wienerMeasure, ∀ t, (F ω).1 t = ω t) ∧
            IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t)
              nativeScalarBrownianPathLaw :=
  Classical.choose_spec
    (exists_basedBrownianLaw TauCeti.isBrownianReal_eval_wienerMeasure
      (fun t => ContinuousMap.measurable_eval t))

theorem nativeScalarBrownianPathLaw_isPreBrownian :
    IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t) nativeScalarBrownianPathLaw := by
  obtain ⟨_, _, _, _, h⟩ := nativeScalarBrownianPathLaw_readback
  exact h

instance nativeScalarBrownianPathLaw_probability :
    IsProbabilityMeasure nativeScalarBrownianPathLaw :=
  (nativeScalarBrownianPathLaw_isPreBrownian.hasLaw_eval 0).isProbabilityMeasure

end C201.AppendixB
