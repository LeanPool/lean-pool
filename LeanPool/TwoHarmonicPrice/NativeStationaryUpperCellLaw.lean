/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationaryUpperCell
public import LeanPool.TwoHarmonicPrice.NativeScalarBrownianPathLaw

/-! # The stationary upper-cell law from the actual Brownian construction -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace C201.AppendixB

-- Keep the product measurable space used by the stationary sample.
attribute [local instance high] Prod.instMeasurableSpace

/-- The actual law has no assumed Brownian-existence or invariance premise. -/
def nativeUpperCellStationaryLaw (L b mprime eps : ℝ) [Fact (0 < L)] :
    Measure (UpperCellTrajectory L) :=
  upperCellStationaryLaw L b mprime eps nativeScalarBrownianPathLaw

instance nativeUpperCellStationaryLaw_probability (L b mprime eps : ℝ) [Fact (0 < L)] :
    IsProbabilityMeasure (nativeUpperCellStationaryLaw L b mprime eps) :=
  upperCellStationaryLaw_probability L b mprime eps nativeScalarBrownianPathLaw

/-- The actual positive-time semiflow of the original tilted-cell lift is stationary. -/
theorem measurePreserving_nativeUpperCellPhysicalFlow (L b mprime eps : ℝ) [Fact (0 < L)]
    (s : ℝ≥0) :
    MeasurePreserving (upperCellPhysicalFlow L s)
      (nativeUpperCellStationaryLaw L b mprime eps)
      (nativeUpperCellStationaryLaw L b mprime eps) :=
  measurePreserving_upperCellPhysicalFlow L b mprime eps
    nativeScalarBrownianPathLaw_isPreBrownian s

end C201.AppendixB
