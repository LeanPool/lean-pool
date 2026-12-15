/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanStationaryHarmonicMaps.StationaryHarmonicMap.API
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanStationaryHarmonicMaps.StationaryHarmonicMap

public theorem problem_stationarySobolevMonotonicityFormula_euclidean :
    ∀ {n m : ℕ} [NeZero n]
      {u :
        LeanStationaryHarmonicMaps.StationaryHarmonicMap.Domain n →
          LeanStationaryHarmonicMaps.StationaryHarmonicMap.Target m}
      {Du :
        LeanStationaryHarmonicMaps.StationaryHarmonicMap.Domain n →
          LeanStationaryHarmonicMaps.StationaryHarmonicMap.Gradient n m}
      {Omega : Set (LeanStationaryHarmonicMaps.StationaryHarmonicMap.Domain n)}
      {a : LeanStationaryHarmonicMaps.StationaryHarmonicMap.Domain n} {R0 s r : ℝ},
      LeanStationaryHarmonicMaps.StationaryHarmonicMap.LocallyMemLpTwoIn u Omega →
        LeanStationaryHarmonicMaps.StationaryHarmonicMap.GradientAEStronglyMeasurableIn Du
            Omega →
          LeanStationaryHarmonicMaps.StationaryHarmonicMap.LocallyMemLpTwoIn Du Omega →
            LeanStationaryHarmonicMaps.StationaryHarmonicMap.DistributionalWeakGradientIn u
                Du Omega →
              LeanStationaryHarmonicMaps.StationaryHarmonicMap.DomainVariationStationaryIn u
                  Du Omega →
                MeasurableSet Omega →
                  (Metric.closedBall a R0).Subset Omega →
                    0 < s →
                      s < r →
                        r < R0 →
                          LeanStationaryHarmonicMaps.StationaryHarmonicMap.weakTheta Du a
                                r -
                              LeanStationaryHarmonicMaps.StationaryHarmonicMap.weakTheta Du
                                a s =
                            LeanStationaryHarmonicMaps.StationaryHarmonicMap.weakMonotonicityRhs
                              Du a s r :=
  stationarySobolevMonotonicityFormula_euclidean
