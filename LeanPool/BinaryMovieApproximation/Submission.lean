/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.BinaryMovieApproximation.WitnessExact
meta import LeanPoolLinters.Challenge

/-! # A sharp resource price for approximating a reversible binary record -/

open MeasureTheory A62U12.Ideal A62U12.Family A62U12.Flow A62U12.Path A62U12.Physical
open U12FiniteWitness C195.JoinedRates C195.WitnessExact

challenge_pair

public theorem reversibleMovieResourceBounds :
    ∀ (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (u v z τ : ℝ),
      0 < u → u < v → v ≤ threshold (2 ^ (k + 1)) 1 → 0 < z → 0 < τ → τ < lo c → z ≤ τ →
      IdealChecks k c hc τ ∧
      ∃ Cσ CK CΛ δ : ℝ, 0 < Cσ ∧ 0 < CK ∧ 0 < CΛ ∧ 0 < δ ∧
        (0 < sigmaLower k u v z c ∧ 0 < jumpLower k u v z c ∧ 0 < peakLower k u v z c) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          let W := paperWidth k u v z c
          let I := targetMovie k c hc W
          (ENNReal.ofReal (sigmaLower k u v z c / ε) ≤ optCost I ε Competitor.diss ∧
            optCost I ε Competitor.diss ≤ ENNReal.ofReal (Cσ / ε)) ∧
          (ENNReal.ofReal (jumpLower k u v z c / ε) ≤ optCost I ε Competitor.jumps ∧
            optCost I ε Competitor.jumps ≤ ENNReal.ofReal (CK / ε)) ∧
          (ENNReal.ofReal (peakLower k u v z c / ε ^ 2) ≤ optCost I ε Competitor.peak ∧
            optCost I ε Competitor.peak ≤ ENNReal.ofReal (CΛ / ε ^ 2)) ∧
          ∃ (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
            (pH : IsProbabilityMeasure H)
            (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)),
            let M := exactNativeModel T H pH law
            eventTV I (M.movie W) ≤ ENNReal.ofReal ε ∧
            M.diss ≤ ENNReal.ofReal (Cσ / ε) ∧ M.jumps ≤ ENNReal.ofReal (CK / ε) ∧
            M.peak ≤ ENNReal.ofReal (CΛ / ε ^ 2) ∧
            (((H.map Subtype.val).map (fun f t => T.color (f t))).map backwards =
              (H.map Subtype.val).map (fun f t => T.color (f t))) ∧ WitnessExtras T H W ε ∧
            @NativeChecks k c hc T H pH law τ ε :=
  _root_.C195.WitnessExact.frozenRateWithExactObservables
