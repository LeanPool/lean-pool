/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMidpointEntropy
public import LeanPool.TwoHarmonicPrice.MidpointMarkovPaths

/-! # The single directed budget for the literal reversal of a full lifted torus path -/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace C201.AppendixB

theorem torusPath_midpointRN_entropy_budget {d : ℕ} (period : Fin d → ℝ)
    (P : Measure (TorusLiftedPath period)) [IsProbabilityMeasure P] {B : ℝ} (hB : 0 ≤ B)
    (h : klDiv P (P.map (reverseTorusLiftedPath period)) ≤ ENNReal.ofReal B) :
    let Q := P.map (reverseTorusLiftedPath period)
    Integrable (fun x => 2 * |midpointRNLog P Q x| * Real.tanh |midpointRNLog P Q x|)
        (ENNReal.ofReal (1 / 2 : ℝ) • (P + Q)) ∧
      (∫ x,
          2 * |midpointRNLog P Q x| *
            Real.tanh |midpointRNLog P Q x| ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))) ≤
        B :=
  midpointRN_entropy_involutive_budget P (measurable_reverseTorusLiftedPath period)
    (reverseLiftedPath_involutive _ (continuous_liftedPathTorusQuotient period)) hB h

end C201.AppendixB
