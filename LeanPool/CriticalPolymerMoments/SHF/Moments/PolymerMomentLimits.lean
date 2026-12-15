/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Definitions extracted and adapted for the Lean Pool moment-limit entry point. -/

module

public import LeanPool.CriticalPolymerMoments.SHF.Limit.Basic
public import LeanPool.CriticalPolymerMoments.SHF.DeltaBose.DiagramSeries
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Fixed-time and moving-time polymer moment limits -/

@[expose] public section

open MeasureTheory Filter
open scoped CompactlySupported Topology

namespace Critical2DKPZ.SHF.TimeContinuity

/-- Joint compact polymer moments of orders one through four converge along moving nonnegative time
intervals to the corresponding delta-Bose moment integrals. -/
def PolymerMovingMomentLimit (ϑ : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 4 → ∀ {s t : ℝ}, 0 ≤ s → s < t → ∀ (sN tN : ℕ → ℝ),
    Tendsto sN atTop (𝓝 s) → Tendsto tN atTop (𝓝 t) → (∀ N, 0 ≤ sN N) →
    ∀ φ : Fin n → C_c(Plane × Plane, ℝ),
      Tendsto (fun N : ℕ => ∫ ω, ∏ i, (∫ p, φ i p * rescaledP2P ϑ N (sN N) (tN N) p ω) ∂disorderLaw)
        atTop
        (𝓝 (∫ x : DeltaBose.Configuration n, ∫ y : DeltaBose.Configuration n,
          (∏ i, φ i (x i, y i)) *
            (DeltaBose.momentKernel n (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal))

end Critical2DKPZ.SHF.TimeContinuity

namespace Critical2DKPZ.SHF.Flow

open Critical2DKPZ.SHF.Limit

/-- The compact-test moment-convergence condition for one to four polymer replicas. Integrability
follows by domination from `SHF.Limit.integrable_flat_polymerMeasure_pow`. -/
def PolymerMomentLimit (ϑ : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 4 → ∀ {s t : ℝ}, 0 ≤ s → s < t →
    ∀ φ : Fin n → C_c(Plane × Plane, ℝ),
      Tendsto
        (fun N => ∫ ω, ∏ i, (∫ p, φ i p ∂(polymerMeasure ϑ N s t ω)) ∂disorderLaw)
        atTop
        (𝓝 (∫ x : DeltaBose.Configuration n, ∫ y : DeltaBose.Configuration n,
          (∏ i, φ i (x i, y i)) *
            (DeltaBose.momentKernel n (ϑ - Real.eulerMascheroniConstant) (t - s) x y).toReal))

end Critical2DKPZ.SHF.Flow

end
