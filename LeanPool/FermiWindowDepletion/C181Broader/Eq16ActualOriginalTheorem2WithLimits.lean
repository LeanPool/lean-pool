/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module

public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualNegativePressure
import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCanonicalAngularHardLimit
import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianPowerGeometry
import LeanPool.FermiWindowDepletion.C181Broader.Eq50NativeOriginalCountMonotone

/-! # Fixed-body Fredholm limits and the observed confinement profile -/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- The selected fixed-body Theorem 2 assumes count measurability and the ordered
determinantal law at every real radius R ≥ 1 for the whole conclusion. The same
profile gives the actual Cartesian-power hard-hole limits and identifies the
observed negative-field limit with the pressure in the shape and scaling laws. -/
theorem eq16_actual_original_theorem2_with_limits {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty)
    (Ω : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)]
    (P : ∀ R, Measure (Ω R)) (S : ∀ R, Ω R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S R ω).card) (P R))
    (law : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) :
    let ν := volume.real A * volume.real F / (2 * Real.pi) ^ d
    let ρ (R : ℝ) := Measure.map (fun ω => (S R ω).card) (P R)
    ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (C : ℝ),
      0 < C ∧ (∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F ha hf R (g R)) ∧
      Antitone h ∧ (∀ t, h t ∈ Icc (0 : ℝ) (2 * ν)) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      (∀ n : ℕ,
        let hard (R : ℝ) :=
          -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
            R ^ (eq14NativePowerDim d n + 1)
        let moment := ∫ t in Ioi (0 : ℝ), (h t) ^ (n + 1)
        moment = limUnder atTop hard ∧ Tendsto hard atTop (𝓝 moment)) ∧
      (∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => g R t) atTop (𝓝 (h t))) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t - h t|^p) atTop (𝓝 0)) ∧
      (∀ (k : ℝ → ℕ) {x : ℝ}, 0 ≤ x → x < ν →
        Tendsto (fun R : ℝ => (k R : ℝ) / R ^ d) atTop (𝓝 x) →
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real {k R}) / R ^ (d + 1)) atTop
          (𝓝 (eq15NativeDepletionRate h x)) ∧
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real (Iic (k R))) / R ^ (d + 1)) atTop
          (𝓝 (eq15NativeDepletionRate h x))) ∧
      (∀ u ≥ 0,
        Tendsto (fun R : ℝ => -Real.log (∫ n : ℕ, Real.exp (-u * R * (n : ℝ)) ∂ρ R) /
          R ^ (d + 1)) atTop (𝓝 (eq16NativeNegativePressure h u)) ∧
        cor3ActualPressure A F u = eq16NativeNegativePressure h u) ∧
      (∀ x ≥ 0, IsLUB ((fun u : ℝ => eq16NativeNegativePressure h u - u * x) '' Ici 0)
        (eq15NativeDepletionRate h x)) ∧
      ContinuousOn (eq15NativeDepletionRate h) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (eq15NativeDepletionRate h) ∧
      AntitoneOn (eq15NativeDepletionRate h) (Ici 0) ∧
      (∀ x ∈ Ico (0 : ℝ) ν, 0 < eq15NativeDepletionRate h x) ∧
      eq15NativeDepletionRate h 0 = limUnder atTop (fun R : ℝ =>
        -Real.log (eq10AngularSeries F (R • A) 0) / R ^ (d + 1)) ∧
      eq15NativeDepletionRate h ν = 0 := by
  intro ν ρ
  obtain ⟨g, h, C, hC, hFinite, hAnti, hBound, hSupport, hRight, hHeight,
      hMoment, hPointwise, hLp, hCounts, hObserved, hDual, hContinuous,
      hConvex, hAntiRate, hPositive, hZero, hMean⟩ :=
    eq16_actual_original_theorem2 hd A F ha hf ca cf ia ifreq Ω P S hS law
  refine ⟨g, h, C, hC, hFinite, hAnti, hBound, hSupport, hRight, hHeight,
    ?_, hPointwise, hLp, hCounts, ?_, hDual, hContinuous, hConvex, hAntiRate, hPositive,
    hZero, hMean⟩
  · intro n
    dsimp only
    have hDim : 0 < eq14NativePowerDim d n := by
      rw [eq14_native_power_dimension]
      exact Nat.mul_pos (Nat.succ_pos n) hd
    obtain ⟨hAc, cAc, iAc⟩ := eq14_native_power_convex_body A ha ca ia n
    obtain ⟨hFc, cFc, iFc⟩ := eq14_native_power_convex_body F hf cf ifreq n
    have hLimit := (eq14_actual_canonical_hard_series_limit hDim
      (eq14NativePowerBody A n) (eq14NativePowerBody F n) hAc hFc cAc cFc iAc iFc).2
    refine ⟨hMoment n, ?_⟩
    rw [hMoment n]
    exact hLimit
  · intro u hu
    refine ⟨hObserved u hu, ?_⟩
    have hAngular : Tendsto (fun R : ℝ => -Real.log
        (eq10AngularSeries F (R • A) (Real.exp (-u * R))) / R ^ (d + 1))
        atTop (𝓝 (eq16NativeNegativePressure h u)) := by
      apply (hObserved u hu).congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hSeries := eq50_native_original_moment_series_eq_count A F ha hf (-u) R
        (P R) (S R) (hS R hR) (law R hR)
      change eq10AngularSeries F (R • A) (Real.exp (-u * R)) =
        ∫ n : ℕ, Real.exp (-u * R * (n : ℝ)) ∂ρ R at hSeries
      rw [hSeries]
    exact hAngular.limUnder_eq

end C181Broader
