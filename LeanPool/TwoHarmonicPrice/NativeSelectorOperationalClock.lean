/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeStationaryLiftedFlow
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Selector occupation clocks on an actual nonnegative-time flow

Rates may vanish. No inverse is taken here: these are the operational clocks
of the independent Brownian blocks, rather than the final physical clock.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace C201.AppendixB.Selector

variable {Ω : Type*} [TopologicalSpace Ω]
variable (φ : Flow ℝ≥0 Ω) (a : C(Ω, ℝ)) (ha : ∀ x, 0 ≤ a x)

/-- Integrates the nonnegative rate along the flow up to the given time. -/
def occupationClock (t : ℝ≥0) (x : Ω) : ℝ≥0 :=
  ⟨∫ r in 0..(t : ℝ), a (φ r.toNNReal x),
    intervalIntegral.integral_nonneg_of_forall t.2 (fun _ => ha _)⟩

@[simp]
theorem occupationClock_zero (x : Ω) : occupationClock φ a ha 0 x = 0 := by
  apply NNReal.eq
  change (∫ r in (0 : ℝ)..0, a (φ r.toNNReal x)) = 0
  simp

theorem occupationClock_continuous : Continuous (Function.uncurry (occupationClock φ a ha)) := by
  apply Continuous.subtype_mk
  apply
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f :=
      fun p : ℝ≥0 × Ω => fun r : ℝ => a (φ r.toNNReal p.2)) _
      (NNReal.continuous_coe.comp continuous_fst)
  exact
    a.continuous.comp
      (φ.continuous (continuous_real_toNNReal.comp continuous_snd)
        (continuous_snd.comp continuous_fst))

theorem occupationClock_add (s t : ℝ≥0) (x : Ω) :
    occupationClock φ a ha (t + s) x =
      occupationClock φ a ha s x + occupationClock φ a ha t (φ s x) := by
  apply NNReal.eq
  change
    (∫ r in 0..((t + s : ℝ≥0) : ℝ), a (φ r.toNNReal x)) =
      (∫ r in 0..(s : ℝ), a (φ r.toNNReal x)) + ∫ r in 0..(t : ℝ), a (φ r.toNNReal (φ s x))
  have hc : Continuous (fun r : ℝ => a (φ r.toNNReal x)) :=
    a.continuous.comp (φ.continuous continuous_real_toNNReal continuous_const)
  have hs :
    (∫ r in 0..(t : ℝ), a (φ r.toNNReal (φ s x))) =
      ∫ r in (s : ℝ)..(t : ℝ) + (s : ℝ), a (φ r.toNNReal x) := by
    calc
      _ = ∫ r in 0..(t : ℝ), a (φ (r + (s : ℝ)).toNNReal x) := by
        apply intervalIntegral.integral_congr
        intro r hr
        have hr₀ : 0 ≤ r := (uIcc_of_le t.2 ▸ hr : r ∈ Icc 0 (t : ℝ)).1
        dsimp only
        erw [Real.toNNReal_add hr₀ s.2, Real.toNNReal_coe, φ.map_add]
      _ = _ := by
        simpa only [zero_add] using
          (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (t : ℝ))
            (fun r => a (φ r.toNNReal x)) (s : ℝ))
  rw [hs, NNReal.coe_add]
  exact
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s : ℝ))
        (hc.intervalIntegrable (s : ℝ) ((t : ℝ) + (s : ℝ)))).symm

/-- Weight changes only multiply the fixed selector occupation clock. -/
def weightedOccupationClock (w : ℝ≥0) (t : ℝ≥0) (x : Ω) : ℝ≥0 :=
  w * occupationClock φ a ha t x

theorem weightedOccupationClock_continuous :
    Continuous (fun p : ℝ≥0 × (ℝ≥0 × Ω) => weightedOccupationClock φ a ha p.1 p.2.1 p.2.2) :=
  continuous_fst.mul ((occupationClock_continuous φ a ha).comp continuous_snd)

@[simp]
theorem weightedOccupationClock_zero (w : ℝ≥0) (x : Ω) :
    weightedOccupationClock φ a ha w 0 x = 0 := by simp [weightedOccupationClock]

theorem weightedOccupationClock_add (w : ℝ≥0) (s t : ℝ≥0) (x : Ω) :
    weightedOccupationClock φ a ha w (t + s) x =
      weightedOccupationClock φ a ha w s x + weightedOccupationClock φ a ha w t (φ s x) :=
  by simp only [weightedOccupationClock, occupationClock_add, mul_add]

end C201.AppendixB.Selector
