/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.IntervalDefect
import Mathlib.Tactic.Ring

/-! # Gauges on actual road occurrences

The variable is
the real occurrence coordinate of the road. The nominal parameter
may pause. At an integer nominal parameter the following period is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P2

/-- Interpolated accumulated edge cost minus the supporting functional at the current position.
-/
def signedOccurrencePrimitive (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (u : ℝ) : ℝ :=
  Roads.interpolateSequence (Roads.costPrimitive ω R) u - h (walkPoint R u)

/-- Signed raw cost is additive even for reverse bookkeeping trips. -/
def rawOccurrenceCost (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (u v : ℝ) : ℝ :=
  signedOccurrencePrimitive h ω R v - signedOccurrencePrimitive h ω R u

theorem rawOccurrenceCost_eq (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) {u v : ℝ} (huv : u ≤ v) :
    rawOccurrenceCost h ω R u v = Roads.fractionalOccurrenceCost ω R u v -
      h (walkPoint R v - walkPoint R u) := by
  rw [Roads.fractionalOccurrenceCost_eq_primitive ω R huv]
  simp only [rawOccurrenceCost, signedOccurrencePrimitive, map_sub]
  ring

theorem rawOccurrenceCost_add (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (u v w : ℝ) :
    rawOccurrenceCost h ω R u v + rawOccurrenceCost h ω R v w =
      rawOccurrenceCost h ω R u w := by
  simp only [rawOccurrenceCost]
  ring

/-- Signed cost between successive cuts, adjusted by the change in the boundary gauge. -/
def correctedPeriod (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (i : ℤ) : ℝ :=
  rawOccurrenceCost h ω R (cutParameter R i) (cutParameter R (i + 1)) - g (i + 1) + g i

/-- Gauge obtained by interpolating the adjusted signed cost inside one clock period. -/
def gaugeInPeriod (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (i : ℤ) (u : ℝ) : ℝ :=
  g i + rawOccurrenceCost h ω R (cutParameter R i) u -
    (R.val.2 u - i) * correctedPeriod h ω R g i

/-- Value of the periodwise gauge at the point on the road with parameter `u`. -/
def interpolatedGauge (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (u : ℝ) : ℝ := gaugeInPeriod h ω R g ⌊R.val.2 u⌋ u

theorem signedOccurrencePrimitive_eq_interpolateSequence (h : Plane →L[ℝ] ℝ)
    (ω : Config) (R : ParametrizedWalk) (u : ℝ) :
    signedOccurrencePrimitive h ω R u = Roads.interpolateSequence
      (fun i => Roads.costPrimitive ω R i - h (toPlane (R.val.1 i))) u := by
  simp only [signedOccurrencePrimitive, Roads.interpolateSequence, walkPoint,
    map_add, map_smul, smul_eq_mul]
  ring

theorem interpolatedGauge_eq_interpolateSequence (h : Plane →L[ℝ] ℝ)
    (ω : Config) (R : ParametrizedWalk) (g : ℤ → ℝ) (u : ℝ) :
    interpolatedGauge h ω R g u = signedOccurrencePrimitive h ω R u +
      Roads.interpolateSequence (fun i => g i -
        signedOccurrencePrimitive h ω R (cutParameter R i)) (R.val.2 u) := by
  simp only [interpolatedGauge, gaugeInPeriod, correctedPeriod, rawOccurrenceCost,
    Roads.interpolateSequence, Int.cast_add, Int.cast_one]
  ring

/-- The interpolated gauge is continuous in the occurrence coordinate,
including at the first cut and throughout any nominal pause. -/
theorem continuous_interpolatedGauge (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) : Continuous (interpolatedGauge h ω R g) := by
  have hp : Continuous (signedOccurrencePrimitive h ω R) := by
    have heq : signedOccurrencePrimitive h ω R = Roads.interpolateSequence
        (fun i => Roads.costPrimitive ω R i - h (toPlane (R.val.1 i))) :=
      funext (signedOccurrencePrimitive_eq_interpolateSequence h ω R)
    rw [heq]
    exact Roads.continuous_interpolateSequence _
  have heq : interpolatedGauge h ω R g = fun u => signedOccurrencePrimitive h ω R u +
      Roads.interpolateSequence (fun i => g i -
        signedOccurrencePrimitive h ω R (cutParameter R i)) (R.val.2 u) :=
    funext (interpolatedGauge_eq_interpolateSequence h ω R g)
  rw [heq]
  exact hp.add ((Roads.continuous_interpolateSequence _).comp R.val.2.continuous)

theorem gaugeInPeriod_right (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (g : ℤ → ℝ) (i : ℤ) (u : ℝ) (hu : R.val.2 u = (i : ℝ) + 1) :
    gaugeInPeriod h ω R g i u = gaugeInPeriod h ω R g (i + 1) u := by
  simp only [gaugeInPeriod, correctedPeriod, rawOccurrenceCost, hu, Int.cast_add, Int.cast_one]
  ring

theorem interpolatedGauge_on_period (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) (i : ℤ) (u : ℝ)
    (hu : R.val.2 u ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    interpolatedGauge h ω R g u = gaugeInPeriod h ω R g i u := by
  by_cases he : R.val.2 u = (i : ℝ) + 1
  · have hfloor : ⌊R.val.2 u⌋ = i + 1 := by
      rw [he, ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    rw [interpolatedGauge, hfloor]
    exact (gaugeInPeriod_right h ω R g i u he).symm
  · have hfloor : ⌊R.val.2 u⌋ = i := Int.floor_eq_iff.mpr ⟨hu.1, lt_of_le_of_ne hu.2 he⟩
    rw [interpolatedGauge, hfloor]

theorem interpolatedGauge_cut (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) (i : ℤ) :
    interpolatedGauge h ω R g (cutParameter R i) = g i := by
  simp only [interpolatedGauge, P1.clock_cutParameter, Int.floor_intCast,
    gaugeInPeriod, rawOccurrenceCost, sub_self, zero_mul, add_zero, sub_zero]

/-- Exact cancellation for any two occurrence coordinates in one nominal
period. In particular it applies when their nominal parameters are equal. -/
theorem corrected_occurrence_cost (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) (i : ℤ) (u v : ℝ)
    (hu : R.val.2 u ∈ Icc (i : ℝ) ((i : ℝ) + 1))
    (hv : R.val.2 v ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    rawOccurrenceCost h ω R u v - interpolatedGauge h ω R g v +
      interpolatedGauge h ω R g u = (R.val.2 v - R.val.2 u) * correctedPeriod h ω R g i := by
  rw [interpolatedGauge_on_period h ω R g i u hu,
    interpolatedGauge_on_period h ω R g i v hv]
  simp only [gaugeInPeriod, rawOccurrenceCost]
  ring

theorem abs_corrected_occurrence_cost (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) (i : ℤ) (u v : ℝ)
    (hu : R.val.2 u ∈ Icc (i : ℝ) ((i : ℝ) + 1))
    (hv : R.val.2 v ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    |rawOccurrenceCost h ω R u v - interpolatedGauge h ω R g v +
      interpolatedGauge h ω R g u| = |R.val.2 v - R.val.2 u| * |correctedPeriod h ω R g i| := by
  rw [corrected_occurrence_cost h ω R g i u v hu hv, abs_mul]

/-- Calibration error identity, with the calibration evaluated at the
physical occurrence (not at its nominal level). -/
theorem interpolation_error (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) (p : ℝ → ℝ) (i : ℤ) (u : ℝ)
    (hu : R.val.2 u ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    (interpolatedGauge h ω R g u - p u) - (g i - p (cutParameter R i)) =
      (rawOccurrenceCost h ω R (cutParameter R i) u - p u + p (cutParameter R i)) -
        (R.val.2 u - i) * correctedPeriod h ω R g i := by
  rw [interpolatedGauge_on_period h ω R g i u hu]
  simp only [gaugeInPeriod]
  ring

/-- One bound controls all attachments in a period; its size does not involve
the number of edge occurrences in that period. -/
theorem abs_interpolation_error_le (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) (p : ℝ → ℝ) (i : ℤ) (u : ℝ)
    (hu : R.val.2 u ∈ Icc (i : ℝ) ((i : ℝ) + 1)) {D : ℝ}
    (hD : 0 ≤ rawOccurrenceCost h ω R (cutParameter R i) u - p u + p (cutParameter R i))
    (hD' : rawOccurrenceCost h ω R (cutParameter R i) u - p u + p (cutParameter R i) ≤ D) :
    |(interpolatedGauge h ω R g u - p u) - (g i - p (cutParameter R i))| ≤
      D + |correctedPeriod h ω R g i| := by
  rw [interpolation_error h ω R g p i u hu]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hD, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.1)]
  exact add_le_add hD' (mul_le_of_le_one_left (abs_nonneg _)
    (by linarith only [hu.2]))

/-- A window of nominal length at most one meets at most two periods. -/
theorem abs_corrected_short_window_le (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (g : ℤ → ℝ) (u v : ℝ)
    (huv : R.val.2 u ≤ R.val.2 v) (hlen : R.val.2 v - R.val.2 u ≤ 1) :
    |rawOccurrenceCost h ω R u v - interpolatedGauge h ω R g v +
      interpolatedGauge h ω R g u| ≤ (R.val.2 v - R.val.2 u) *
        (|correctedPeriod h ω R g ⌊R.val.2 u⌋| + |correctedPeriod h ω R g (⌊R.val.2 u⌋ + 1)|) := by
  let i : ℤ := ⌊R.val.2 u⌋
  have hu0 : (i : ℝ) ≤ R.val.2 u := Int.floor_le _
  have hu1 : R.val.2 u < (i : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hv : R.val.2 v ≤ (i : ℝ) + 1
  · rw [abs_corrected_occurrence_cost h ω R g i u v ⟨hu0, hu1.le⟩ ⟨hu0.trans huv, hv⟩,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (sub_nonneg.mpr huv)
  · let w := cutParameter R (i + 1)
    have hw : R.val.2 w = (i : ℝ) + 1 := by
      simp only [w, P1.clock_cutParameter]
    have hv0 : ((i + 1 : ℤ) : ℝ) ≤ R.val.2 v := by
      push_cast
      exact (lt_of_not_ge hv).le
    have hv1 : R.val.2 v ≤ ((i + 1 : ℤ) : ℝ) + 1 := by
      push_cast
      linarith only [hlen, hu1]
    have hc1 := corrected_occurrence_cost h ω R g i u w ⟨hu0, hu1.le⟩
      (by rw [hw]; exact ⟨by linarith, le_rfl⟩)
    have hc2 := corrected_occurrence_cost h ω R g (i + 1) w v
      (by rw [hw]; push_cast; exact ⟨le_rfl, by linarith⟩) ⟨hv0, hv1⟩
    have hc : rawOccurrenceCost h ω R u v - interpolatedGauge h ω R g v +
        interpolatedGauge h ω R g u =
        ((i : ℝ) + 1 - R.val.2 u) * correctedPeriod h ω R g i +
        (R.val.2 v - ((i : ℝ) + 1)) * correctedPeriod h ω R g (i + 1) := by
      rw [hw] at hc1 hc2
      linarith only [hc1, hc2, rawOccurrenceCost_add h ω R u w v]
    rw [hc]
    have ha : 0 ≤ (i : ℝ) + 1 - R.val.2 u := by linarith only [hu1]
    have hb : 0 ≤ R.val.2 v - ((i : ℝ) + 1) := by linarith only [hv]
    calc
      _ ≤ |((i : ℝ) + 1 - R.val.2 u) * correctedPeriod h ω R g i| +
          |(R.val.2 v - ((i : ℝ) + 1)) * correctedPeriod h ω R g (i + 1)| := abs_add_le _ _
      _ = ((i : ℝ) + 1 - R.val.2 u) * |correctedPeriod h ω R g i| +
          (R.val.2 v - ((i : ℝ) + 1)) * |correctedPeriod h ω R g (i + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ _ := by
        have ha' := mul_nonneg ha (abs_nonneg (correctedPeriod h ω R g (i + 1)))
        have hb' := mul_nonneg hb (abs_nonneg (correctedPeriod h ω R g i))
        dsimp only [i] at *
        nlinarith only [ha', hb']

end AhlbergHoffman.Strict.R415.P2
