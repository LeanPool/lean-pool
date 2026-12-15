/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The truncated quadratic in the lag integration of `power.tex`. -/

public section

open MeasureTheory Set
open scoped Topology

namespace FPPLattice

/-- The derivative of the Huber penalty, truncated to the lag interval. -/
@[expose] noncomputable def powClippedSlope (H s : ℝ) : ℝ :=
  max (-H) (min s H)

/-- The Huber penalty normalized to vanish at zero. -/
@[expose] noncomputable def powHuber (H s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, powClippedSlope H u

private theorem pow_continuous_clipped (H : ℝ) : Continuous (powClippedSlope H) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem pow_integral_affine (a b p q : ℝ) :
    (∫ x in a..b, p + q * x) = (b - a) * p + q * ((b ^ 2 - a ^ 2) / 2) := by
  have hp : IntervalIntegrable (fun _ : ℝ => p) volume a b :=
    continuous_const.intervalIntegrable a b
  have hq : IntervalIntegrable (fun x : ℝ => q * x) volume a b := by
    exact (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add hp hq, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]

private theorem pow_huber_middle (H s : ℝ) (hH : 0 ≤ H) (hl : -H ≤ s) (hu : s ≤ H) :
    powHuber H s = s ^ 2 / 2 := by
  rw [powHuber, intervalIntegral.integral_congr (g := fun x => x), integral_id]
  · ring
  · intro x hx
    have h : x ∈ Icc (-H) H :=
      uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-H) H from ⟨neg_nonpos.mpr hH, hH⟩)
        ⟨hl, hu⟩ hx
    simp only [powClippedSlope, min_eq_left h.2, max_eq_right h.1]

private theorem pow_huber_above (H s : ℝ) (hH : 0 ≤ H) (hs : H ≤ s) :
    powHuber H s = H * s - H ^ 2 / 2 := by
  have hh : -H ≤ H := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((pow_continuous_clipped H).intervalIntegrable (0) (H))
    ((pow_continuous_clipped H).intervalIntegrable (H) (s))
  have hi : (∫ x in H..s, powClippedSlope H x) = (s - H) * H := by
    rw [intervalIntegral.integral_congr (g := fun _ => H), intervalIntegral.integral_const,
      smul_eq_mul]
    intro x hx
    rw [uIcc_of_le hs] at hx
    simp only [powClippedSlope, min_eq_right hx.1, max_eq_right hh]
  change powHuber H H + _ = powHuber H s at hsplit
  rw [pow_huber_middle H H hH hh le_rfl, hi] at hsplit
  linarith only [hsplit]

private theorem pow_huber_below (H s : ℝ) (hH : 0 ≤ H) (hs : s ≤ -H) :
    powHuber H s = -H * s - H ^ 2 / 2 := by
  have hh : -H ≤ H := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((pow_continuous_clipped H).intervalIntegrable (0) (-H))
    ((pow_continuous_clipped H).intervalIntegrable (-H) (s))
  have hi : (∫ x in (-H)..s, powClippedSlope H x) = (s - -H) * -H := by
    rw [intervalIntegral.integral_congr (g := fun _ => -H), intervalIntegral.integral_const,
      smul_eq_mul]
    intro x hx
    rw [uIcc_of_ge hs] at hx
    exact max_eq_left ((min_le_left x H).trans hx.2)
  change powHuber H (-H) + _ = powHuber H s at hsplit
  rw [pow_huber_middle H (-H) hH le_rfl hh, hi] at hsplit
  linarith only [hsplit]

theorem pow_integral_min_eq (f g H : ℝ) (hH : 0 ≤ H) :
    (∫ c in (-H)..H, min f (g + c)) = H * (f + g) - H ^ 2 / 2 - powHuber H (f - g) := by
  have hh : -H ≤ H := by linarith
  have hc : Continuous (fun c : ℝ => min f (g + c)) :=
    continuous_const.min (continuous_const.add continuous_id)
  by_cases habove : H ≤ f - g
  · rw [pow_huber_above H (f - g) hH habove,
      intervalIntegral.integral_congr (g := fun c => g + 1 * c), pow_integral_affine]
    · ring
    · intro x hx
      change min f (g + x) = g + 1 * x
      rw [uIcc_of_le hh] at hx
      rw [one_mul, min_eq_right (by linarith only [hx.2, habove])]
  by_cases hbelow : f - g ≤ -H
  · rw [pow_huber_below H (f - g) hH hbelow,
      intervalIntegral.integral_congr (g := fun _ => f), intervalIntegral.integral_const,
      smul_eq_mul]
    · ring
    · intro x hx
      rw [uIcc_of_le hh] at hx
      exact min_eq_left (by linarith only [hx.1, hbelow])
  have hl := le_of_not_ge hbelow
  have hu := le_of_not_ge habove
  rw [pow_huber_middle H (f - g) hH hl hu,
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-H) (f - g)) (hc.intervalIntegrable (f - g) (H)),
    intervalIntegral.integral_congr (b := f - g) (g := fun c => g + 1 * c),
    intervalIntegral.integral_congr (a := f - g) (g := fun _ => f),
    pow_integral_affine, intervalIntegral.integral_const, smul_eq_mul]
  · ring
  · intro x hx
    rw [uIcc_of_le hu] at hx
    exact min_eq_left (by linarith only [hx.1])
  · intro x hx
    change min f (g + x) = g + 1 * x
    rw [uIcc_of_le hl] at hx
    rw [one_mul, min_eq_right (by linarith only [hx.2])]

private theorem pow_clipped_add_le (H x d : ℝ) (hd : 0 ≤ d) :
    powClippedSlope H (x + d) ≤ powClippedSlope H x + d := by
  apply max_le
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right hd)
  · calc
      min (x + d) H ≤ min x H + d := by
        rw [← min_add_add_right]
        exact min_le_min le_rfl (le_add_of_nonneg_right hd)
      _ ≤ _ := add_le_add_left (le_max_right (-H) (min x H)) d

theorem pow_huber_add_le (H s d : ℝ) (_hH : 0 ≤ H) :
    powHuber H (s + d) - powHuber H s ≤ powClippedSlope H s * d + d ^ 2 / 2 := by
  let p := powClippedSlope H s
  have hc := pow_continuous_clipped H
  have ha : Continuous (fun x : ℝ => (p - s) + 1 * x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have he : powHuber H (s + d) - powHuber H s = ∫ x in s..s+d, powClippedSlope H x := by
    have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (0) (s)) (hc.intervalIntegrable (s) (s+d))
    change powHuber H s + _ = powHuber H (s + d) at ht
    linarith only [ht]
  have hi : (∫ x in s..s+d, (p - s) + 1 * x) = p * d + d ^ 2 / 2 := by
    rw [pow_integral_affine]
    ring
  change _ ≤ p * d + d ^ 2 / 2
  rw [he, ← hi]
  by_cases hd : 0 ≤ d
  · apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd)
      (hc.intervalIntegrable _ _) (ha.intervalIntegrable _ _)
    intro x hx
    have h := pow_clipped_add_le H s (x - s) (sub_nonneg.mpr hx.1)
    rw [show s + (x - s) = x by ring] at h
    linarith only [h, show p = powClippedSlope H s from rfl]
  · rw [intervalIntegral.integral_symm (f := powClippedSlope H) (s + d) s,
      intervalIntegral.integral_symm (f := fun x => (p - s) + 1 * x) (s + d) s]
    apply neg_le_neg
    apply intervalIntegral.integral_mono_on (by linarith only [hd])
      (ha.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro x hx
    have h := pow_clipped_add_le H x (s - x) (sub_nonneg.mpr hx.2)
    rw [show x + (s - x) = s by ring] at h
    linarith only [h, show p = powClippedSlope H s from rfl]

end FPPLattice
