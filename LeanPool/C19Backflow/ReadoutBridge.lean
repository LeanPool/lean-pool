/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBackflowDerivation at commit
295f968139b947175e52c32c5e420bd67a734324.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Backflow.Amplitude

/-! # Quantitative comparison of spatial intensity and native time-link charge -/

@[expose] public section

namespace Backflow

open C19SpeedLimit Complex

noncomputable section

/-- Exact algebraic bridge. The correction is the component of a one-step
residual in quadrature with the amplitude at the first layer. -/
theorem charge_intensity_identity {h : ℝ} (_hh : h ≠ 0)
    (u r d : ℂ) :
    linkCharge h u (r * u + d) - r.im / h * normSq u =
      (star u * d).im / h := by
  unfold linkCharge LeanGauge.Matter.cross
  rw [show (star u * (r * u + d)) = (star u * u) * r + star u * d by ring]
  have hu : star u * u = (normSq u : ℂ) := by
    change (starRingEnd ℂ) u * u = (normSq u : ℂ)
    rw [← Complex.normSq_eq_conj_mul_self]
  rw [hu]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  ring

/-- The intensity comparison is controlled by the norm of that exact
residual. It does not identify the two densities pointwise. -/
theorem charge_intensity_error {h : ℝ} (hh : 0 < h)
    (u r d : ℂ) :
    |linkCharge h u (r * u + d) - r.im / h * normSq u| ≤
      ‖u‖ * ‖d‖ / h := by
  rw [charge_intensity_identity hh.ne']
  rw [abs_div, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  exact (Complex.abs_im_le_norm (star u * d)).trans_eq
    (by rw [norm_mul, norm_star])

/-- Subtracting the slow phase from one exact weighted update leaves only
its fast mode and the difference between the two native roots. -/
theorem weighted_phase_residual (w h : ℝ) (n : ℕ) (x : Axis) :
    weightedLine w h (n + 1) x -
      C19Wigner.root 8 h slow * weightedLine w h n x =
      -(w : ℂ) * character (-2) x * C19Wigner.root 8 h fast ^ n *
        (C19Wigner.root 8 h fast - C19Wigner.root 8 h slow) := by
  unfold weightedLine
  rw [pow_succ, pow_succ]
  ring

theorem weighted_phase_residual_norm {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) (x : Axis) :
    ‖weightedLine w h (n + 1) x -
      C19Wigner.root 8 h slow * weightedLine w h n x‖ =
      |w| * ‖C19Wigner.root 8 h fast - C19Wigner.root 8 h slow‖ := by
  rw [weighted_phase_residual]
  simp [norm_pow, character_norm, root_band_norm hs]

/-- Native staggered phase charge at one slice of the weighted packet. -/
def weightedSliceCharge (w h : ℝ) (n : ℕ) (x : Axis) : ℝ :=
  linkCharge h (weightedLine w h n x) (weightedLine w h (n + 1) x)

/-- Spatial squared amplitude at one slice of the weighted packet. -/
def weightedSiteIntensity (w h : ℝ) (n : ℕ) (x : Axis) : ℝ :=
  normSq (weightedLine w h n x)

/-- An exact two-root error bar on the density comparison at every site. -/
theorem weighted_site_readout_error {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) (x : Axis) :
    |weightedSliceCharge w h n x -
      (C19Wigner.root 8 h slow).im / h * weightedSiteIntensity w h n x| ≤
      ‖weightedLine w h n x‖ * |w| *
      ‖C19Wigner.root 8 h fast - C19Wigner.root 8 h slow‖ / h := by
  unfold weightedSliceCharge weightedSiteIntensity
  have hi := charge_intensity_error hs.1 (weightedLine w h n x)
    (C19Wigner.root 8 h slow)
    (weightedLine w h (n + 1) x -
      C19Wigner.root 8 h slow * weightedLine w h n x)
  rw [show C19Wigner.root 8 h slow * weightedLine w h n x +
      (weightedLine w h (n + 1) x -
        C19Wigner.root 8 h slow * weightedLine w h n x) =
        weightedLine w h (n + 1) x by ring] at hi
  rw [weighted_phase_residual_norm hs] at hi
  simpa [mul_assoc] using hi

/-- In the window w ≤ 1, a uniform site error bound needs no spatial peak
tracking and holds at every tick. -/
theorem weighted_site_readout_uniform {h : ℝ} (hs : StableBand h)
    {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (n : ℕ) (x : Axis) :
    |weightedSliceCharge w h n x -
      (C19Wigner.root 8 h slow).im / h * weightedSiteIntensity w h n x| ≤
      2 * w * ‖C19Wigner.root 8 h fast - C19Wigner.root 8 h slow‖ / h := by
  have hi := weighted_site_readout_error hs w n x
  rw [abs_of_nonneg hw] at hi
  have hn := weighted_line_norm hs hw hu n x
  have hprod : ‖weightedLine w h n x‖ * w ≤ 2 * w :=
    mul_le_mul_of_nonneg_right hn hw
  have hroot : 0 ≤ ‖C19Wigner.root 8 h fast - C19Wigner.root 8 h slow‖ := norm_nonneg _
  have hh : 0 ≤ h := hs.1.le
  exact hi.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hprod hroot) hh)

/-- Sum of native phase charges over the four selected slab slices. -/
def weightedRegionalCharge (w h : ℝ) (n : ℕ) : ℝ :=
  weightedSliceCharge w h n 5 + weightedSliceCharge w h n 6 +
    weightedSliceCharge w h n 7 + weightedSliceCharge w h n 0

/-- Sum of spatial squared amplitudes over the four selected slab slices. -/
def weightedRegionalIntensity (w h : ℝ) (n : ℕ) : ℝ :=
  weightedSiteIntensity w h n 5 + weightedSiteIntensity w h n 6 +
    weightedSiteIntensity w h n 7 + weightedSiteIntensity w h n 0

/-- The four-slice comparison keeps the same coefficient and adds only four
site error bars. No Born-density identification is used. -/
theorem weighted_regional_readout_error {h : ℝ} (hs : StableBand h)
    {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (n : ℕ) :
    |weightedRegionalCharge w h n -
      (C19Wigner.root 8 h slow).im / h * weightedRegionalIntensity w h n| ≤
      8 * w * ‖C19Wigner.root 8 h fast - C19Wigner.root 8 h slow‖ / h := by
  let E := 2 * w * ‖C19Wigner.root 8 h fast - C19Wigner.root 8 h slow‖ / h
  let d (x : Axis) := weightedSliceCharge w h n x -
    (C19Wigner.root 8 h slow).im / h * weightedSiteIntensity w h n x
  have e5 := weighted_site_readout_uniform hs hw hu n (5 : Axis)
  have e6 := weighted_site_readout_uniform hs hw hu n (6 : Axis)
  have e7 := weighted_site_readout_uniform hs hw hu n (7 : Axis)
  have e0 := weighted_site_readout_uniform hs hw hu n (0 : Axis)
  change |d 5| ≤ E at e5
  change |d 6| ≤ E at e6
  change |d 7| ≤ E at e7
  change |d 0| ≤ E at e0
  have h56 := abs_add_le (d 5) (d 6)
  have h567 := abs_add_le (d 5 + d 6) (d 7)
  have h5670 := abs_add_le (d 5 + d 6 + d 7) (d 0)
  have hsum : |d 5 + d 6 + d 7 + d 0| ≤ 4 * E := by
    linarith only [h56, h567, h5670, e5, e6, e7, e0]
  have hid : weightedRegionalCharge w h n -
      (C19Wigner.root 8 h slow).im / h * weightedRegionalIntensity w h n =
      d 5 + d 6 + d 7 + d 0 := by
    dsimp [weightedRegionalCharge, weightedRegionalIntensity, d]
    ring
  rw [hid]
  convert hsum using 1
  dsimp [E]
  ring

/-- The generalized packet obeys the same exact sitewise centered continuity
law. The current direction thus has a regional transfer interpretation. -/
theorem weighted_slice_balance {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) (x : Axis) :
    weightedSliceCharge w h (n + 1) x - weightedSliceCharge w h n x =
      h * (weightedPlaneFlux w h (n + 1) (x - 1) -
        weightedPlaneFlux w h (n + 1) x) := by
  have hpos := hs.1.ne'
  unfold weightedSliceCharge weightedPlaneFlux linkCharge rightFlux LeanGauge.Matter.cross
  rw [weighted_line_recurrence hs w n x]
  rw [sub_add_cancel]
  simp [pow_two, Complex.mul_im, Complex.mul_re]
  field_simp
  ring

theorem weighted_regional_balance {h : ℝ} (hs : StableBand h)
    (w : ℝ) (n : ℕ) :
    weightedRegionalCharge w h (n + 1) - weightedRegionalCharge w h n =
      h * (weightedPlaneFlux w h (n + 1) 4 -
        weightedPlaneFlux w h (n + 1) 0) := by
  have h5 := weighted_slice_balance hs w n (5 : Axis)
  have h6 := weighted_slice_balance hs w n (6 : Axis)
  have h7 := weighted_slice_balance hs w n (7 : Axis)
  have h0 := weighted_slice_balance hs w n (0 : Axis)
  rw [show (5 : Axis) - 1 = 4 by decide] at h5
  rw [show (6 : Axis) - 1 = 5 by decide] at h6
  rw [show (7 : Axis) - 1 = 6 by decide] at h7
  rw [show (0 : Axis) - 1 = 7 by decide] at h0
  unfold weightedRegionalCharge
  linarith

end

end Backflow
