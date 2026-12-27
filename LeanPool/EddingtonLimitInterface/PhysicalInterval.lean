/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.EddingtonLimitInterface.Interval
import LeanPool.ColdFrontMeasured.Attenuation
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Physical width recovery from bounded critical-opacity readouts

A nonnegative width realizes positive opacity up to the zero-width reading.
The inverse image of an opacity interval has its lower width endpoint clipped
at zero. For a nonempty finite family of positive, ordered opacity bands at
known positive masses and common positive luminosity, coefficient, and scale,
the common physical widths form the intersection of the recovered intervals.
When scale is unknown, this fit criterion determines the allowed width-to-scale
ratios. If the bands have a common fit at unit scale, a positive closed scale
interval gives sharp attainable width bounds.
-/

namespace LeanPool.EddingtonLimitInterface

public section

/-- The inverse of a positive readout is nonnegative exactly up to the sharp zero-width opacity. -/
theorem recoveredSigma_nonneg_iff {lum k M H y : Rat}
    (hlum : 0 < lum) (hH : 0 < H) (hy : 0 < y) :
    0 ≤ recoveredSigma lum k M H y ↔ y ≤ sharpCritOpacity lum k M := by
  rw [recoveredSigma, mul_nonneg_iff_of_pos_left hH, sub_nonneg,
    le_div_iff₀ (mul_pos hy hlum), one_mul, sharpCritOpacity, le_div_iff₀ hlum]

/-- For fixed positive luminosity, coefficient, mass, and scale, the attainable readouts
are precisely the positive opacities up to the zero-width opacity. The width is unique.
This specializes `LeanPool.ColdFrontMeasured.attenuation_degeneracy` from Measured Cold Front
(Joseph Bolle and Kai) by rescaling width and opacity. -/
theorem physical_width_inverse_iff {lum k M H y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M) (hH : 0 < H) :
    (∃! sigma : Rat, 0 ≤ sigma ∧ critOpacity lum k M H sigma = y) ↔
      0 < y ∧ y ≤ sharpCritOpacity lum k M := by
  constructor
  · rintro ⟨sigma, ⟨hs, rfl⟩, _⟩
    exact ⟨critOpacity_pos hlum hk hM hH hs, crit_le_sharp hlum hk hM hH hs⟩
  · rintro ⟨hy, hsharp⟩
    let scale := 2 * sharpCritOpacity lum k M
    have hscale : 0 < scale := mul_pos (by decide) (sharpCritOpacity_pos hlum hk hM)
    have hbounce : ColdFrontMeasured.bounceOf 3 = 1 / 2 := by
      norm_num [ColdFrontMeasured.bounceOf]
    have readout_eq (width : Rat) (hwidth : 0 ≤ width) :
        critOpacity lum k M H width = scale * ColdFrontMeasured.rEff 3 (width / H) := by
      rw [critOpacity_eq_sharp_mul, ColdFrontMeasured.rEff, hbounce]
      have hsum : 0 < H + width := hH.trans_le (le_add_of_nonneg_right hwidth)
      have hload := div_nonneg hwidth hH.le
      have hden : 0 < 1 + width / H := add_pos_of_pos_of_nonneg (by decide) hload
      unfold scale soft ColdFrontMeasured.atten
      field_simp [hH.ne', hsum.ne', hden.ne']
    have hreading : y / scale ≤ ColdFrontMeasured.bounceOf 3 := by
      rw [hbounce, div_le_iff₀ hscale]
      simpa [scale, ← mul_assoc] using hsharp
    obtain ⟨load, hload, hread, hunique⟩ := ColdFrontMeasured.attenuation_degeneracy
      (z := 3) (y := y / scale) (by decide) (div_pos hy hscale) hreading
    refine ⟨H * load, ⟨mul_nonneg hH.le hload, ?_⟩, ?_⟩
    · rw [readout_eq _ (mul_nonneg hH.le hload), mul_comm H load,
        mul_div_cancel_right₀ _ hH.ne', hread, mul_div_cancel₀ _ hscale.ne']
    · rintro width ⟨hwidth, hwread⟩
      have hnormalized : ColdFrontMeasured.rEff 3 (width / H) = y / scale := by
        apply (eq_div_iff hscale.ne').2
        rw [mul_comm, ← readout_eq width hwidth, hwread]
      have heq := hunique (width / H) (div_nonneg hwidth hH.le) hnormalized
      rw [div_eq_iff hH.ne'] at heq
      simpa [mul_comm] using heq

/-- The lower endpoint of a feasible physical width interval, clipped at zero. -/
@[expose] def physicalWidthLower (lum k M H hi : Rat) : Rat :=
  max 0 (recoveredSigma lum k M H hi)

private theorem crit_le_readout_iff {lum k M H sigma y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hy : 0 < y) :
    critOpacity lum k M H sigma ≤ y ↔ recoveredSigma lum k M H y ≤ sigma := by
  simpa only [not_lt] using not_congr (crit_gt_target_iff hlum hk hM hH hs hy).1

private theorem readout_le_crit_iff {lum k M H sigma y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hy : 0 < y) :
    y ≤ critOpacity lum k M H sigma ↔ sigma ≤ recoveredSigma lum k M H y := by
  have h := crit_gt_target_iff hlum hk hM hH hs hy
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h.1, eq_comm (a := y), h.2]

/-- The exact nonnegative width interval for a positive, ordered opacity interval.
The raw lower inverse is clipped when the upper opacity exceeds the zero-width reading. -/
theorem physical_interval_crit_iff {lum k M H sigma lo hi : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M) (hH : 0 < H)
    (hlo : 0 < lo) (horder : lo ≤ hi) :
    (0 ≤ sigma ∧ lo ≤ critOpacity lum k M H sigma ∧ critOpacity lum k M H sigma ≤ hi) ↔
      physicalWidthLower lum k M H hi ≤ sigma ∧ sigma ≤ recoveredSigma lum k M H lo := by
  have hhi := hlo.trans_le horder
  constructor
  · rintro ⟨hs, hbelow, habove⟩
    exact ⟨max_le hs ((crit_le_readout_iff hlum hk hM hH hs hhi).1 habove),
      (readout_le_crit_iff hlum hk hM hH hs hlo).1 hbelow⟩
  · rintro ⟨hlower, hupper⟩
    have hs := (le_max_left 0 _).trans hlower
    exact ⟨hs, (readout_le_crit_iff hlum hk hM hH hs hlo).2 hupper,
      (crit_le_readout_iff hlum hk hM hH hs hhi).2 ((le_max_right 0 _).trans hlower)⟩

/-- When the readout interval meets the physical opacity range, both endpoints of the
recovered physical width interval are attainable. The clipped endpoint reads the lesser
of the upper reported opacity and the zero-width opacity. -/
theorem physical_interval_endpoints {lum k M H lo hi : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M) (hH : 0 < H)
    (hlo : 0 < lo) (horder : lo ≤ hi) (hreachable : lo ≤ sharpCritOpacity lum k M) :
    IsLeast {sigma : Rat | 0 ≤ sigma ∧ lo ≤ critOpacity lum k M H sigma ∧
      critOpacity lum k M H sigma ≤ hi} (physicalWidthLower lum k M H hi) ∧
    IsGreatest {sigma : Rat | 0 ≤ sigma ∧ lo ≤ critOpacity lum k M H sigma ∧
      critOpacity lum k M H sigma ≤ hi} (recoveredSigma lum k M H lo) ∧
    critOpacity lum k M H (physicalWidthLower lum k M H hi) =
      min hi (sharpCritOpacity lum k M) ∧
    critOpacity lum k M H (recoveredSigma lum k M H lo) = lo := by
  have hhi := hlo.trans_le horder
  have interval := fun sigma : Rat =>
    physical_interval_crit_iff (sigma := sigma) hlum hk hM hH hlo horder
  have hwidth : physicalWidthLower lum k M H hi ≤ recoveredSigma lum k M H lo :=
    max_le ((recoveredSigma_nonneg_iff hlum hH hlo).mpr hreachable)
      (recoveredSigma_anti hlum hk hM hH hlo horder)
  refine ⟨⟨(interval _).mpr ⟨le_rfl, hwidth⟩, fun s hs => ((interval s).mp hs).1⟩,
    ⟨(interval _).mpr ⟨hwidth, le_rfl⟩, fun s hs => ((interval s).mp hs).2⟩, ?_,
    crit_recoveredSigma hlum hk hM hH hlo.ne'⟩
  by_cases h : hi ≤ sharpCritOpacity lum k M
  · rw [physicalWidthLower, max_eq_right ((recoveredSigma_nonneg_iff hlum hH hhi).2 h),
      min_eq_left h, crit_recoveredSigma hlum hk hM hH hhi.ne']
  · have hs : recoveredSigma lum k M H hi ≤ 0 :=
      (lt_of_not_ge fun hnonneg => h ((recoveredSigma_nonneg_iff hlum hH hhi).1 hnonneg)).le
    rw [physicalWidthLower, max_eq_left hs, min_eq_right (le_of_lt (lt_of_not_ge h)),
      critOpacity, limitTerm, effMass_zero_width hH, sharpCritOpacity]

/-- An opacity interval measured at a specified mass. -/
structure CriticalOpacityWindow where
  /-- The mass assigned to this readout. -/
  mass : Rat
  /-- Lower critical-opacity readout bound. -/
  lower : Rat
  /-- Upper critical-opacity readout bound. -/
  upper : Rat

/-- Whether the width fits this mass and opacity interval at the given luminosity,
coefficient, and scale. -/
@[expose] def CriticalOpacityWindow.Fits (window : CriticalOpacityWindow)
    (lum k H sigma : Rat) : Prop :=
  window.lower ≤ critOpacity lum k window.mass H sigma ∧
    critOpacity lum k window.mass H sigma ≤ window.upper

/-- The greatest of the clipped lower width endpoints for the measured windows. -/
@[expose] def commonWidthLower {ι : Type*} [Fintype ι] [Nonempty ι]
    (windows : ι → CriticalOpacityWindow) (lum k H : Rat) : Rat :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    physicalWidthLower lum k (windows i).mass H (windows i).upper

/-- The least of the upper width endpoints for the measured windows. -/
@[expose] def commonWidthUpper {ι : Type*} [Fintype ι] [Nonempty ι]
    (windows : ι → CriticalOpacityWindow) (lum k H : Rat) : Rat :=
  Finset.univ.inf' Finset.univ_nonempty fun i =>
    recoveredSigma lum k (windows i).mass H (windows i).lower

/-- For a nonempty finite family of positive, ordered opacity bands at specified positive masses,
a nonnegative width fits all bands exactly when it belongs to the common width interval.
The luminosity, coefficient, and scale are common and positive. -/
theorem physical_common_width_interval_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (windows : ι → CriticalOpacityWindow) (lum k H sigma : Rat)
    (hlum : 0 < lum) (hk : 0 < k) (hH : 0 < H)
    (hM : ∀ i, 0 < (windows i).mass) (hlo : ∀ i, 0 < (windows i).lower)
    (horder : ∀ i, (windows i).lower ≤ (windows i).upper) :
    (0 ≤ sigma ∧ ∀ i, (windows i).Fits lum k H sigma) ↔
      commonWidthLower windows lum k H ≤ sigma ∧ sigma ≤ commonWidthUpper windows lum k H := by
  have interval := fun i =>
    physical_interval_crit_iff (sigma := sigma) hlum hk (hM i) hH (hlo i) (horder i)
  simp only [commonWidthLower, commonWidthUpper, Finset.sup'_le_iff, Finset.le_inf'_iff,
    Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨fun i => ((interval i).1 ⟨hs, h i⟩).1, fun i => ((interval i).1 ⟨hs, h i⟩).2⟩
  · rintro ⟨hlower, hupper⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨((interval i).2 ⟨hlower i, hupper i⟩).1,
      fun j => ((interval j).2 ⟨hlower j, hupper j⟩).2⟩

/-- For a nonempty finite family of positive, ordered opacity bands at specified positive masses
and common positive luminosity, coefficient, and scale, a shared nonnegative width exists exactly
when the greatest clipped lower endpoint is at most the least upper endpoint. Either endpoint
is then a feasible width. -/
theorem physical_common_width_feasible_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (windows : ι → CriticalOpacityWindow) (lum k H : Rat)
    (hlum : 0 < lum) (hk : 0 < k) (hH : 0 < H)
    (hM : ∀ i, 0 < (windows i).mass) (hlo : ∀ i, 0 < (windows i).lower)
    (horder : ∀ i, (windows i).lower ≤ (windows i).upper) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ ∀ i, (windows i).Fits lum k H sigma) ↔
      commonWidthLower windows lum k H ≤ commonWidthUpper windows lum k H := by
  have interval := fun sigma =>
    physical_common_width_interval_iff windows lum k H sigma hlum hk hH hM hlo horder
  constructor
  · rintro ⟨sigma, hf⟩
    have h := (interval sigma).1 hf
    exact h.1.trans h.2
  · intro h
    exact ⟨_, (interval _).2 ⟨le_rfl, h⟩⟩

/-- A positive scale can be normalized to one by dividing the width by the scale. -/
theorem critOpacity_normalize_scale {lum k mass scale width : Rat}
    (hscale : 0 < scale) (hwidth : 0 ≤ width) :
    critOpacity lum k mass scale width = critOpacity lum k mass 1 (width / scale) := by
  rw [critOpacity_eq_sharp_mul, critOpacity_eq_sharp_mul]
  congr 1
  unfold soft
  have hsum : 0 < scale + width := add_pos_of_pos_of_nonneg hscale hwidth
  have hnormalized : 0 < 1 + width / scale :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hwidth hscale.le)
  field_simp [hscale.ne', hsum.ne', hnormalized.ne']

/-- At known positive luminosity, coefficient, and mass, two pairs of positive
scale and nonnegative width yield the same exact opacity exactly when their
width-to-scale ratios agree. -/
theorem critOpacity_eq_iff_width_ratio_eq {lum k mass scale₁ scale₂ width₁ width₂ : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hmass : 0 < mass)
    (hscale₁ : 0 < scale₁) (hscale₂ : 0 < scale₂)
    (hwidth₁ : 0 ≤ width₁) (hwidth₂ : 0 ≤ width₂) :
    critOpacity lum k mass scale₁ width₁ = critOpacity lum k mass scale₂ width₂ ↔
      width₁ / scale₁ = width₂ / scale₂ := by
  rw [critOpacity_normalize_scale hscale₁ hwidth₁,
    critOpacity_normalize_scale hscale₂ hwidth₂]
  exact ⟨crit_inj_width hlum hk hmass one_pos (div_nonneg hwidth₁ hscale₁.le)
    (div_nonneg hwidth₂ hscale₂.le), fun h => congrArg (critOpacity lum k mass 1) h⟩

/-- The joint feasible set for unknown positive scale and nonnegative width lies between two
rays. Their slopes are the common physical width endpoints at scale one. -/
theorem physical_scale_width_fit_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (windows : ι → CriticalOpacityWindow) {lum k scale width : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hscale : 0 < scale)
    (hmass : ∀ i, 0 < (windows i).mass) (hlower : ∀ i, 0 < (windows i).lower)
    (horder : ∀ i, (windows i).lower ≤ (windows i).upper) :
    (0 ≤ width ∧ ∀ i, (windows i).Fits lum k scale width) ↔
      scale * commonWidthLower windows lum k 1 ≤ width ∧
        width ≤ scale * commonWidthUpper windows lum k 1 := by
  have hnormalized := physical_common_width_interval_iff windows lum k 1 (width / scale)
    hlum hk one_pos hmass hlower horder
  rw [mul_comm scale (commonWidthLower windows lum k 1),
    mul_comm scale (commonWidthUpper windows lum k 1),
    ← le_div_iff₀ hscale, ← div_le_iff₀ hscale]
  constructor
  · rintro ⟨hwidth, hfit⟩
    exact hnormalized.1 ⟨div_nonneg hwidth hscale.le, fun i => by
      simpa only [CriticalOpacityWindow.Fits, critOpacity_normalize_scale hscale hwidth]
        using hfit i⟩
  · intro hbounds
    obtain ⟨hnonneg, hfit⟩ := hnormalized.2 hbounds
    have hwidth : 0 ≤ width := by simpa only [zero_mul] using (le_div_iff₀ hscale).1 hnonneg
    exact ⟨hwidth, fun i => by
      simpa only [CriticalOpacityWindow.Fits, critOpacity_normalize_scale hscale hwidth]
        using hfit i⟩

private theorem scale_mul_interval_iff {scaleLower scaleUpper ratioLower ratioUpper width : Rat}
    (hscaleLower : 0 < scaleLower) (hscaleOrder : scaleLower ≤ scaleUpper)
    (hratioLower : 0 ≤ ratioLower) (hratioOrder : ratioLower ≤ ratioUpper) :
    (∃ scale ∈ Set.Icc scaleLower scaleUpper,
      scale * ratioLower ≤ width ∧ width ≤ scale * ratioUpper) ↔
      width ∈ Set.Icc (scaleLower * ratioLower) (scaleUpper * ratioUpper) := by
  have hratioUpper := hratioLower.trans hratioOrder
  constructor
  · rintro ⟨scale, hscale, hlower, hupper⟩
    exact ⟨(mul_le_mul_of_nonneg_right hscale.1 hratioLower).trans hlower,
      hupper.trans (mul_le_mul_of_nonneg_right hscale.2 hratioUpper)⟩
  · intro hwidth
    by_cases hfloor : width ≤ scaleLower * ratioUpper
    · exact ⟨scaleLower, ⟨le_rfl, hscaleOrder⟩, hwidth.1, hfloor⟩
    · have hratioPos : 0 < ratioUpper :=
        hratioUpper.lt_of_ne (fun hzero => hfloor (by simpa [← hzero] using hwidth.2))
      have hupper : width / ratioUpper * ratioUpper = width :=
        div_mul_cancel₀ _ hratioPos.ne'
      refine ⟨width / ratioUpper, ⟨(le_div_iff₀ hratioPos).2 (le_of_not_ge hfloor),
        (div_le_iff₀ hratioPos).2 hwidth.2⟩, ?_, hupper.ge⟩
      have hscale : 0 ≤ width / ratioUpper :=
        hscaleLower.le.trans ((le_div_iff₀ hratioPos).2 (le_of_not_ge hfloor))
      exact (mul_le_mul_of_nonneg_left hratioOrder hscale).trans hupper.le

/-- If the normalized opacity bands admit a common fit, a positive closed scale band gives
sharp width bounds. Every rational width between the endpoints is realized by some scale in
the band, including in the zero-width-only case. -/
theorem physical_width_with_scale_band_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (windows : ι → CriticalOpacityWindow) {lum k scaleLower scaleUpper width : Rat}
    (hlum : 0 < lum) (hk : 0 < k)
    (hscaleLower : 0 < scaleLower) (hscaleOrder : scaleLower ≤ scaleUpper)
    (hmass : ∀ i, 0 < (windows i).mass) (hlower : ∀ i, 0 < (windows i).lower)
    (horder : ∀ i, (windows i).lower ≤ (windows i).upper)
    (hfit : commonWidthLower windows lum k 1 ≤ commonWidthUpper windows lum k 1) :
    (∃ scale ∈ Set.Icc scaleLower scaleUpper,
      0 ≤ width ∧ ∀ i, (windows i).Fits lum k scale width) ↔
      width ∈ Set.Icc (scaleLower * commonWidthLower windows lum k 1)
        (scaleUpper * commonWidthUpper windows lum k 1) := by
  have hlowerNonneg : 0 ≤ commonWidthLower windows lum k 1 := by
    have hnormalized := (physical_common_width_interval_iff windows lum k 1
      (commonWidthLower windows lum k 1) hlum hk one_pos hmass hlower horder).2 ⟨le_rfl, hfit⟩
    exact hnormalized.1
  rw [← scale_mul_interval_iff hscaleLower hscaleOrder hlowerNonneg hfit]
  refine exists_congr fun scale => and_congr_right fun hband => ?_
  exact physical_scale_width_fit_iff windows hlum hk (hscaleLower.trans_le hband.1)
    hmass hlower horder

end

end LeanPool.EddingtonLimitInterface
