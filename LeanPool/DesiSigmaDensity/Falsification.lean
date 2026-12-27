/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiSigmaDensity.WidthSector

/-!
# Falsification bands and the capstone fence

Every declared input carries a stated way to fail. A band
containing both sigma candidates is at least `3241/1000` scaled
units wide, so a narrow sigma band is a genuine prediction
excluding at least one declared candidate. An observed width
outside the one-sided reachable interval between start and target
cannot be produced by the specified evolution at any step count.
An observed readout deviation above `858/10000` falsifies the
declared DESI amplitudes at any phase. A density observed across
critical from its starting sector falsifies the specified density
dynamics or the declared critical value. The capstone collects
the fences so the mesh cannot be quoted without them: candidate
sigma not derived, beat correction, span fence, sector
non-attainment, width non-attainment, and factor cap.
-/

namespace LeanPool.DesiSigmaDensity

public section

/-- MAIN: sigma band minimum width. -/
theorem sigma_band_min_width {lo hi : Rat}
    (h1 : InInterval lo hi sigmaCandScaled)
    (h2 : InInterval lo hi sigmaTangentScaled) :
    3241 / 1000 ≤ hi - lo := by
  have h := band_width_ge h1 h2
  unfold sigmaCandScaled sigmaTangentScaled at h
  rw [absRat_of_nonneg (by grind)] at h
  grind

/-- MAIN: outside the reachable interval, the evolution is falsified. -/
theorem specified_evolution_falsification {t w y : Rat} (h : w ≤ t)
    (hy : y < w ∨ t < y) :
    ∀ n : Nat, iterRat (widthStep t) n w ≠ y := by
  intro n hc
  have hb := width_iterate_between h n
  cases hy with
  | inl hlt => grind
  | inr hlt => grind

/-- Falsification from above target, symmetric. -/
theorem evolution_falsification_above {t w y : Rat} (h : t ≤ w)
    (hy : y < t ∨ w < y) :
    ∀ n : Nat, iterRat (widthStep t) n w ≠ y := by
  intro n hc
  have hb := width_iterate_between_above h n
  cases hy with
  | inl hlt => grind
  | inr hlt => grind

/-- Deviation above the cap falsifies declared amplitudes at any phase. -/
theorem deviation_falsifies_amplitudes {s1 s2 d : Rat} (h1 : absRat s1 ≤ 1)
    (h2 : absRat s2 ≤ 1) (hd : 858 / 10000 < absRat d) :
    deviation amp1 amp2 s1 s2 ≠ d := by
  intro hc
  have h := factor_phase_window h1 h2
  rw [hc] at h
  grind

/-- Observed sector crossing falsifies the specified density dynamics. -/
theorem sector_crossing_falsifies {d y : Rat} (hd : d < 1) (hy : 1 ≤ y) (n : Nat) :
    iterRat (densityStep criticalDensity) n d ≠ y := by
  intro hc
  have h := density_error_sign_preserved hd n
  grind

/-- Downward sector crossing likewise falsifies. -/
theorem sector_crossing_falsifies_super {d y : Rat} (hd : 1 < d) (hy : y ≤ 1) (n : Nat) :
    iterRat (densityStep criticalDensity) n d ≠ y := by
  intro hc
  have h := density_error_sign_preserved_super hd n
  grind

/-- Band containing both declared periods is at least 15.2 Gyr wide. -/
theorem period_band_min_width {lo hi : Rat} (h1 : InInterval lo hi period1)
    (h2 : InInterval lo hi period2) : 152 / 10 ≤ hi - lo := by
  have h := band_width_ge h1 h2
  unfold period1 period2 at h
  rw [absRat_of_nonneg (by grind)] at h
  grind

/-- Band containing both endpoint targets has the target swing as minimum width. -/
theorem width_band_min_width {lo hi : Rat} (h1 : InInterval lo hi (targetWidth 0))
    (h2 : InInterval lo hi (targetWidth 2)) :
    719 / 1000 * (24 / 361) ≤ hi - lo := by
  have h := band_width_ge h2 h1
  rw [targetWidth_gap] at h
  have hpos : (0:Rat) ≤ 719 / 1000 * (24 / 361) := by grind
  rwa [absRat_of_nonneg hpos] at h

/-- From step 24 on, at least one full beat cycle has elapsed. -/
theorem future_phase_threshold (p : Rat) (n : Nat) (hn : 24 ≤ n) :
    p + 1 ≤ phaseAfter n p := by
  rw [phaseAfter_closed]
  have hc : (24 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
  have hmul : (24 : Rat) * (380 / 8757) ≤ (n : Rat) * (380 / 8757) :=
    Rat.mul_le_mul_of_nonneg_right hc (by grind)
  grind

/-- Ten width steps shrink unit error below a sixteenth. -/
theorem width_error_threshold {t w : Rat} (h : absRat (w - t) ≤ 1) :
    absRat (iterRat (widthStep t) 10 w - t) ≤ 1 / 16 := by
  have e := width_iterate_error_closed_form t w 10
  have hp : powRat (3 / 4) 10 ≤ 1 / 16 := by simp [powRat]; grind
  rw [e, absRat_mul,
    absRat_of_nonneg (by have := powRat_three_quarters_pos 10; grind)]
  have a := Rat.mul_le_mul_of_nonneg_right hp (absRat_nonneg (w - t))
  have b : (1 / 16 : Rat) * absRat (w - t) ≤ 1 / 16 := by
    have := Rat.mul_le_mul_of_nonneg_left h (by grind : (0:Rat) ≤ 1 / 16)
    grind
  grind

/-- Twenty density steps shrink unit error below an eighth. -/
theorem density_error_threshold {c d : Rat} (h : absRat (d - c) ≤ 1) :
    absRat (iterRat (densityStep c) 20 d - c) ≤ 1 / 8 := by
  have e := density_iterate_error_closed_form c d 20
  have hp : powRat (7 / 8) 20 ≤ 1 / 8 := by simp [powRat]; grind
  rw [e, absRat_mul,
    absRat_of_nonneg (by have := powRat_seven_eighths_pos 20; grind)]
  have a := Rat.mul_le_mul_of_nonneg_right hp (absRat_nonneg (d - c))
  have b : (1 / 8 : Rat) * absRat (d - c) ≤ 1 / 8 := by
    have := Rat.mul_le_mul_of_nonneg_left h (by grind : (0:Rat) ≤ 1 / 8)
    grind
  grind

/-- MAIN: capstone fence for the whole mesh. -/
theorem desi_sigma_density_capstone : beatPeriod period1 period2 - 229 / 10 = 11 / 76 ∧
    dataSpan < period2 / 2 ∧
    sigmaTangentScaled ≠ sigmaCandScaled ∧
    (∀ lo hi : Rat, InInterval lo hi sigmaCandScaled →
      InInterval lo hi sigmaTangentScaled → 3241 / 1000 ≤ hi - lo) ∧
    (∀ d : Rat, d ≠ 1 → ∀ n : Nat,
      sectorOf (iterRat (densityStep criticalDensity) n d) = sectorOf d) ∧
    (∀ t w : Rat, w ≠ t → ∀ n : Nat, iterRat (widthStep t) n w ≠ t) ∧
    factor amp1 amp2 1 1 = 10858 / 10000 ∧
    phaseAfter 8757 0 = 380 := by
  refine ⟨beat_gap, span_lt_half_short, ?_, ?_, ?_, ?_,
    factor_corner_hi, ?_⟩
  · unfold sigmaTangentScaled sigmaCandScaled; grind
  · intro lo hi h1 h2; exact sigma_band_min_width h1 h2
  · intro d hd n; exact (density_sector_no_finite_attainment hd n).1
  · intro t w hw n; exact (width_no_finite_attainment hw n).1
  · have h := (phase_cycle_attainment 0).1; grind


/-! ## Threshold comparisons -/

/-- Band containing exact and stated beats is at least the gap wide. -/
theorem beat_band_min_width {lo hi : Rat} (h1 : InInterval lo hi (beatPeriod period1 period2))
    (h2 : InInterval lo hi (229 / 10)) : 11 / 76 ≤ hi - lo := by
  have h := band_width_ge h1 h2
  rw [beat_gap] at h
  rwa [absRat_of_nonneg (by grind)] at h

/-- Band containing both factor corners spans the full modulation range. -/
theorem factor_band_min_width {lo hi : Rat}
    (h1 : InInterval lo hi (factor amp1 amp2 1 1))
    (h2 : InInterval lo hi (factor amp1 amp2 (-1) (-1))) :
    1716 / 10000 ≤ hi - lo := by
  have h := band_width_ge h1 h2
  rw [factor_corner_hi, factor_corner_lo] at h
  rw [absRat_of_nonneg (by grind)] at h
  grind

/-- Reachable widths lie in the start-target interval. -/
theorem width_reachable_subset {t w : Rat} (h : w ≤ t) (n : Nat) :
    InInterval w t (iterRat (widthStep t) n w) := by
  exact width_iterate_between h n

/-- Reachable densities lie between start and critical. -/
theorem density_reachable_subset {d : Rat} (h : d ≤ 1) (n : Nat) :
    InInterval d 1 (iterRat (densityStep criticalDensity) n d) := by
  have hb := density_iterate_between (c := criticalDensity) (show d ≤ criticalDensity from h) n
  unfold criticalDensity at hb
  exact hb

/-- Phase never returns below its start: backward phase falsifies. -/
theorem phase_falsification_window (p y : Rat) (hy : y < p) (n : Nat) :
    phaseAfter n p ≠ y := by
  intro hc
  have h1 : p ≤ phaseAfter n p := by
      rw [phaseAfter_closed]
      have hc2 : (0:Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
      have := Rat.mul_nonneg hc2 (show (0:Rat) ≤ 380 / 8757 by grind)
      grind
  grind

/-- Band around candidate sigma narrower than the gap excludes tangent sigma. -/
theorem sigma_prediction_excludes {lo hi : Rat}
    (h1 : InInterval lo hi sigmaCandScaled) (hwidth : hi - lo < 3241 / 1000) :
    ¬ InInterval lo hi sigmaTangentScaled := by
  intro h2
  have := sigma_band_min_width h1 h2
  grind

