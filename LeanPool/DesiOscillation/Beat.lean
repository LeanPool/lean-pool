/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiOscillation.Basic

/-!
# Beat period: exact arithmetic, sensitivity, and the 22.9 correction

Candidate model only; declared periods are chosen-fit inputs (see
`Basic`), not derived. For periods `p1 > p2 > 0` the beat period is
`beatPeriod p1 p2 = p1 * p2 / (p1 - p2)`, the reciprocal of the
frequency difference. This module proves its monotonicity in each
period, exact finite-difference sensitivity formulas, interval
propagation over rounding boxes, inverse solves, and the stated-fit
arithmetic.

Period correction, stated plainly: from the stated rounded DESI
periods `27.8` and `12.6` Gyr the beat period is exactly
`8757/380 = 23.04...` Gyr, not the `22.9` Gyr stated in the source
fit. The gap is exactly `11/76` Gyr. The stated `22.9` is not
excluded by rounding alone: the rounding box
`p1 ∈ [27.75, 27.85]`, `p2 ∈ [12.55, 12.65]` maps into
`[22.84, 23.25]`, and holding `p1 = 27.8` fixed, `p2 = 31831/2535
= 12.556...` (which rounds to `12.6`) gives beat exactly `22.9`,
while holding `p2 = 12.6` fixed would need `p1 = 28.01...`, outside
its rounding box. So the correction is: quote `23.04` from the
rounded periods, or publish unrounded periods; `22.9` as written
does not reproduce. Period instability across the five stated fits
is also exact here: `P1` spreads over `16.73` Gyr and the implied
beat over more than `17` Gyr, so no beat period is pinned.
-/

namespace LeanPool.DesiOscillation

public section

/-- Beat period of two periods `p1 > p2 > 0` (Gyr). -/
@[expose] def beatPeriod (p1 p2 : Rat) : Rat := p1 * p2 / (p1 - p2)

/-- Frequency (cycles per Gyr) of a period. -/
@[expose] def freq (p : Rat) : Rat := 1 / p

/-- Sensitivity of the beat period to the shorter period:
`(p1 / (p1 - p2))^2`, the exact finite-difference factor in the
limit; here it is used through exact difference formulas. -/
@[expose] def beatSens2 (p1 p2 : Rat) : Rat :=
  (p1 / (p1 - p2)) * (p1 / (p1 - p2))

/-- Sensitivity of the beat period to the longer period:
`(p2 / (p1 - p2))^2`. -/
@[expose] def beatSens1 (p1 p2 : Rat) : Rat :=
  (p2 / (p1 - p2)) * (p2 / (p1 - p2))

theorem inv_anti_mono {a b : Rat} (ha : 0 < a) (hb : 0 < b)
    (h : a < b) : b⁻¹ < a⁻¹ := by
  have h1 : 0 < a⁻¹ := Rat.inv_pos.mpr ha
  have h2 : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  have h3 := Rat.mul_lt_mul_of_pos_left h
    (Rat.mul_pos h1 h2)
  have e1 : a⁻¹ * b⁻¹ * a = b⁻¹ := by grind
  have e2 : a⁻¹ * b⁻¹ * b = a⁻¹ := by grind
  grind

theorem div_le_of_den_le {a b c : Rat} (ha : 0 ≤ a)
    (hb : 0 < b) (hbc : b ≤ c) : a / c ≤ a / b := by
  by_cases heq : b = c
  · subst heq; grind
  · have hinv : c⁻¹ < b⁻¹ := inv_anti_mono hb (by grind) (by grind)
    have h := Rat.mul_le_mul_of_nonneg_left (by grind : c⁻¹ ≤ b⁻¹) ha
    grind

theorem absRat_div (x y : Rat) :
    absRat (x / y) = absRat x / absRat y := by
  by_cases hy : y = 0
  · subst hy
    have h0 : x / 0 = 0 := by grind
    rw [h0]
    have h1 : absRat (0:Rat) = 0 := by simp [absRat]
    rw [h1]
    grind
  · have h1 : absRat (x / y) * absRat y = absRat x := by
      rw [← absRat_mul]
      have he : x / y * y = x := by grind
      rw [he]
    have h2 : absRat y ≠ 0 := by
      intro h; exact hy (absRat_eq_zero_iff.mp h)
    grind

theorem beatPeriod_pos {p1 p2 : Rat} (h2 : 0 < p2) (h : p2 < p1) :
    0 < beatPeriod p1 p2 := by
  unfold beatPeriod
  have hnum : 0 < p1 * p2 := Rat.mul_pos (by grind) h2
  have hden : 0 < p1 - p2 := by grind
  have := Rat.mul_pos hnum (Rat.inv_pos.mpr hden)
  grind

theorem beatPeriod_freq_identity {p1 p2 : Rat}
    (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hd : p1 - p2 ≠ 0) :
    beatPeriod p1 p2 * (freq p2 - freq p1) = 1 := by
  simp [beatPeriod, freq]; grind

theorem beatPeriod_eq_inv_freq_diff {p1 p2 : Rat}
    (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hd : p1 - p2 ≠ 0) :
    beatPeriod p1 p2 = 1 / (freq p2 - freq p1) := by
  simp [beatPeriod, freq]; grind

theorem freq_declared : freq period2 - freq period1 = 380 / 8757 := by
  simp [freq, period1, period2]; grind

/-- The beat period always exceeds the shorter period. -/
theorem beatPeriod_gt_short {p1 p2 : Rat} (h2 : 0 < p2) (h : p2 < p1) :
    p2 < beatPeriod p1 p2 := by
  have hdiff : beatPeriod p1 p2 - p2
      = p2 * p2 / (p1 - p2) := by
    unfold beatPeriod; grind
  have hpos : 0 < p2 * p2 / (p1 - p2) := by
    have hnum := Rat.mul_pos h2 h2
    have hden : 0 < p1 - p2 := by grind
    have := Rat.mul_pos hnum (Rat.inv_pos.mpr hden)
    grind
  grind

/-- Exact comparison with the longer period: the beat exceeds `p1`
iff `p1 < 2 * p2`. For the declared pair `2 * 12.6 = 25.2 < 27.8`,
so the beat `23.04` sits below `P1` and above `P2`. -/
theorem beatPeriod_sub_long (p1 p2 : Rat) (hd : p1 - p2 ≠ 0) :
    beatPeriod p1 p2 - p1 = p1 * (2 * p2 - p1) / (p1 - p2) := by
  unfold beatPeriod; grind

theorem beatPeriod_lt_long_iff {p1 p2 : Rat}
    (h1 : 0 < p1) (h : p2 < p1) :
    beatPeriod p1 p2 < p1 ↔ 2 * p2 < p1 := by
  have hd : p1 - p2 ≠ 0 := by grind
  have heq := beatPeriod_sub_long p1 p2 hd
  have hden : 0 < p1 - p2 := by grind
  constructor
  · intro hlt
    by_cases hc : 2 * p2 < p1
    · exact hc
    · exfalso
      have hnum : 0 ≤ p1 * (2 * p2 - p1) :=
        Rat.mul_nonneg (by grind) (by grind)
      have hfrac : 0 ≤ p1 * (2 * p2 - p1) / (p1 - p2) := by
        have hinv : (0:Rat) ≤ (p1 - p2)⁻¹ := by
          have := Rat.inv_pos.mpr hden; grind
        have hmul := Rat.mul_nonneg hnum hinv
        grind
      grind
  · intro hlt
    have hnum : p1 * (2 * p2 - p1) < 0 := by
      have hpos := Rat.mul_pos h1 (show (0:Rat) < p1 - 2 * p2 by grind)
      grind
    have hfrac : p1 * (2 * p2 - p1) / (p1 - p2) < 0 := by
      have hpos := Rat.mul_pos (show (0:Rat) < -(p1 * (2 * p2 - p1))
        by grind) (Rat.inv_pos.mpr hden)
      grind
    grind

/-! ## Monotonicity and exact sensitivity -/

theorem beatPeriod_diff_short (p1 p2 h : Rat)
    (hd1 : p1 - p2 ≠ 0) (hd2 : p1 - (p2 + h) ≠ 0) :
    beatPeriod p1 (p2 + h) - beatPeriod p1 p2
      = h * (p1 * p1) / ((p1 - (p2 + h)) * (p1 - p2)) := by
  unfold beatPeriod; grind

theorem beatPeriod_diff_long (p1 p2 h : Rat)
    (hd1 : p1 - p2 ≠ 0) (hd2 : p1 + h - p2 ≠ 0) :
    beatPeriod (p1 + h) p2 - beatPeriod p1 p2
      = -(h * (p2 * p2)) / ((p1 + h - p2) * (p1 - p2)) := by
  unfold beatPeriod; grind

/-- Beat period is strictly increasing in the shorter period. -/
theorem beatPeriod_mono_short {p1 p2 q2 : Rat}
    (h2 : 0 < p2) (hq : p2 < q2) (h1 : q2 < p1) :
    beatPeriod p1 p2 < beatPeriod p1 q2 := by
  have heq := beatPeriod_diff_short p1 p2 (q2 - p2)
    (by grind) (by grind)
  have hstep : p2 + (q2 - p2) = q2 := by grind
  rw [hstep] at heq
  have hnum : 0 < (q2 - p2) * (p1 * p1) :=
    Rat.mul_pos (by grind) (Rat.mul_pos (by grind) (by grind))
  have hden : 0 < (p1 - q2) * (p1 - p2) :=
    Rat.mul_pos (by grind) (by grind)
  have hfrac : 0 < (q2 - p2) * (p1 * p1)
      / ((p1 - q2) * (p1 - p2)) := by
    have := Rat.mul_pos hnum (Rat.inv_pos.mpr hden)
    grind
  grind

/-- Beat period is strictly decreasing in the longer period:
pushing the two periods apart shortens the beat. -/
theorem beatPeriod_anti_mono_long {p1 q1 p2 : Rat}
    (h2 : 0 < p2) (h1 : p2 < p1) (hq : p1 < q1) :
    beatPeriod q1 p2 < beatPeriod p1 p2 := by
  have heq := beatPeriod_diff_long p1 p2 (q1 - p1)
    (by grind) (by grind)
  have hstep : p1 + (q1 - p1) = q1 := by grind
  rw [hstep] at heq
  have hnum : 0 < (q1 - p1) * (p2 * p2) :=
    Rat.mul_pos (by grind) (Rat.mul_pos h2 h2)
  have hden : 0 < (q1 - p2) * (p1 - p2) :=
    Rat.mul_pos (by grind) (by grind)
  have hfrac : 0 < (q1 - p1) * (p2 * p2)
      / ((q1 - p2) * (p1 - p2)) := by
    have := Rat.mul_pos hnum (Rat.inv_pos.mpr hden)
    grind
  grind

/-- Interval propagation: over period boxes with the shorter box
entirely below the longer box, the beat range is exactly bracketed
by the corner beats. No sampling, no widening beyond the corners. -/
theorem beatPeriod_interval {a b c d p1 p2 : Rat}
    (hc : 0 < c) (hcd : c ≤ d) (hda : d < a) (hab : a ≤ b)
    (hp1 : a ≤ p1 ∧ p1 ≤ b) (hp2 : c ≤ p2 ∧ p2 ≤ d) :
    beatPeriod b c ≤ beatPeriod p1 p2
      ∧ beatPeriod p1 p2 ≤ beatPeriod a d := by
  constructor
  · by_cases hpe : p1 = b
    · subst hpe
      by_cases hqe : p2 = c
      · subst hqe; grind
      · have hlt := beatPeriod_mono_short (p1 := p1) (p2 := c)
          (q2 := p2) hc (by grind) (by grind)
        grind
    · have hlt1 := beatPeriod_anti_mono_long (p1 := p1) (q1 := b)
        (p2 := p2) (by grind) (by grind) (by grind)
      by_cases hqe : p2 = c
      · subst hqe; grind
      · have hlt2 := beatPeriod_mono_short (p1 := b) (p2 := c)
          (q2 := p2) hc (by grind) (by grind)
        grind
  · by_cases hpe : p1 = a
    · subst hpe
      by_cases hqe : p2 = d
      · subst hqe; grind
      · have hlt := beatPeriod_mono_short (p1 := p1) (p2 := p2)
          (q2 := d) (by grind) (by grind) (by grind)
        grind
    · have hlt1 := beatPeriod_anti_mono_long (p1 := a) (q1 := p1)
        (p2 := p2) (by grind) (by grind) (by grind)
      by_cases hqe : p2 = d
      · subst hqe; grind
      · have hlt2 := beatPeriod_mono_short (p1 := a) (p2 := p2)
          (q2 := d) (by grind) (by grind) hda
        grind

theorem beatSens_declared :
    beatSens2 period1 period2 = 19321 / 5776
      ∧ beatSens1 period1 period2 = 3969 / 5776 := by
  simp [beatSens2, beatSens1, period1, period2]
  constructor <;> grind

theorem beatSens_bounds :
    334 / 100 < beatSens2 period1 period2
      ∧ beatSens2 period1 period2 < 335 / 100
      ∧ 68 / 100 < beatSens1 period1 period2
      ∧ beatSens1 period1 period2 < 69 / 100 := by
  rw [beatSens_declared.1, beatSens_declared.2]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- The beat is about five times more sensitive to the shorter
period than to the longer one at the declared pair: sensitivity
ratio is exactly the squared period ratio. A `0.1` Gyr move in
`P2` moves the beat by about `0.33` Gyr; the same move in `P1`
moves it by about `0.07` Gyr in the opposite direction. -/
theorem beatSens_ratio (p1 p2 : Rat) (hd : p1 - p2 ≠ 0)
    (h2 : p2 ≠ 0) :
    beatSens2 p1 p2 / beatSens1 p1 p2 = (p1 / p2) * (p1 / p2) := by
  simp [beatSens2, beatSens1]; grind

theorem beatSens_ratio_declared :
    486 / 100 < beatSens2 period1 period2 / beatSens1 period1 period2
      ∧ beatSens2 period1 period2 / beatSens1 period1 period2
        < 487 / 100 := by
  rw [beatSens_ratio period1 period2 (by simp [period1, period2]; grind)
    (by simp [period2]; grind), period_ratio]
  constructor <;> grind

/-- Finite-difference bound in the shorter period over a box:
moving `p2` by `h` inside `[c, d]` below `p1` moves the beat by at
most `|h| * p1^2 / (p1 - d)^2`, the worst corner sensitivity. -/
theorem beatPeriod_short_shift_bound {p1 p2 h d : Rat}
    (hp2 : 0 < p2) (hpd : p2 + h ≤ d) (hd : d < p1)
    (hp2d : p2 ≤ d) :
    absRat (beatPeriod p1 (p2 + h) - beatPeriod p1 p2)
      ≤ absRat h * (p1 * p1) / ((p1 - d) * (p1 - d)) := by
  have heq := beatPeriod_diff_short p1 p2 h (by grind) (by grind)
  rw [heq]
  have hden1 : 0 < p1 - d := by grind
  have hden2 : 0 < p1 - (p2 + h) := by grind
  have hden3 : 0 < p1 - p2 := by grind
  have hle1 : p1 - d ≤ p1 - (p2 + h) := by grind
  have hle2 : p1 - d ≤ p1 - p2 := by grind
  have hprod : (p1 - d) * (p1 - d)
      ≤ (p1 - (p2 + h)) * (p1 - p2) := by
    have step1 := Rat.mul_le_mul_of_nonneg_right hle1
      (by grind : (0:Rat) ≤ p1 - d)
    have step2 := Rat.mul_le_mul_of_nonneg_left hle2
      (by grind : (0:Rat) ≤ p1 - (p2 + h))
    grind
  rw [absRat_div, absRat_mul]
  have hp1 : 0 < p1 := by grind
  have hnum : absRat (p1 * p1) = p1 * p1 :=
    absRat_of_nonneg (Rat.mul_nonneg (by grind) (by grind))
  rw [hnum]
  have hdenabs : absRat ((p1 - (p2 + h)) * (p1 - p2))
      = (p1 - (p2 + h)) * (p1 - p2) :=
    absRat_of_nonneg (by
      have := Rat.mul_pos hden2 hden3; grind)
  rw [hdenabs]
  exact div_le_of_den_le
    (Rat.mul_nonneg (absRat_nonneg h)
      (Rat.mul_nonneg (by grind) (by grind)))
    (Rat.mul_pos hden1 hden1) hprod

/-! ## Declared periods: exact beat and the stated-value correction -/

/-- Exact beat from the stated rounded DESI periods:
`8757/380 = 23.0447...` Gyr. -/
theorem beat_declared_exact :
    beatPeriod period1 period2 = 8757 / 380 := by
  simp [beatPeriod, period1, period2]; grind

theorem beat_declared_bounds :
    2304 / 100 < beatPeriod period1 period2
      ∧ beatPeriod period1 period2 < 2305 / 100 := by
  rw [beat_declared_exact]; constructor <;> grind

/-- Period correction: the stated beat `22.9` Gyr is below the exact
beat from the stated rounded periods, by exactly `11/76` Gyr
(about `0.145` Gyr). Quoting `22.9` alongside `27.8` and `12.6`
does not reproduce; one of the three numbers must move. -/
theorem beat_stated_correction :
    beatPeriod period1 period2 - 229 / 10 = 11 / 76
      ∧ 229 / 10 < beatPeriod period1 period2
      ∧ 14 / 100 < beatPeriod period1 period2 - 229 / 10
      ∧ beatPeriod period1 period2 - 229 / 10 < 15 / 100 := by
  rw [beat_declared_exact]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem beat_declared_between :
    period2 < beatPeriod period1 period2
      ∧ beatPeriod period1 period2 < period1 := by
  constructor
  · exact beatPeriod_gt_short (by simp [period2]; grind)
      (by simp [period1, period2]; grind)
  · rw [beat_declared_exact]; simp [period1]; grind

/-- Rounding box propagation: any unrounded periods rounding to
`27.8` and `12.6` at one decimal have beat in `[22.84, 23.25]`.
The stated `22.9` lies inside, so rounding can explain it, but
only with unrounded values that must then be published. -/
theorem beat_rounding_box {p1 p2 : Rat}
    (hp1 : 2775 / 100 ≤ p1 ∧ p1 ≤ 2785 / 100)
    (hp2 : 1255 / 100 ≤ p2 ∧ p2 ≤ 1265 / 100) :
    2284 / 100 ≤ beatPeriod p1 p2 ∧ beatPeriod p1 p2 ≤ 2325 / 100 := by
  have h := beatPeriod_interval (a := 2775 / 100) (b := 2785 / 100)
    (c := 1255 / 100) (d := 1265 / 100) (by grind) (by grind)
    (by grind) (by grind) hp1 hp2
  have hlo : 2284 / 100 ≤ beatPeriod (2785 / 100) (1255 / 100) := by
    unfold beatPeriod; grind
  have hhi : beatPeriod (2775 / 100) (1265 / 100) ≤ 2325 / 100 := by
    unfold beatPeriod; grind
  constructor <;> grind

theorem beat_stated_in_rounding_box :
    (2284 / 100 : Rat) ≤ 229 / 10 ∧ (229 / 10 : Rat) ≤ 2325 / 100 := by
  constructor <;> grind

/-! ## Inverse solves: what unrounded periods would give 22.9 -/

theorem beatPeriod_eq_iff_short {p1 p2 b : Rat}
    (h1 : 0 < p1) (h2 : 0 < p2) (hb : 0 < b) (h : p2 < p1) :
    beatPeriod p1 p2 = b ↔ p2 = b * p1 / (b + p1) := by
  unfold beatPeriod
  constructor <;> intro he <;> grind

theorem beatPeriod_eq_iff_long {p1 p2 b : Rat}
    (h1 : 0 < p1) (h2 : 0 < p2) (hb : p2 < b) (h : p2 < p1) :
    beatPeriod p1 p2 = b ↔ p1 = b * p2 / (b - p2) := by
  unfold beatPeriod
  constructor <;> intro he <;> grind

/-- Holding `P1 = 27.8` fixed, beat `22.9` needs
`P2 = 31831/2535 = 12.556...`, inside the `12.6` rounding box.
Holding `P2 = 12.6` fixed, it needs `P1 = 14427/515 = 28.01...`,
outside the `27.8` rounding box. The rounding rescue, if any,
runs through the shorter period, exactly where sensitivity is
highest. -/
theorem beat_stated_inverse_solves :
    beatPeriod period1 (31831 / 2535) = 229 / 10
      ∧ 1255 / 100 ≤ 31831 / 2535 ∧ 31831 / 2535 ≤ 1265 / 100
      ∧ beatPeriod (14427 / 515) period2 = 229 / 10
      ∧ 2785 / 100 < 14427 / 515 := by
  refine ⟨by simp [beatPeriod, period1]; grind, by grind, by grind,
    by simp [beatPeriod, period2]; grind, by grind⟩

/-! ## Five stated fits: periods and beats are not pinned -/

/-- Stated `P1` values across datasets (Gyr): DESI-only `27.8`,
historical `13.5`, H55 refit `13.54`, H55+BAO refit `11.07`,
H55+SN refit `18.29`. Spread exactly `16.73` Gyr. -/
theorem period1_spread :
    (278 / 10 : Rat) - 1107 / 100 = 1673 / 100
      ∧ (1107 / 100 : Rat) < 135 / 10 ∧ (135 / 10 : Rat) < 1354 / 100
      ∧ (1354 / 100 : Rat) < 1829 / 100
      ∧ (1829 / 100 : Rat) < 278 / 10 := by
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Stated `P2` values: DESI-only `12.6` against `4.22`--`4.38` in
every refit. Spread exactly `8.38` Gyr; the DESI-only value is
nearly triple the refit cluster. -/
theorem period2_spread :
    (126 / 10 : Rat) - 422 / 100 = 419 / 50
      ∧ (422 / 100 : Rat) < 429 / 100 ∧ (429 / 100 : Rat) < 43 / 10
      ∧ (43 / 10 : Rat) < 438 / 100 ∧ (438 / 100 : Rat) < 126 / 10
      ∧ 2 * (438 / 100 : Rat) < 126 / 10 := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem beat_historical_exact :
    beatPeriod (135 / 10) (43 / 10) = 1161 / 184
      ∧ 63 / 10 < beatPeriod (135 / 10) (43 / 10)
      ∧ beatPeriod (135 / 10) (43 / 10) < 64 / 10 := by
  unfold beatPeriod
  refine ⟨by grind, by grind, by grind⟩

theorem beat_refit_bounds :
    627 / 100 < beatPeriod (1354 / 100) (429 / 100)
      ∧ beatPeriod (1354 / 100) (429 / 100) < 628 / 100
      ∧ 724 / 100 < beatPeriod (1107 / 100) (438 / 100)
      ∧ beatPeriod (1107 / 100) (438 / 100) < 725 / 100
      ∧ 548 / 100 < beatPeriod (1829 / 100) (422 / 100)
      ∧ beatPeriod (1829 / 100) (422 / 100) < 549 / 100 := by
  unfold beatPeriod
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Implied beat periods across the five stated fits spread over
more than `17` Gyr (`5.48` to `23.04`). There is no pinned beat
period to quote until the periods themselves are pinned. -/
theorem beat_spread_across_fits :
    17 < beatPeriod period1 period2
      - beatPeriod (1829 / 100) (422 / 100) := by
  rw [beat_declared_exact]
  unfold beatPeriod
  grind

/-! ## Stated frequencies against pi bounds -/

/-- With `pi` bracketed as a hypothesis (no pi is formalized),
the stated `omega2 = 1/2` exceeds `2 * pi / period2`: it is the
search bound, not the frequency of the stated period. The stated
`omega1` sits below `2 * pi / period1`. Both stated frequencies
are rounded or bounded values, not exact period reciprocals. -/
theorem omega_stated_vs_pi {pi : Rat}
    (hlo : 31415 / 10000 < pi) (hhi : pi < 31416 / 10000) :
    2 * pi / period2 < omega2 ∧ omega1 < 2 * pi / period1 := by
  simp [period1, period2, omega1, omega2]
  constructor <;> grind

/-- Beat angular frequency from the exact beat period lies below
the stated frequency difference `omega2 - omega1 = 0.2742`, while
the stated beat `22.9` would put it above `0.2742` at the upper pi
bound: the stated trio (frequencies, periods, beat) is not
mutually exact under any pi in the bracket. -/
theorem beat_omega_vs_stated {pi : Rat}
    (_hlo : 31415 / 10000 < pi) (hhi : pi < 31416 / 10000) :
    2 * pi / beatPeriod period1 period2 < omega2 - omega1 := by
  rw [beat_declared_exact]
  simp [omega1, omega2]
  grind


end

end LeanPool.DesiOscillation
