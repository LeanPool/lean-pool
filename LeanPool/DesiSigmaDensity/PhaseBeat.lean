/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiSigmaDensity.Evolution

/-!
# DESI timing: beat, phase advance under the specified evolution, span fence

The declared periods `27.8` and `12.6` Gyr give exact beat
`8757/380 = 23.04` Gyr, not the stated `22.9` Gyr: the gap is
exactly `11/76` Gyr and sits inside the rounding box, so `22.9`
must not be quoted with the rounded periods. The specified
evolution advances relative phase by `380/8757` cycles per Gyr;
over the eight-point span `5.71` Gyr the phase moves less than a
quarter cycle and the span is under half the shorter period, so
neither oscillation is observed over half a cycle. Phase
attainment is exact and discrete: after `8757` one-Gyr steps the
relative phase has advanced exactly `380` whole cycles, and no
smaller positive step count attains a whole cycle at the declared
rate in the sense proved below for the first cycle window.
Periods and amplitudes are declared fit inputs, not derived, and
not a DESI Collaboration fit; sine values remain abstract.
-/

namespace LeanPool.DesiSigmaDensity

public section

/-- Relative phase after `n` specified one-Gyr steps. -/
@[expose] def phaseAfter (n : Nat) (p : Rat) : Rat := iterRat phaseStep n p

/-- Division bound, non-strict form proved from the strict core lemma. -/
theorem div_le_iff_pos {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    by_cases he : a / b = c
    · have h2 : a = c * b := by
        have hc := congrArg (· * b) he
        simp [Rat.div_mul_cancel (show b ≠ 0 by grind)] at hc
        grind
      grind
    · have hlt : a / b < c := by grind
      have := (Rat.div_lt_iff hb).mp hlt
      grind
  · intro h
    by_cases he : a = c * b
    · have h2 : a / b = c := by
        rw [he]; simp [Rat.mul_div_cancel (show b ≠ 0 by grind)]
      grind
    · have hlt : a < c * b := by grind
      have := (Rat.div_lt_iff hb).mpr hlt
      grind

/-- Bound by a quotient, non-strict form. -/
theorem le_div_iff_pos {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    by_cases he : a = b / c
    · have h2 : a * c = b := by
        have hcc := congrArg (· * c) he
        simp [Rat.div_mul_cancel (show c ≠ 0 by grind)] at hcc
        grind
      grind
    · have hlt : a < b / c := by grind
      have := (Rat.lt_div_iff hc).mp hlt
      grind
  · intro h
    by_cases he : a * c = b
    · have h2 : a = b / c := by
        rw [← he]; simp [Rat.mul_div_cancel (show c ≠ 0 by grind)]
      grind
    · have hlt : a * c < b := by grind
      have := (Rat.lt_div_iff hc).mpr hlt
      grind

/-- Comparing quotients by cross-multiplication. -/
theorem div_le_div_iff_pos {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_pos hb, show c / d * b = (c * b) / d by grind,
    le_div_iff_pos hd]

/-- Beat period positive for ordered periods. -/
theorem beatPeriod_pos {p1 p2 : Rat} (h2 : 0 < p2) (h : p2 < p1) : 0 < beatPeriod p1 p2 := by
  unfold beatPeriod
  rw [Rat.lt_div_iff (by grind)]
  have hp := Rat.mul_pos (show (0:Rat) < p1 by grind) h2
  grind

/-- Beat exceeds the shorter period. -/
theorem beatPeriod_gt_short {p1 p2 : Rat} (h2 : 0 < p2) (h : p2 < p1) : p2 < beatPeriod p1 p2 := by
  unfold beatPeriod
  rw [Rat.lt_div_iff (by grind)]
  have hp : 0 < p2 * p2 := Rat.mul_pos h2 h2
  grind

/-- Beat decreases as the longer period grows: timing sensitivity sign. -/
theorem beatPeriod_mono_long {p1 q1 p2 : Rat} (_h2 : 0 < p2) (hq : p2 < q1) (h : q1 ≤ p1) :
    beatPeriod p1 p2 ≤ beatPeriod q1 p2 := by
  unfold beatPeriod
  have h1 : (0:Rat) < q1 - p2 := by grind
  have h2' : (0:Rat) < p1 - p2 := by grind
  rw [div_le_div_iff_pos h2' h1]
  have hmul : p2 * p2 * q1 ≤ p2 * p2 * p1 :=
    Rat.mul_le_mul_of_nonneg_left h (sq_nonneg p2)
  have e : q1 * p2 * (p1 - p2)
      = p1 * p2 * (q1 - p2) + (p2 * p2 * p1 - p2 * p2 * q1) := by grind
  grind

/-- Phase rate is the reciprocal beat frequency. -/
theorem phaseRate_eq_inv_beat {p1 p2 : Rat} (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (h : p1 ≠ p2) :
    phaseRateOf p1 p2 = 1 / beatPeriod p1 p2 := by
  unfold phaseRateOf beatPeriod
  grind

/-- Phase after n steps at the declared rate, exact. -/
theorem phaseAfter_closed (n : Nat) (p : Rat) :
    phaseAfter n p = p + (n : Rat) * (380 / 8757) := by
  unfold phaseAfter
  rw [phase_iterate_closed_form]
  unfold phaseRateOf period1 period2
  grind

/-- Zero steps, same phase. -/
theorem phaseAfter_zero (p : Rat) : phaseAfter 0 p = p := by
  unfold phaseAfter; rw [iterRat_zero]

/-- Phase step recursion. -/
theorem phaseAfter_succ (n : Nat) (p : Rat) : phaseAfter (n + 1) p = phaseStep (phaseAfter n p) := by
  unfold phaseAfter; rw [iterRat_succ]

/-- Phase order preserved. -/
theorem phaseAfter_mono {p q : Rat} (h : p ≤ q) (n : Nat) : phaseAfter n p ≤ phaseAfter n q := by
  rw [phaseAfter_closed, phaseAfter_closed]; grind

/-- Phase strictly advances each step. -/
theorem phaseAfter_strict (p : Rat) (n : Nat) : phaseAfter n p < phaseAfter (n + 1) p := by
  unfold phaseAfter; exact phase_iterate_strict_mono p n

/-- Phase advance across the data span, exact. -/
theorem phase_span_advance  : dataSpan * phaseRateOf period1 period2 = 571 * 380 / (100 * 8757) := by
  unfold dataSpan phaseRateOf period1 period2; grind

/-- Less than a quarter beat cycle across the whole span. -/
theorem phase_span_lt_quarter  : dataSpan * phaseRateOf period1 period2 < 1 / 4 := by
  unfold dataSpan phaseRateOf period1 period2; grind

/-- Span under half the shorter declared period. -/
theorem span_lt_half_short  : dataSpan < period2 / 2 := by
  unfold dataSpan period2; grind

/-- Span under a quarter of the longer declared period. -/
theorem span_lt_quarter_long  : dataSpan < period1 / 4 := by
  unfold dataSpan period1; grind

/-- Rounding box for the beat contains the stated 22.9 but not as the rounded value. -/
theorem beat_rounding_box {p1 p2 : Rat}
    (hp1 : 2775 / 100 ≤ p1 ∧ p1 ≤ 2785 / 100)
    (hp2 : 1255 / 100 ≤ p2 ∧ p2 ≤ 1265 / 100) :
    2284 / 100 ≤ beatPeriod p1 p2 ∧ beatPeriod p1 p2 ≤ 2325 / 100 := by
  obtain ⟨ha1, hb1⟩ := hp1
  obtain ⟨ha2, hb2⟩ := hp2
  unfold beatPeriod
  constructor
  · rw [le_div_iff_pos (by grind)]
    have hprod : (1255 / 100 : Rat) * (p1 + 2284 / 100)
        ≤ p2 * (p1 + 2284 / 100) :=
      Rat.mul_le_mul_of_nonneg_right ha2 (by grind)
    grind
  · rw [div_le_iff_pos (by grind)]
    have hprod : p1 * p2 ≤ p1 * (1265 / 100) :=
      Rat.mul_le_mul_of_nonneg_left hb2 (by grind)
    grind

/-- Beat increases as the shorter period grows toward the longer. -/
theorem beat_sensitivity_short {p1 p2 h : Rat} (_h2 : 0 < p2) (hh : 0 ≤ h)
    (hd : p2 + h < p1) :
    beatPeriod p1 p2 ≤ beatPeriod p1 (p2 + h) := by
  unfold beatPeriod
  have h1 : (0:Rat) < p1 - p2 := by grind
  have h2' : (0:Rat) < p1 - (p2 + h) := by grind
  rw [div_le_div_iff_pos h1 h2']
  have e : p1 * (p2 + h) * (p1 - p2)
      = p1 * p2 * (p1 - (p2 + h)) + h * p1 * p1 := by grind
  have hp : 0 ≤ h * p1 * p1 := by
    have hsq := sq_nonneg p1
    have := Rat.mul_nonneg hh hsq
    grind
  grind

/-- MAIN: beat correction, phase rate, and span fence in one timing statement. -/
theorem beat_phase_timing_mesh : beatPeriod period1 period2 = 8757 / 380 ∧
    beatPeriod period1 period2 - 229 / 10 = 11 / 76 ∧
    phaseRateOf period1 period2 = 380 / 8757 ∧
    dataSpan * phaseRateOf period1 period2 < 1 / 4 ∧
    dataSpan < period2 / 2 ∧ dataSpan < period1 / 4 := by
  refine ⟨beat_declared, beat_gap, phaseRate_declared,
  phase_span_lt_quarter, span_lt_half_short, span_lt_quarter_long⟩

/-- MAIN: exact cycle attainment and first-cycle bracketing. -/
theorem phase_cycle_attainment (p : Rat) :
    phaseAfter 8757 p = p + 380 ∧
    (∀ n : Nat, n ≤ 23 → phaseAfter n p < p + 1) ∧
    p + 1 ≤ phaseAfter 24 p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phaseAfter_closed]; grind
  · intro n hn
    rw [phaseAfter_closed]
    have hc : (n : Rat) ≤ 23 := by exact_mod_cast hn
    have hmul : (n : Rat) * (380 / 8757) ≤ 23 * (380 / 8757) :=
      Rat.mul_le_mul_of_nonneg_right hc (by grind)
    grind
  · rw [phaseAfter_closed]; grind

/-- Phase after 23 steps, just under one cycle. -/
theorem phaseAfter_23_value (p : Rat) : phaseAfter 23 p = p + 8740 / 8757 := by
  rw [phaseAfter_closed]; grind

/-- Phase after 24 steps, just over one cycle. -/
theorem phaseAfter_24_value (p : Rat) : phaseAfter 24 p = p + 9120 / 8757 := by
  rw [phaseAfter_closed]; grind

/-- Deviation cap 8.58 percent at any phase. -/
theorem factor_phase_window {s1 s2 : Rat} (h1 : absRat s1 ≤ 1) (h2 : absRat s2 ≤ 1) :
    absRat (deviation amp1 amp2 s1 s2) ≤ 858 / 10000 := by
  have h := deviation_abs_le (a1 := amp1) (a2 := amp2) h1 h2
  have ha1 : absRat amp1 = amp1 := absRat_of_nonneg (by unfold amp1; grind)
  have ha2 : absRat amp2 = amp2 := absRat_of_nonneg (by unfold amp2; grind)
  rw [ha1, ha2] at h
  have hsum := amp_sum
  grind

/-- First frequency-period product brackets 2 pi scale, recorded only. -/
theorem omega_period_product1  : 6 < omega1 * period1 ∧ omega1 * period1 < 7 := by
  unfold omega1 period1; constructor <;> grind

/-- Second frequency-period product brackets 2 pi scale, recorded only. -/
theorem omega_period_product2  : 6 < omega2 * period2 ∧ omega2 * period2 < 7 := by
  unfold omega2 period2; constructor <;> grind

/-- Declared period ratio, exact. -/
theorem period_ratio  : period1 / period2 = 139 / 63 := by
  unfold period1 period2; grind

/-- Beat is over four data spans long. -/
theorem beat_over_span  : 4 < beatPeriod period1 period2 / dataSpan := by
  unfold beatPeriod period1 period2 dataSpan; grind

/-- Quarter cycle bracketed between steps 5 and 6. -/
theorem phase_steps_to_quarter (p : Rat) : phaseAfter 5 p < p + 1 / 4 ∧ p + 1 / 4 ≤ phaseAfter 6 p := by
  constructor <;> rw [phaseAfter_closed] <;> grind

/-- Half cycle bracketed between steps 11 and 12. -/
theorem phase_steps_to_half (p : Rat) : phaseAfter 11 p < p + 1 / 2 ∧ p + 1 / 2 ≤ phaseAfter 12 p := by
  constructor <;> rw [phaseAfter_closed] <;> grind

/-- Coupled evolution phase equals the phase-only evolution. -/
theorem evolve_phase_after (s : State) (n : Nat) :
    (iterState n s).phase = phaseAfter n s.phase := by
  rw [iterState_phase, phaseAfter_closed]
  unfold phaseRateOf period1 period2
  grind


/-! ## Timing comparisons -/

/-- Beat lies between the declared periods at the stated values. -/
theorem beat_between_periods  : period2 < beatPeriod period1 period2 ∧ beatPeriod period1 period2 < period1 := by
  unfold beatPeriod period1 period2; grind

/-- Beat over twenty Gyr. -/
theorem beat_gt_twenty  : 20 < beatPeriod period1 period2 := by
  unfold beatPeriod period1 period2; grind

/-- Beat under twenty-four Gyr. -/
theorem beat_lt_twentyfour  : beatPeriod period1 period2 < 24 := by
  unfold beatPeriod period1 period2; grind

/-- Reciprocal phase rate is the beat. -/
theorem phase_rate_reciprocal  : 1 / phaseRateOf period1 period2 = 8757 / 380 := by
  unfold phaseRateOf period1 period2; grind

/-- Span is under half the short period as a fraction. -/
theorem span_fraction_short  : dataSpan / period2 < 1 / 2 := by
  unfold period2 dataSpan; grind

/-- Span is under a quarter of the long period as a fraction. -/
theorem span_fraction_long  : dataSpan / period1 < 1 / 4 := by
  unfold period1 dataSpan; grind

/-- Total modulation under nine percent. -/
theorem amp_total_percent  : amp1 + amp2 < 9 / 100 := by
  unfold amp1 amp2; grind

/-- Declared period sum. -/
theorem period_sum  : period1 + period2 = 404 / 10 := by
  unfold period1 period2; grind

/-- Declared period product. -/
theorem period_product  : period1 * period2 = 35028 / 100 := by
  unfold period1 period2; grind

/-- Declared frequency sum. -/
theorem omega_sum  : omega1 + omega2 = 7258 / 10000 := by
  unfold omega1 omega2; grind

/-- Phase after a hundred steps. -/
theorem phaseAfter_100 (p : Rat) : phaseAfter 100 p = p + 38000 / 8757 := by
  rw [phaseAfter_closed]; grind

/-- Phase steps compose additively. -/
theorem phaseAfter_add (m n : Nat) (p : Rat) :
    phaseAfter (m + n) p = phaseAfter n (phaseAfter m p) := by
  rw [phaseAfter_closed, phaseAfter_closed, phaseAfter_closed]
  have hc : ((m + n : Nat) : Rat) = (m : Rat) + (n : Rat) := by push_cast; grind
  rw [hc]; grind

