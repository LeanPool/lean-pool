/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

/-!
# DesiSigmaDensity: declared DESI timing, candidate sigma width,
# and density sector inputs

Candidate model only. Claims only what is proved here.

This project meshes three declared inputs into one specified
discrete evolution (see `Evolution`): DESI two-frequency timing
(periods `278/10` and `126/10` Gyr, amplitudes `381/10000` and
`477/10000`, eight-point lookback span `571/100` Gyr), a candidate
interface width (`719/1000`, with scaled sigma candidates
`4798/1000` and `1557/1000` in units of `10^-12`), and a normalized
density sector (critical density `1`, tangent ratio `12/361`,
sector shares `511/1000` and the small second sector). Every one
of these numbers is a DECLARED input. The DESI values are stated
fit outputs, not derived here and not a DESI Collaboration fit.
Sigma is a candidate only: no theorem in this project derives
sigma, and `sigma_not_derived_fence` proves the specified
dynamics are satisfied by distinct positive sigma values alike,
so the dynamics alone do not pick sigma. The width target is
likewise declared, not derived from bubble dynamics.

What is proved is what the specified evolution forces: exact
phase and beat timing, contraction and closed-form error decay,
invariant intervals with attained one-step bounds, finite-time
non-attainment of the width target and of the critical density
from either side, sector preservation, falsification bands, and
the fences collected in the capstone. Sine values are abstract
rationals in `[-1, 1]`; no trigonometry, DESI data, likelihood,
or covariance is entered, and no fit is recomputed.

Source roles and licenses, kept distinct. Joseph Bolle, main
paper, https://doi.org/10.5281/zenodo.24525538, is a CC BY
published paper cited for background only: the wider candidate
model. It is not the licensed Lean source and is not formalized
as a whole. The DESI Collaboration's DR2 BAO measurements
(DR2 Results II, arXiv:2503.14738, Phys. Rev. D 112, 083515
(2025); DR2 Results I, arXiv:2503.14739) are the data behind
the stated timing inputs; no data are entered. C19 lattice
context for the wider programme is Greg D. Partin's work,
released under the MIT license; that license is distinct from
both the CC BY paper and this Apache-2.0 Lean source, and no
C19 code or result is copied or restated here: the tangent
ratio and sector shares enter only as declared rational inputs.
Planck Collaboration 2018 results VI (Astron. Astrophys. 641, A6
(2020), arXiv:1807.06209) supplied the fixed baseline cosmology
against which the stated DESI timing inputs were obtained
upstream; no Planck value is entered here and normalized critical
density `1` is not a Planck value. Provenance is a mix: Joseph
Bolle directed, designed, and reviewed the model; Kai (AI
assistant) carried out the Lean formalization, audit, and
LeanPool port. Original Lean, Apache-2.0.
-/

namespace LeanPool.DesiSigmaDensity

public section

/-- Absolute value on `Rat` (Lean core has no `|·|` for `Rat`). -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

/-- Declared first DESI fit amplitude `3.81%`. Chosen-fit input, not derived. -/
@[expose] def amp1 : Rat := 381 / 10000

/-- Declared second DESI fit amplitude `4.77%`. Chosen-fit input, not derived. -/
@[expose] def amp2 : Rat := 477 / 10000

/-- Declared first DESI fit period `27.8` Gyr. Chosen-fit input, not derived. -/
@[expose] def period1 : Rat := 278 / 10

/-- Declared second DESI fit period `12.6` Gyr. Chosen-fit input, not derived. -/
@[expose] def period2 : Rat := 126 / 10

/-- Declared first angular frequency, as stated. Recorded input. -/
@[expose] def omega1 : Rat := 2258 / 10000

/-- Declared second angular frequency, as stated at its search bound. -/
@[expose] def omega2 : Rat := 1 / 2

/-- Lookback span of the eight stated DESI points, `5.71` Gyr. -/
@[expose] def dataSpan : Rat := 571 / 100

/-- Candidate sigma `4.798 * 10^-12` in scaled units. Candidate only, NOT derived. -/
@[expose] def sigmaCandScaled : Rat := 4798 / 1000

/-- Tangent-route sigma `1.557 * 10^-12` in scaled units. Declared input, not derived here. -/
@[expose] def sigmaTangentScaled : Rat := 1557 / 1000

/-- Candidate interface width `0.719`. Declared input, not derived. -/
@[expose] def widthCand : Rat := 719 / 1000

/-- Declared sector tangent ratio. Input only; no C19 result is restated. -/
@[expose] def tangentRatio : Rat := 12 / 361

/-- Normalized critical density separating the density sectors. -/
@[expose] def criticalDensity : Rat := 1

/-- Specified width relaxation rate per evolution step. -/
@[expose] def relaxWidth : Rat := 1 / 4

/-- Specified density relaxation rate per evolution step. -/
@[expose] def relaxDensity : Rat := 1 / 8

/-- Two-frequency DESI readout factor, abstract sine values `s1, s2`. -/
@[expose] def factor (a1 a2 s1 s2 : Rat) : Rat := 1 + a1 * s1 + a2 * s2

/-- Deviation of the readout factor from the baseline `1`. -/
@[expose] def deviation (a1 a2 s1 s2 : Rat) : Rat := a1 * s1 + a2 * s2

/-- Beat period of two periods `p1 > p2`. -/
@[expose] def beatPeriod (p1 p2 : Rat) : Rat := p1 * p2 / (p1 - p2)

/-- Relative phase rate, cycles per Gyr, of the two declared periods. -/
@[expose] def phaseRateOf (p1 p2 : Rat) : Rat := 1 / p2 - 1 / p1

/-- Density-dependent width target of the specified evolution. Declared coupling, candidate width. -/
@[expose] def targetWidth (d : Rat) : Rat := widthCand * (1 + tangentRatio * d)

/-- First density-sector share of a normalized density `x`. Declared input. -/
@[expose] def sectorShareA (x : Rat) : Rat := (511 / 1000) * x

/-- Second density-sector share. Declared input. -/
@[expose] def sectorShareB (x : Rat) : Rat := (1 / 10000000) * (1 + x / 20)

/-- Membership in a closed rational interval. -/
@[expose] def InInterval (lo hi x : Rat) : Prop := lo ≤ x ∧ x ≤ hi

/-- Rational power by recursion, avoiding Mathlib. -/
@[expose] def powRat (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * powRat r n

/-- Zeroth power. -/
theorem powRat_zero (r : Rat) : powRat r 0 = 1 := by
  simp [powRat]

/-- Successor power. -/
theorem powRat_succ (r : Rat) (n : Nat) : powRat r (n + 1) = r * powRat r n := by
  simp [powRat]

/-- First power. -/
theorem powRat_one (r : Rat) : powRat r 1 = r := by
  simp [powRat]

/-- Second power. -/
theorem powRat_two (r : Rat) : powRat r 2 = r * r := by
  simp [powRat]

/-- Positive powers stay positive. -/
theorem powRat_pos {r : Rat} (h : 0 < r) (n : Nat) : 0 < powRat r n := by
  induction n with
  | zero => simp [powRat]; grind
  | succ n ih => rw [powRat_succ]; exact Rat.mul_pos h ih

/-- Nonnegative powers stay nonnegative. -/
theorem powRat_nonneg {r : Rat} (h : 0 ≤ r) (n : Nat) : 0 ≤ powRat r n := by
  induction n with
  | zero => simp [powRat]; grind
  | succ n ih => rw [powRat_succ]; exact Rat.mul_nonneg h ih

/-- Nonzero powers never vanish: no finite-time extinction. -/
theorem powRat_ne_zero {r : Rat} (h : r ≠ 0) (n : Nat) : powRat r n ≠ 0 := by
  induction n with
  | zero => simp [powRat]
  | succ n ih =>
    rw [powRat_succ]
    intro hc
    cases Rat.mul_eq_zero.mp hc with
    | inl h1 => exact h h1
    | inr h1 => exact ih h1

/-- Contraction powers are at most one. -/
theorem powRat_le_one {r : Rat} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : Nat) : powRat r n ≤ 1 := by
  induction n with
  | zero => simp [powRat]
  | succ n ih =>
    rw [powRat_succ]
    have hp := powRat_nonneg h0 n
    have := Rat.mul_le_mul_of_nonneg_left ih h0
    grind

/-- After one step a strict contraction power is below one. -/
theorem powRat_lt_one_succ {r : Rat} (h0 : 0 < r) (h1 : r < 1) (n : Nat) : powRat r (n + 1) < 1 := by
  rw [powRat_succ]
  have hp := powRat_pos h0 n
  have hle := powRat_le_one (r := r) (by grind) (by grind) n
  have hlt : r * powRat r n < 1 * powRat r n := Rat.mul_lt_mul_of_pos_right h1 hp
  grind

/-- Powers add over exponents. -/
theorem powRat_add (r : Rat) (m n : Nat) : powRat r (m + n) = powRat r m * powRat r n := by
  induction m with
  | zero => simp [powRat]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e, powRat_succ, powRat_succ, ih]; grind

/-- Powers are monotone in a nonnegative base. -/
theorem powRat_mono_base {r s : Rat} (h0 : 0 ≤ r) (h : r ≤ s) (n : Nat) : powRat r n ≤ powRat s n := by
  induction n with
  | zero => simp [powRat]
  | succ n ih =>
    rw [powRat_succ, powRat_succ]
    have hp := powRat_nonneg h0 n
    have hq := powRat_nonneg (by grind : (0:Rat) ≤ s) n
    have h1 := Rat.mul_le_mul_of_nonneg_left ih h0
    have h2 := Rat.mul_le_mul_of_nonneg_right h hq
    grind

/-- Width contraction factor powers are positive. -/
theorem powRat_three_quarters_pos (n : Nat) : 0 < powRat (3 / 4) n := by
  exact powRat_pos (by grind) n

/-- Density contraction factor powers are positive. -/
theorem powRat_seven_eighths_pos (n : Nat) : 0 < powRat (7 / 8) n := by
  exact powRat_pos (by grind) n

/-- Width contraction powers are at most one. -/
theorem powRat_three_quarters_le_one (n : Nat) : powRat (3 / 4) n ≤ 1 := by
  exact powRat_le_one (by grind) (by grind) n

/-- Density contraction powers are at most one. -/
theorem powRat_seven_eighths_le_one (n : Nat) : powRat (7 / 8) n ≤ 1 := by
  exact powRat_le_one (by grind) (by grind) n

/-- Width error factor never vanishes in finite time. -/
theorem powRat_three_quarters_ne (n : Nat) : powRat (3 / 4) n ≠ 0 := by
  exact powRat_ne_zero (by grind) n

/-- Density error factor never vanishes in finite time. -/
theorem powRat_seven_eighths_ne (n : Nat) : powRat (7 / 8) n ≠ 0 := by
  exact powRat_ne_zero (by grind) n

/-- Abs of a nonnegative. -/
theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

/-- Abs of a negative. -/
theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

/-- Abs is nonnegative. -/
theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

/-- Abs of zero. -/
theorem absRat_zero : absRat 0 = 0 := by
  unfold absRat; split <;> grind

/-- Abs is even. -/
theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

/-- A number is below its abs. -/
theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

/-- Negation is below abs. -/
theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> grind

/-- Abs bound as two-sided bound. -/
theorem absRat_le_iff {x e : Rat} : absRat x ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  unfold absRat; split <;> constructor <;> intro h <;> grind

/-- Strict abs bound as two-sided bound. -/
theorem absRat_lt_iff {x e : Rat} : absRat x < e ↔ -e < x ∧ x < e := by
  unfold absRat; split <;> constructor <;> intro h <;> grind

/-- Abs vanishes only at zero. -/
theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> constructor <;> intro h <;> grind

/-- Abs is positive away from zero. -/
theorem absRat_pos_iff {x : Rat} : 0 < absRat x ↔ x ≠ 0 := by
  constructor
  · intro h hx; rw [hx] at h; simp [absRat] at h
  · intro hx
    by_cases hz : absRat x = 0
    · exact absurd (absRat_eq_zero_iff.mp hz) hx
    · have := absRat_nonneg x; grind

/-- Abs is multiplicative. -/
theorem absRat_mul (x y : Rat) : absRat (x * y) = absRat x * absRat y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [absRat]
  by_cases hy0 : y = 0
  · subst hy0; simp [absRat]
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [absRat_of_nonneg hx, absRat_of_nonneg hy,
        absRat_of_nonneg (Rat.mul_nonneg hx hy)]
    · have hxy : ¬ 0 ≤ x * y := by
        intro h
        have hpos := Rat.mul_pos (show (0:Rat) < x by grind)
          (show (0:Rat) < -y by grind)
        grind
      rw [absRat_of_nonneg hx, absRat_of_neg hy, absRat_of_neg hxy]
      grind
  · by_cases hy : 0 ≤ y
    · have hxy : ¬ 0 ≤ x * y := by
        intro h
        have hpos := Rat.mul_pos (show (0:Rat) < -x by grind)
          (show (0:Rat) < y by grind)
        grind
      rw [absRat_of_neg hx, absRat_of_nonneg hy, absRat_of_neg hxy]
      grind
    · have hxy : 0 ≤ x * y := by
        have h := Rat.mul_nonneg (show (0:Rat) ≤ -x by grind)
          (show (0:Rat) ≤ -y by grind)
        grind
      rw [absRat_of_neg hx, absRat_of_neg hy, absRat_of_nonneg hxy]
      grind

/-- Triangle inequality. -/
theorem absRat_triangle (x y : Rat) : absRat (x + y) ≤ absRat x + absRat y := by
  rw [absRat_le_iff]
  have h1 := le_absRat x
  have h2 := le_absRat y
  have h3 := neg_le_absRat x
  have h4 := neg_le_absRat y
  constructor <;> grind

/-- Abs of a difference. -/
theorem absRat_sub_le (x y : Rat) : absRat (x - y) ≤ absRat x + absRat y := by
  have h := absRat_triangle x (-y)
  rw [absRat_neg] at h
  grind

/-- Abs difference is symmetric. -/
theorem absRat_sub_comm (x y : Rat) : absRat (x - y) = absRat (y - x) := by
  have h : y - x = -(x - y) := by grind
  rw [h, absRat_neg]

/-- Squares are nonnegative. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2; grind

/-- Square bound gives abs bound. -/
theorem absRat_le_of_sq_le {x e : Rat} (he : 0 ≤ e) (h : x * x ≤ e * e) : absRat x ≤ e := by
  rw [absRat_le_iff]
  by_cases hx : 0 ≤ x
  · constructor
    · grind
    · by_cases hle : x ≤ e
      · exact hle
      · have hlt : e < x := by grind
        have hp : 0 < (x - e) * (x + e) := Rat.mul_pos (by grind) (by grind)
        grind
  · constructor
    · by_cases hle : -e ≤ x
      · exact hle
      · have hlt : e < -x := by grind
        have hp : 0 < (-x - e) * (-x + e) := Rat.mul_pos (by grind) (by grind)
        grind
    · grind

/-- Abs bounds compose. -/
theorem absRat_mono {x y : Rat} (h : absRat x ≤ absRat y) (e : Rat) (he : absRat y ≤ e) : absRat x ≤ e := by
  grind

/-- Declared-constant arithmetic, exact. -/
theorem amp1_pos : 0 < amp1 := by
  unfold amp1; grind

/-- Declared-constant arithmetic, exact. -/
theorem amp2_pos : 0 < amp2 := by
  unfold amp2; grind

/-- Declared-constant arithmetic, exact. -/
theorem amp1_lt_one : amp1 < 1 := by
  unfold amp1; grind

/-- Declared-constant arithmetic, exact. -/
theorem amp2_lt_one : amp2 < 1 := by
  unfold amp2; grind

/-- Declared-constant arithmetic, exact. -/
theorem amp_sum : amp1 + amp2 = 858 / 10000 := by
  unfold amp1 amp2; grind

/-- Declared-constant arithmetic, exact. -/
theorem amp_sum_lt_one : amp1 + amp2 < 1 := by
  unfold amp1 amp2; grind

/-- Declared-constant arithmetic, exact. -/
theorem amp2_gt_amp1 : amp1 < amp2 := by
  unfold amp1 amp2; grind

/-- Declared-constant arithmetic, exact. -/
theorem period1_pos : 0 < period1 := by
  unfold period1; grind

/-- Declared-constant arithmetic, exact. -/
theorem period2_pos : 0 < period2 := by
  unfold period2; grind

/-- Declared-constant arithmetic, exact. -/
theorem period2_lt_period1 : period2 < period1 := by
  unfold period1 period2; grind

/-- Declared-constant arithmetic, exact. -/
theorem period_gap : period1 - period2 = 152 / 10 := by
  unfold period1 period2; grind

/-- Declared-constant arithmetic, exact. -/
theorem omega1_pos : 0 < omega1 := by
  unfold omega1; grind

/-- Declared-constant arithmetic, exact. -/
theorem omega2_pos : 0 < omega2 := by
  unfold omega2; grind

/-- Declared-constant arithmetic, exact. -/
theorem omega1_lt_omega2 : omega1 < omega2 := by
  unfold omega1 omega2; grind

/-- Declared-constant arithmetic, exact. -/
theorem dataSpan_pos : 0 < dataSpan := by
  unfold dataSpan; grind

/-- Declared-constant arithmetic, exact. -/
theorem dataSpan_lt_period2 : dataSpan < period2 := by
  unfold period2 dataSpan; grind

/-- Declared-constant arithmetic, exact. -/
theorem dataSpan_lt_period1 : dataSpan < period1 := by
  unfold period1 dataSpan; grind

/-- Declared-constant arithmetic, exact. -/
theorem sigmaCand_pos : 0 < sigmaCandScaled := by
  unfold sigmaCandScaled; grind

/-- Declared-constant arithmetic, exact. -/
theorem sigmaTangent_pos : 0 < sigmaTangentScaled := by
  unfold sigmaTangentScaled; grind

/-- Declared-constant arithmetic, exact. -/
theorem sigmaTangent_lt_cand : sigmaTangentScaled < sigmaCandScaled := by
  unfold sigmaCandScaled sigmaTangentScaled; grind

/-- Declared-constant arithmetic, exact. -/
theorem sigma_gap : sigmaCandScaled - sigmaTangentScaled = 3241 / 1000 := by
  unfold sigmaCandScaled sigmaTangentScaled; grind

/-- Declared-constant arithmetic, exact. -/
theorem sigma_ratio_gt_two : 2 * sigmaTangentScaled < sigmaCandScaled := by
  unfold sigmaCandScaled sigmaTangentScaled; grind

/-- Declared-constant arithmetic, exact. -/
theorem sigma_ratio_lt_four : sigmaCandScaled < 4 * sigmaTangentScaled := by
  unfold sigmaCandScaled sigmaTangentScaled; grind

/-- Declared-constant arithmetic, exact. -/
theorem widthCand_pos : 0 < widthCand := by
  unfold widthCand; grind

/-- Declared-constant arithmetic, exact. -/
theorem widthCand_lt_one : widthCand < 1 := by
  unfold widthCand; grind

/-- Declared-constant arithmetic, exact. -/
theorem tangentRatio_pos : 0 < tangentRatio := by
  unfold tangentRatio; grind

/-- Declared-constant arithmetic, exact. -/
theorem tangentRatio_lt_one : tangentRatio < 1 := by
  unfold tangentRatio; grind

/-- Declared-constant arithmetic, exact. -/
theorem tangentRatio_lt_tenth : tangentRatio < 1 / 20 := by
  unfold tangentRatio; grind

/-- Declared-constant arithmetic, exact. -/
theorem criticalDensity_pos : 0 < criticalDensity := by
  unfold criticalDensity; grind

/-- Declared-constant arithmetic, exact. -/
theorem relaxWidth_pos : 0 < relaxWidth := by
  unfold relaxWidth; grind

/-- Declared-constant arithmetic, exact. -/
theorem relaxWidth_lt_one : relaxWidth < 1 := by
  unfold relaxWidth; grind

/-- Declared-constant arithmetic, exact. -/
theorem relaxDensity_pos : 0 < relaxDensity := by
  unfold relaxDensity; grind

/-- Declared-constant arithmetic, exact. -/
theorem relaxDensity_lt_one : relaxDensity < 1 := by
  unfold relaxDensity; grind

/-- Declared-constant arithmetic, exact. -/
theorem relaxDensity_lt_width : relaxDensity < relaxWidth := by
  unfold relaxWidth relaxDensity; grind

/-- Declared-constant arithmetic, exact. -/
theorem width_contraction_factor : 1 - relaxWidth = 3 / 4 := by
  unfold relaxWidth; grind

/-- Declared-constant arithmetic, exact. -/
theorem density_contraction_factor : 1 - relaxDensity = 7 / 8 := by
  unfold relaxDensity; grind

/-- Declared-constant arithmetic, exact. -/
theorem beat_declared : beatPeriod period1 period2 = 8757 / 380 := by
  unfold period1 period2 beatPeriod; grind

/-- Declared-constant arithmetic, exact. -/
theorem beat_gt_stated : 229 / 10 < beatPeriod period1 period2 := by
  unfold period1 period2 beatPeriod; grind

/-- Declared-constant arithmetic, exact. -/
theorem beat_gap : beatPeriod period1 period2 - 229 / 10 = 11 / 76 := by
  unfold period1 period2 beatPeriod; grind

/-- Declared-constant arithmetic, exact. -/
theorem phaseRate_declared : phaseRateOf period1 period2 = 380 / 8757 := by
  unfold period1 period2 phaseRateOf; grind

/-- Declared-constant arithmetic, exact. -/
theorem phaseRate_pos : 0 < phaseRateOf period1 period2 := by
  unfold period1 period2 phaseRateOf; grind

/-- Declared-constant arithmetic, exact. -/
theorem phaseRate_lt_tenth : phaseRateOf period1 period2 < 1 / 20 := by
  unfold period1 period2 phaseRateOf; grind

/-- Declared-constant arithmetic, exact. -/
theorem targetWidth_zero : targetWidth 0 = 719 / 1000 := by
  unfold targetWidth widthCand tangentRatio; grind

/-- Declared-constant arithmetic, exact. -/
theorem targetWidth_critical : targetWidth criticalDensity = 719 / 1000 * (373 / 361) := by
  unfold criticalDensity targetWidth widthCand tangentRatio; grind

/-- Declared-constant arithmetic, exact. -/
theorem sectorShareA_one : sectorShareA 1 = 511 / 1000 := by
  unfold sectorShareA; grind

/-- Declared-constant arithmetic, exact. -/
theorem sectorShareB_one : sectorShareB 1 = 21 / 200000000 := by
  unfold sectorShareB; grind

/-- Factor is baseline plus deviation. -/
theorem factor_eq (a1 a2 s1 s2 : Rat) : factor a1 a2 s1 s2 = 1 + deviation a1 a2 s1 s2 := by
  grind [factor, deviation]

/-- Deviation cap from sine caps. -/
theorem deviation_abs_le {a1 a2 s1 s2 : Rat} (h1 : absRat s1 ≤ 1) (h2 : absRat s2 ≤ 1) :
    absRat (deviation a1 a2 s1 s2) ≤ absRat a1 + absRat a2 := by
  have t := absRat_triangle (a1 * s1) (a2 * s2)
  rw [absRat_mul, absRat_mul] at t
  have u1 : absRat a1 * absRat s1 ≤ absRat a1 :=
    by have := Rat.mul_le_mul_of_nonneg_left h1 (absRat_nonneg a1); grind
  have u2 : absRat a2 * absRat s2 ≤ absRat a2 :=
    by have := Rat.mul_le_mul_of_nonneg_left h2 (absRat_nonneg a2); grind
  grind [deviation]

/-- General factor bounds. -/
theorem factor_bounds_general {a1 a2 s1 s2 : Rat} (h1 : absRat s1 ≤ 1) (h2 : absRat s2 ≤ 1) :
    1 - (absRat a1 + absRat a2) ≤ factor a1 a2 s1 s2 ∧
    factor a1 a2 s1 s2 ≤ 1 + (absRat a1 + absRat a2) := by
  have h := deviation_abs_le (a1 := a1) (a2 := a2) h1 h2
  rw [absRat_le_iff] at h
  grind [factor, deviation]

/-- Upper corner value. -/
theorem factor_corner_hi : factor amp1 amp2 1 1 = 10858 / 10000 := by
  grind [factor, amp1, amp2]

/-- Lower corner value. -/
theorem factor_corner_lo : factor amp1 amp2 (-1) (-1) = 9142 / 10000 := by
  grind [factor, amp1, amp2]

/-- Center value. -/
theorem factor_center : factor amp1 amp2 0 0 = 1 := by
  grind [factor]

/-- Factor monotone in first sine value. -/
theorem factor_mono_s1 {s t : Rat} (h : s ≤ t) : factor amp1 amp2 s 0 ≤ factor amp1 amp2 t 0 := by
  have := Rat.mul_le_mul_of_nonneg_left h (show (0:Rat) ≤ amp1 by grind [amp1])
  grind [factor]

/-- Factor monotone in second sine value. -/
theorem factor_mono_s2 {s t : Rat} (h : s ≤ t) : factor amp1 amp2 0 s ≤ factor amp1 amp2 0 t := by
  have := Rat.mul_le_mul_of_nonneg_left h (show (0:Rat) ≤ amp2 by grind [amp2])
  grind [factor]

/-- Factor is Lipschitz in the sine values. -/
theorem factor_lipschitz (s1 s2 t1 t2 : Rat) :
    absRat (factor amp1 amp2 s1 s2 - factor amp1 amp2 t1 t2) ≤
      amp1 * absRat (s1 - t1) + amp2 * absRat (s2 - t2) := by
  have e : factor amp1 amp2 s1 s2 - factor amp1 amp2 t1 t2
      = amp1 * (s1 - t1) + amp2 * (s2 - t2) := by grind [factor]
  rw [e]
  have t := absRat_triangle (amp1 * (s1 - t1)) (amp2 * (s2 - t2))
  rw [absRat_mul, absRat_mul,
    absRat_of_nonneg (show (0:Rat) ≤ amp1 by grind [amp1]),
    absRat_of_nonneg (show (0:Rat) ≤ amp2 by grind [amp2])] at t
  exact t

/-- MAIN: declared factor bounds, both ends attained. -/
theorem declared_factor_bounds_attained {s1 s2 : Rat} (hs1 : absRat s1 ≤ 1) (hs2 : absRat s2 ≤ 1) :
    9142 / 10000 ≤ factor amp1 amp2 s1 s2 ∧
    factor amp1 amp2 s1 s2 ≤ 10858 / 10000 ∧
    factor amp1 amp2 1 1 = 10858 / 10000 ∧
    factor amp1 amp2 (-1) (-1) = 9142 / 10000 := by
  have h := factor_bounds_general (a1 := amp1) (a2 := amp2) hs1 hs2
  have ha1 : absRat amp1 = amp1 :=
    absRat_of_nonneg (by grind [amp1])
  have ha2 : absRat amp2 = amp2 :=
    absRat_of_nonneg (by grind [amp2])
  rw [ha1, ha2] at h
  refine ⟨?_, ?_, factor_corner_hi, factor_corner_lo⟩ <;>
    grind [amp1, amp2]

/-- Point interval. -/
theorem InInterval_refl {x : Rat} : InInterval x x x := by
  constructor <;> grind [InInterval]

/-- Intervals widen. -/
theorem InInterval_mono {a b c d x : Rat} (h : InInterval b c x) (ha : a ≤ b) (hd : c ≤ d) : InInterval a d x := by
  grind [InInterval]

/-- Midpoint lies in its interval. -/
theorem InInterval_mid {lo hi : Rat} (h : lo ≤ hi) : InInterval lo hi ((lo + hi) / 2) := by
  constructor <;> grind [InInterval]

/-- Intervals are convex: relaxation steps stay inside. -/
theorem InInterval_convex {lo hi x y t : Rat} (hx : InInterval lo hi x) (hy : InInterval lo hi y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : InInterval lo hi ((1 - t) * x + t * y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  constructor
  · have a := Rat.mul_le_mul_of_nonneg_left hx1 (show (0:Rat) ≤ 1 - t by grind)
    have b := Rat.mul_le_mul_of_nonneg_left hy1 ht0
    grind [InInterval]
  · have a := Rat.mul_le_mul_of_nonneg_left hx2 (show (0:Rat) ≤ 1 - t by grind)
    have b := Rat.mul_le_mul_of_nonneg_left hy2 ht0
    grind [InInterval]

/-- Interval width nonnegative. -/
theorem interval_width_nonneg {lo hi : Rat} (h : lo ≤ hi) : 0 ≤ hi - lo := by
  grind

/-- A band containing two points is at least their separation wide. -/
theorem band_width_ge {lo hi x y : Rat} (hx : InInterval lo hi x) (hy : InInterval lo hi y) :
    absRat (x - y) ≤ hi - lo := by
  rw [absRat_le_iff]; obtain ⟨a, b⟩ := hx; obtain ⟨c, d⟩ := hy; constructor <;> grind

