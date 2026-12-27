/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

/-!
# DESI two-frequency oscillation: declared readout and its bounds

Candidate model only. Claims only what is proved here.

The declared readout is `factor a1 a2 s1 s2 = 1 + a1 * s1 + a2 * s2`,
the multiplicative correction to a baseline expansion rate in a
two-frequency oscillation fit to DESI DR2 BAO-derived `H(z)` points.
The amplitudes `amp1 = 381/10000`, `amp2 = 477/10000`, periods
`period1 = 278/10` Gyr, `period2 = 126/10` Gyr, angular frequencies
`omega1 = 2258/10000`, `omega2 = 1/2` rad/Gyr, and phases are FIT
OUTPUTS declared as inputs. They are chosen-fit values, not derived
from bubble dynamics, from a C19 action, or from any dynamics in
this project, and no theorem here presents them as derived. Sine
values enter as abstract rationals `s1, s2` in `[-1, 1]`; no
trigonometry is formalized, so phase conventions of the source fit
are not checked here and must not be read into these theorems.

What is proved is what the declared readout forces regardless of
where the numbers came from: exact modulation caps and their
attainability, positivity, Lipschitz and sensitivity identities,
corner values, nested-model reductions, and the arithmetic of the
declared periods, frequencies, and data span. Later modules prove
beat-period arithmetic and sensitivity, chi-squared ordering,
drift, and penalty thresholds, identifiability and its failures,
and falsification bands. The headline fences are part of the
claim: the fit is six parameters on eight points, the periods move
between datasets, and the stated beat period does not reproduce
from the stated rounded periods (see `Beat`).

Source roles: the DESI Collaboration's DR2 BAO measurements
(DR2 Results II, arXiv:2503.14738, Phys. Rev. D 112, 083515
(2025); DR2 Results I, arXiv:2503.14739) are the data behind
the eight stated `H(z)` points; they are not entered here and
the oscillation fit is not a DESI Collaboration fit. Joseph
Bolle's DESI prediction note, https://doi.org/10.5281/zenodo.24614099,
is a CC BY published PDF cited for background and the stated
fit inputs only; its license is distinct from the Apache-2.0
license of this original Lean source by Joseph Bolle with Kai.
Planck Collaboration 2018, arXiv:1807.06209, supplied the
baseline parameters and sound horizon used upstream in the
stated fit; no Planck value is entered in Lean. The
one-frequency comparator is Velasquez's model (Discover Space,
2026) as refit in the stated analysis. The wider candidate
model is Joseph Bolle, https://doi.org/10.5281/zenodo.24525538;
nothing here derives the declared constants from it. The C19
lattice context for the wider programme is Greg D. Partin's
work; no C19 result is used or restated here.
-/

namespace LeanPool.DesiOscillation

public section

/-- Absolute value on `Rat` (Lean core has no `|·|` for `Rat`). -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

/-- Declared first fit amplitude `A1 = 3.81%`. Chosen-fit input,
not derived. -/
@[expose] def amp1 : Rat := 381 / 10000

/-- Declared second fit amplitude `A2 = 4.77%`. Chosen-fit input,
not derived. -/
@[expose] def amp2 : Rat := 477 / 10000

/-- Declared first fit period `P1 = 27.8` Gyr (DESI-only fit).
Chosen-fit input; other datasets state other values (see `Beat`). -/
@[expose] def period1 : Rat := 278 / 10

/-- Declared second fit period `P2 = 12.6` Gyr (DESI-only fit).
The source fit reports this period at its search bound
`omega2 = 1/2` rad/Gyr. Chosen-fit input, not derived. -/
@[expose] def period2 : Rat := 126 / 10

/-- Declared first angular frequency `0.2258` rad/Gyr, as stated. -/
@[expose] def omega1 : Rat := 2258 / 10000

/-- Declared second angular frequency `0.5000` rad/Gyr, as stated;
the source fit reports it at the search bound. -/
@[expose] def omega2 : Rat := 1 / 2

/-- Declared first phase, 180.0 degrees, as stated. Recorded only;
no trigonometry is formalized, so no theorem uses a phase value. -/
@[expose] def phase1Deg : Rat := 180

/-- Declared second phase, 165.3 degrees, as stated. Recorded only. -/
@[expose] def phase2Deg : Rat := 1653 / 10

/-- Lookback span of the eight stated DESI `H(z)` points,
`10.99 - 5.28 = 5.71` Gyr, from the stated lookback table. -/
@[expose] def dataSpan : Rat := 571 / 100

/-- Two-frequency readout factor: baseline rate times this factor,
with `s1, s2` abstract sine values. -/
@[expose] def factor (a1 a2 s1 s2 : Rat) : Rat :=
  1 + a1 * s1 + a2 * s2

/-- Deviation of the readout from the baseline factor `1`. -/
@[expose] def deviation (a1 a2 s1 s2 : Rat) : Rat :=
  a1 * s1 + a2 * s2

/-- Expansion-rate readout: baseline `h0` scaled by the factor. -/
@[expose] def readoutH (h0 a1 a2 s1 s2 : Rat) : Rat :=
  h0 * factor a1 a2 s1 s2

/-! ## Absolute value and square toolkit -/

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_zero : absRat 0 = 0 := by
  unfold absRat; split <;> grind

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_le_iff {x e : Rat} :
    absRat x ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  unfold absRat; split <;> constructor <;> intro h <;> grind

theorem absRat_lt_iff {x e : Rat} :
    absRat x < e ↔ -e < x ∧ x < e := by
  unfold absRat; split <;> constructor <;> intro h <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> constructor <;> intro h <;> grind

theorem absRat_pos_iff {x : Rat} : 0 < absRat x ↔ x ≠ 0 := by
  have h1 := absRat_nonneg x
  constructor
  · intro h hx; rw [hx] at h; simp [absRat] at h
  · intro hx
    by_cases hz : absRat x = 0
    · exact absurd (absRat_eq_zero_iff.mp hz) hx
    · have := absRat_nonneg x; grind

theorem absRat_mul (x y : Rat) :
    absRat (x * y) = absRat x * absRat y := by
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

theorem absRat_triangle (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  rw [absRat_le_iff]
  have h1 := le_absRat x
  have h2 := le_absRat y
  have h3 := neg_le_absRat x
  have h4 := neg_le_absRat y
  constructor <;> grind

theorem absRat_sub_le (x y : Rat) :
    absRat (x - y) ≤ absRat x + absRat y := by
  have h := absRat_triangle x (-y)
  rw [absRat_neg] at h
  grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2; grind

theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  have hnn := sq_nonneg x
  by_cases hz : x * x = 0
  · exfalso
    rcases Rat.mul_eq_zero.mp hz with h1 | h1 <;> exact h h1
  · grind

theorem sq_sub_le_two_add (x y : Rat) :
    (x - y) * (x - y) ≤ 2 * (x * x) + 2 * (y * y) := by
  have h := sq_nonneg (x + y)
  grind

theorem absRat_sq (x : Rat) : absRat x * absRat x = x * x := by
  unfold absRat; split <;> grind

/-! ## Declared values: exact arithmetic -/

theorem amp1_pos : 0 < amp1 := by simp [amp1]; grind

theorem amp2_pos : 0 < amp2 := by simp [amp2]; grind

theorem amp2_gt_amp1 : amp1 < amp2 := by simp [amp1, amp2]; grind

theorem amp_sum : amp1 + amp2 = 429 / 5000 := by
  simp [amp1, amp2]; grind

theorem amp_diff : amp2 - amp1 = 6 / 625 := by
  simp [amp1, amp2]; grind

theorem amp_ratio : amp2 / amp1 = 159 / 127 := by
  simp [amp1, amp2]; grind

theorem amp_ratio_bounds : 5 / 4 < amp2 / amp1 ∧ amp2 / amp1 < 63 / 50 := by
  rw [amp_ratio]; constructor <;> grind

theorem amp_each_lt_five_pct : amp1 < 5 / 100 ∧ amp2 < 5 / 100 := by
  simp [amp1, amp2]; constructor <;> grind

theorem amp_sum_bounds : 8 / 100 < amp1 + amp2 ∧ amp1 + amp2 < 9 / 100 := by
  rw [amp_sum]; constructor <;> grind

theorem period_pos : 0 < period2 ∧ period2 < period1 := by
  simp [period1, period2]; constructor <;> grind

theorem period_ratio : period1 / period2 = 139 / 63 := by
  simp [period1, period2]; grind

theorem period_ratio_bounds :
    2 < period1 / period2 ∧ period1 / period2 < 9 / 4 := by
  rw [period_ratio]; constructor <;> grind

theorem period_diff : period1 - period2 = 76 / 5 := by
  simp [period1, period2]; grind

theorem omega_diff : omega2 - omega1 = 1371 / 5000 := by
  simp [omega1, omega2]; grind

/-- The stated angular frequencies and stated periods are not exact
reciprocal pairs through one constant: `omega1 * period1` and
`omega2 * period2` differ, so at most one stated pair can satisfy
`omega * period = 2 * pi` exactly. Rounding, not dynamics, is the
available explanation; `Beat` quantifies it against pi bounds. -/
theorem omega_period_products :
    omega1 * period1 = 156931 / 25000 ∧ omega2 * period2 = 63 / 10
      ∧ omega1 * period1 ≠ omega2 * period2 := by
  simp [omega1, omega2, period1, period2]
  refine ⟨by grind, by grind, by grind⟩

theorem dataSpan_eq : dataSpan = 1099 / 100 - 528 / 100 := by
  simp [dataSpan]; grind

/-- The eight-point span is under half the shorter declared period
and under a quarter of the longer one: neither oscillation is
observed over even half a cycle in the stated span. This is the
arithmetic behind the source fit's own degeneracy caution. -/
theorem span_under_half_period :
    dataSpan < period2 / 2 ∧ dataSpan < period1 / 4 := by
  simp [dataSpan, period1, period2]; constructor <;> grind

theorem span_fractions :
    dataSpan / period1 < 21 / 100 ∧ dataSpan / period2 < 23 / 50
      ∧ 1 / 5 < dataSpan / period1 ∧ 9 / 20 < dataSpan / period2 := by
  simp [dataSpan, period1, period2]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-! ## Factor bounds, attainability, and reductions -/

theorem factor_eq (a1 a2 s1 s2 : Rat) :
    factor a1 a2 s1 s2 = 1 + deviation a1 a2 s1 s2 := by
  simp [factor, deviation]; grind

theorem deviation_abs_le {a1 a2 s1 s2 : Rat}
    (hs1 : absRat s1 ≤ 1) (hs2 : absRat s2 ≤ 1) :
    absRat (deviation a1 a2 s1 s2) ≤ absRat a1 + absRat a2 := by
  unfold deviation
  have h1 : absRat (a1 * s1) ≤ absRat a1 := by
    rw [absRat_mul]
    have h := Rat.mul_le_mul_of_nonneg_left hs1 (absRat_nonneg a1)
    grind
  have h2 : absRat (a2 * s2) ≤ absRat a2 := by
    rw [absRat_mul]
    have h := Rat.mul_le_mul_of_nonneg_left hs2 (absRat_nonneg a2)
    grind
  have h3 := absRat_triangle (a1 * s1) (a2 * s2)
  grind

theorem factor_bounds {a1 a2 s1 s2 : Rat}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hs1lo : -1 ≤ s1) (hs1hi : s1 ≤ 1)
    (hs2lo : -1 ≤ s2) (hs2hi : s2 ≤ 1) :
    1 - (a1 + a2) ≤ factor a1 a2 s1 s2
      ∧ factor a1 a2 s1 s2 ≤ 1 + (a1 + a2) := by
  unfold factor
  have h1lo : -a1 ≤ a1 * s1 := by
    have := Rat.mul_le_mul_of_nonneg_left hs1lo ha1; grind
  have h1hi : a1 * s1 ≤ a1 := by
    have := Rat.mul_le_mul_of_nonneg_left hs1hi ha1; grind
  have h2lo : -a2 ≤ a2 * s2 := by
    have := Rat.mul_le_mul_of_nonneg_left hs2lo ha2; grind
  have h2hi : a2 * s2 ≤ a2 := by
    have := Rat.mul_le_mul_of_nonneg_left hs2hi ha2; grind
  constructor <;> grind

/-- Declared amplitudes cap total modulation at `429/5000 = 8.58%`:
the factor lies in `[0.9142, 1.0858]` for every sine pair. -/
theorem declared_factor_bounds {s1 s2 : Rat}
    (hs1lo : -1 ≤ s1) (hs1hi : s1 ≤ 1)
    (hs2lo : -1 ≤ s2) (hs2hi : s2 ≤ 1) :
    9142 / 10000 ≤ factor amp1 amp2 s1 s2
      ∧ factor amp1 amp2 s1 s2 ≤ 10858 / 10000 := by
  have h := factor_bounds (a1 := amp1) (a2 := amp2)
    (by simp [amp1]; grind) (by simp [amp2]; grind)
    hs1lo hs1hi hs2lo hs2hi
  simp [amp1, amp2] at h ⊢
  constructor <;> grind

theorem declared_factor_pos {s1 s2 : Rat}
    (hs1lo : -1 ≤ s1) (hs1hi : s1 ≤ 1)
    (hs2lo : -1 ≤ s2) (hs2hi : s2 ≤ 1) :
    0 < factor amp1 amp2 s1 s2 := by
  have h := declared_factor_bounds hs1lo hs1hi hs2lo hs2hi
  grind

/-- Positivity is not special to the declared values: any amplitudes
with `|a1| + |a2| < 1` keep the factor positive on the whole sine
box, and the threshold is sharp at a corner (next theorem). -/
theorem factor_pos_of_amp_sum_lt_one {a1 a2 s1 s2 : Rat}
    (hsum : absRat a1 + absRat a2 < 1)
    (hs1 : absRat s1 ≤ 1) (hs2 : absRat s2 ≤ 1) :
    0 < factor a1 a2 s1 s2 := by
  have h := deviation_abs_le (a1 := a1) (a2 := a2) hs1 hs2
  have h2 := absRat_le_iff.mp h
  unfold factor
  unfold deviation at h2
  grind

theorem factor_corner_top (a1 a2 : Rat) :
    factor a1 a2 1 1 = 1 + a1 + a2 := by simp [factor]

theorem factor_corner_bottom (a1 a2 : Rat) :
    factor a1 a2 (-1) (-1) = 1 - a1 - a2 := by unfold factor; grind

/-- Both declared bounds are attained, at the aligned corners, so
the `8.58%` cap cannot be tightened without extra phase input. -/
theorem declared_bounds_attained :
    factor amp1 amp2 1 1 = 10858 / 10000
      ∧ factor amp1 amp2 (-1) (-1) = 9142 / 10000 := by
  simp [factor, amp1, amp2]; constructor <;> grind

theorem declared_corners_mixed :
    factor amp1 amp2 1 (-1) = 9904 / 10000
      ∧ factor amp1 amp2 (-1) 1 = 10096 / 10000
      ∧ factor amp1 amp2 1 (-1) < 1
      ∧ 1 < factor amp1 amp2 (-1) 1 := by
  simp [factor, amp1, amp2]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem factor_zero_amplitudes (s1 s2 : Rat) :
    factor 0 0 s1 s2 = 1 := by simp [factor]; grind

theorem factor_one_frequency (a1 s1 s2 : Rat) :
    factor a1 0 s1 s2 = 1 + a1 * s1 := by simp [factor]; grind

theorem factor_zero_sines (a1 a2 : Rat) :
    factor a1 a2 0 0 = 1 := by simp [factor]; grind

/-- Nested models: every one-frequency factor value is a
two-frequency value (second amplitude zero), and the baseline
value `1` is both. Nesting is why the two-frequency chi-squared
can never exceed the one-frequency optimum on the same data; the
gain must be judged against the extra parameters (see
`ChiSquared`), not against zero. -/
theorem nested_factor_values (a1 s1 : Rat) :
    (∃ a2 s2, factor a1 a2 s1 s2 = 1 + a1 * s1)
      ∧ (∃ b1 b2 t1 t2, factor b1 b2 t1 t2 = 1) := by
  constructor
  · exact ⟨0, 0, factor_one_frequency a1 s1 0⟩
  · exact ⟨0, 0, 0, 0, factor_zero_amplitudes 0 0⟩

theorem deviation_zero_iff {a1 a2 s1 s2 : Rat} :
    deviation a1 a2 s1 s2 = 0 ↔ a1 * s1 = -(a2 * s2) := by
  unfold deviation; constructor <;> intro h <;> grind

/-! ## Sensitivity: exact differences and Lipschitz bounds -/

theorem factor_diff_sines (a1 a2 s1 s2 t1 t2 : Rat) :
    factor a1 a2 s1 s2 - factor a1 a2 t1 t2
      = a1 * (s1 - t1) + a2 * (s2 - t2) := by
  simp [factor]; grind

theorem factor_lipschitz_sines (a1 a2 s1 s2 t1 t2 : Rat) :
    absRat (factor a1 a2 s1 s2 - factor a1 a2 t1 t2)
      ≤ absRat a1 * absRat (s1 - t1)
        + absRat a2 * absRat (s2 - t2) := by
  rw [factor_diff_sines]
  have h := absRat_triangle (a1 * (s1 - t1)) (a2 * (s2 - t2))
  rwa [absRat_mul, absRat_mul] at h

theorem factor_diff_amps (a1 a2 b1 b2 s1 s2 : Rat) :
    factor a1 a2 s1 s2 - factor b1 b2 s1 s2
      = (a1 - b1) * s1 + (a2 - b2) * s2 := by
  simp [factor]; grind

theorem factor_lipschitz_amps {a1 a2 b1 b2 s1 s2 : Rat}
    (hs1 : absRat s1 ≤ 1) (hs2 : absRat s2 ≤ 1) :
    absRat (factor a1 a2 s1 s2 - factor b1 b2 s1 s2)
      ≤ absRat (a1 - b1) + absRat (a2 - b2) := by
  rw [factor_diff_amps]
  have h1 : absRat ((a1 - b1) * s1) ≤ absRat (a1 - b1) := by
    rw [absRat_mul]
    have h := Rat.mul_le_mul_of_nonneg_left hs1
      (absRat_nonneg (a1 - b1))
    grind
  have h2 : absRat ((a2 - b2) * s2) ≤ absRat (a2 - b2) := by
    rw [absRat_mul]
    have h := Rat.mul_le_mul_of_nonneg_left hs2
      (absRat_nonneg (a2 - b2))
    grind
  have h3 := absRat_triangle ((a1 - b1) * s1) ((a2 - b2) * s2)
  grind

/-- Exact amplitude sensitivity: shifting `a1` by `d` moves the
factor by exactly `d * s1`, never more than `|d|` on the sine box,
and exactly `d` at `s1 = 1`. Amplitude precision and factor
precision are the same budget at aligned phase. -/
theorem factor_amp_shift (a1 a2 d s1 s2 : Rat) :
    factor (a1 + d) a2 s1 s2 - factor a1 a2 s1 s2 = d * s1 := by
  simp [factor]; grind

theorem factor_amp_shift_bound {a1 a2 d s1 s2 : Rat}
    (hs1 : absRat s1 ≤ 1) :
    absRat (factor (a1 + d) a2 s1 s2 - factor a1 a2 s1 s2)
      ≤ absRat d := by
  rw [factor_amp_shift, absRat_mul]
  have h := Rat.mul_le_mul_of_nonneg_left hs1 (absRat_nonneg d)
  grind

theorem factor_mono_sine1 {a1 a2 s1 t1 s2 : Rat}
    (ha : 0 < a1) (h : s1 < t1) :
    factor a1 a2 s1 s2 < factor a1 a2 t1 s2 := by
  unfold factor
  have := Rat.mul_lt_mul_of_pos_left h ha
  grind

theorem factor_mono_sine1_iff {a1 a2 s1 t1 s2 : Rat} (ha : 0 < a1) :
    factor a1 a2 s1 s2 ≤ factor a1 a2 t1 s2 ↔ s1 ≤ t1 := by
  unfold factor
  constructor
  · intro h
    by_cases hc : s1 ≤ t1
    · exact hc
    · exfalso
      have hlt : t1 < s1 := by grind
      have := Rat.mul_lt_mul_of_pos_left hlt ha
      grind
  · intro h
    have := Rat.mul_le_mul_of_nonneg_left h (by grind : (0:Rat) ≤ a1)
    grind

theorem factor_mono_amp1 {a1 b1 a2 s1 s2 : Rat}
    (hs : 0 < s1) (h : a1 < b1) :
    factor a1 a2 s1 s2 < factor b1 a2 s1 s2 := by
  unfold factor
  have := Rat.mul_lt_mul_of_pos_right h hs
  grind

/-- Sign flip symmetry: negating both amplitudes and both sine
values leaves the readout unchanged. Sign conventions for phase
and amplitude are not separately observable in the factor. -/
theorem factor_sign_flip (a1 a2 s1 s2 : Rat) :
    factor (-a1) (-a2) (-s1) (-s2) = factor a1 a2 s1 s2 := by
  simp [factor]; grind

theorem factor_swap (a1 a2 s : Rat) :
    factor a1 a2 s s = factor a2 a1 s s := by simp [factor]; grind

/-! ## Expansion-rate readout -/

theorem readoutH_bounds {h0 s1 s2 : Rat} (hh : 0 < h0)
    (hs1lo : -1 ≤ s1) (hs1hi : s1 ≤ 1)
    (hs2lo : -1 ≤ s2) (hs2hi : s2 ≤ 1) :
    h0 * (9142 / 10000) ≤ readoutH h0 amp1 amp2 s1 s2
      ∧ readoutH h0 amp1 amp2 s1 s2 ≤ h0 * (10858 / 10000) := by
  have h := declared_factor_bounds hs1lo hs1hi hs2lo hs2hi
  unfold readoutH
  constructor
  · have := Rat.mul_le_mul_of_nonneg_left h.1 (by grind : (0:Rat) ≤ h0)
    grind
  · have := Rat.mul_le_mul_of_nonneg_left h.2 (by grind : (0:Rat) ≤ h0)
    grind

theorem readoutH_pos {h0 s1 s2 : Rat} (hh : 0 < h0)
    (hs1lo : -1 ≤ s1) (hs1hi : s1 ≤ 1)
    (hs2lo : -1 ≤ s2) (hs2hi : s2 ≤ 1) :
    0 < readoutH h0 amp1 amp2 s1 s2 := by
  unfold readoutH
  exact Rat.mul_pos hh (declared_factor_pos hs1lo hs1hi hs2lo hs2hi)

theorem readoutH_relative_deviation {h0 s1 s2 : Rat} (hh : h0 ≠ 0)
    (hs1 : absRat s1 ≤ 1) (hs2 : absRat s2 ≤ 1) :
    absRat (readoutH h0 amp1 amp2 s1 s2 - h0) / absRat h0
      ≤ 429 / 5000 := by
  have hdev : absRat (deviation amp1 amp2 s1 s2) ≤ 429 / 5000 := by
    have h := deviation_abs_le (a1 := amp1) (a2 := amp2) hs1 hs2
    simp [amp1, amp2, absRat] at h ⊢
    grind
  have heq : readoutH h0 amp1 amp2 s1 s2 - h0
      = h0 * deviation amp1 amp2 s1 s2 := by
    simp [readoutH, factor, deviation]; grind
  rw [heq, absRat_mul]
  have hpos : 0 < absRat h0 := absRat_pos_iff.mpr hh
  have hne : absRat h0 ≠ 0 := by grind
  have heq2 : absRat h0 * absRat (deviation amp1 amp2 s1 s2)
      / absRat h0 = absRat (deviation amp1 amp2 s1 s2) := by grind
  rw [heq2]; exact hdev

end

end LeanPool.DesiOscillation
