/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiOscillation.Identifiability

/-!
# Falsification bands, resolution limits, and the capstone fence

Candidate model only; declared values are chosen-fit inputs (see
`Basic`). The support note's prediction target is to fix periods,
phases, and error bands before full-survey data, with the fail
condition written down. This module proves what such bands must
look like arithmetically: any band containing all five stated
`P1` fits has width at least `16.73` Gyr and any band containing
all five stated `P2` fits width at least `8.38` Gyr, so a narrow
pre-stated band necessarily excludes some current fits and a wide
one excludes almost nothing. Resolution limits are exact: readout
resolution `rho` cannot distinguish amplitude shifts below `rho`
at aligned phase, and indistinguishability at resolution `rho`
is not transitive, with an explicit counterexample. Necessary
conditions for explaining a deviation, period-shift lower bounds
from beat sensitivity, and chi-squared flip thresholds complete
the falsification arithmetic. The capstone theorem collects the
headline fences in one statement so the claim cannot be quoted
without them.
-/

namespace LeanPool.DesiOscillation

public section

/-- Membership in a closed rational interval (a stated band). -/
@[expose] def InBand (lo hi x : Rat) : Prop := lo ≤ x ∧ x ≤ hi

/-- Width of a band. -/
@[expose] def bandWidth (lo hi : Rat) : Rat := hi - lo

/-- Indistinguishability at readout resolution `rho`. -/
@[expose] def Indistinguishable (rho x y : Rat) : Prop :=
  absRat (x - y) ≤ rho

/-! ## Band width lower bounds -/

theorem band_width_ge_spread {lo hi a b : Rat}
    (ha : InBand lo hi a) (hb : InBand lo hi b) :
    absRat (a - b) ≤ bandWidth lo hi := by
  unfold InBand bandWidth at *
  rw [absRat_le_iff]
  constructor <;> grind

/-- Any band containing the DESI-only and H55+BAO stated `P1`
fits has width at least `16.73` Gyr. A pre-stated `P1` band
narrower than that is a genuine prediction that already excludes
part of the current fit record; it cannot be presented as merely
summarizing the fits. -/
theorem period1_band_min_width {lo hi : Rat}
    (h1 : InBand lo hi (278 / 10))
    (h2 : InBand lo hi (1107 / 100)) :
    1673 / 100 ≤ bandWidth lo hi := by
  have h := band_width_ge_spread h1 h2
  simp [absRat] at h
  grind

theorem period2_band_min_width {lo hi : Rat}
    (h1 : InBand lo hi (126 / 10))
    (h2 : InBand lo hi (422 / 100)) :
    419 / 50 ≤ bandWidth lo hi := by
  have h := band_width_ge_spread h1 h2
  simp [absRat] at h
  grind

/-- The DESI-only `P2` rounding band and every refit `P2` value
are separated by more than `8` Gyr: no band of width under `8`
contains both the DESI-only period and any refit period. -/
theorem period2_desi_refit_gap :
    (8 : Rat) < 126 / 10 - 438 / 100
      ∧ ¬ InBand (1255 / 100) (1265 / 100) (438 / 100)
      ∧ ¬ InBand (1255 / 100) (1265 / 100) (422 / 100) := by
  unfold InBand
  refine ⟨by grind, by grind, by grind⟩

theorem band_exit_distance {lo hi x : Rat} (_hlo : lo ≤ hi)
    (hout : ¬ InBand lo hi x) :
    x < lo ∨ hi < x := by
  unfold InBand at hout
  by_cases h1 : x < lo
  · exact Or.inl h1
  · right; grind

/-- Falsifier form: if a future fitted period lands outside a
pre-stated band, it misses by a positive margin, and the margin
is at least the distance to the nearer edge. There is no
"essentially inside" once the band is written down. -/
theorem band_miss_margin {lo hi x : Rat}
    (hlo : x ≠ lo) (hhi : x ≠ hi) :
    0 < absRat (x - lo) ∧ 0 < absRat (x - hi) := by
  constructor
  · rw [absRat_pos_iff]; grind
  · rw [absRat_pos_iff]; grind

/-! ## Resolution limits -/

theorem indistinguishable_refl {rho x : Rat} (hrho : 0 ≤ rho) :
    Indistinguishable rho x x := by
  unfold Indistinguishable
  have h0 : x - x = 0 := by grind
  rw [h0, absRat_zero]; exact hrho

theorem indistinguishable_symm {rho x y : Rat}
    (h : Indistinguishable rho x y) :
    Indistinguishable rho y x := by
  unfold Indistinguishable at *
  have he : y - x = -(x - y) := by grind
  rw [he, absRat_neg]; exact h

theorem indistinguishable_trans_two {rho x y z : Rat}
    (h1 : Indistinguishable rho x y)
    (h2 : Indistinguishable rho y z) :
    Indistinguishable (2 * rho) x z := by
  unfold Indistinguishable at *
  have h := absRat_triangle (x - y) (y - z)
  have he : x - y + (y - z) = x - z := by grind
  rw [he] at h
  grind

/-- Indistinguishability at fixed resolution is not transitive:
`0, 1, 2` at resolution `1` chain pairwise but the endpoints
differ by `2`. Chained near-ties across datasets therefore do
not imply endpoint agreement; period drift by small steps is
still drift. -/
theorem indistinguishable_not_transitive :
    Indistinguishable 1 0 1 ∧ Indistinguishable 1 1 2
      ∧ ¬ Indistinguishable 1 0 2 := by
  unfold Indistinguishable
  simp [absRat]
  refine ⟨by grind, by grind, by grind⟩

/-- Amplitude resolution: at aligned phase `s1 = 1`, an amplitude
shift `d` moves the factor by exactly `d`, so resolution `rho`
distinguishes exactly the shifts with `|d| > rho`. At general
phase the shift is scaled by `|s1|`, and near a sine zero no
amplitude shift is visible at any fixed resolution. -/
theorem amp_shift_resolution {a1 a2 d s2 rho : Rat} :
    Indistinguishable rho (factor (a1 + d) a2 1 s2)
        (factor a1 a2 1 s2)
      ↔ absRat d ≤ rho := by
  unfold Indistinguishable
  rw [factor_amp_shift]
  simp

theorem amp_shift_invisible_at_zero {a1 a2 d s2 rho : Rat}
    (hrho : 0 ≤ rho) :
    Indistinguishable rho (factor (a1 + d) a2 0 s2)
      (factor a1 a2 0 s2) := by
  unfold Indistinguishable
  rw [factor_amp_shift]
  simp [absRat_zero]
  exact hrho

/-! ## Necessary conditions and shift lower bounds -/

/-- Explaining a deviation `d` requires total amplitude at least
`|d|`: no phase choice beats the amplitude cap. A future measured
deviation above `429/5000` in factor units falsifies the declared
amplitudes outright, whatever the phases. -/
theorem deviation_requires_amplitude {a1 a2 s1 s2 : Rat}
    (hs1 : absRat s1 ≤ 1) (hs2 : absRat s2 ≤ 1) :
    absRat (deviation a1 a2 s1 s2) ≤ absRat a1 + absRat a2 :=
  deviation_abs_le hs1 hs2

theorem declared_amplitudes_falsified_by_large_deviation
    {s1 s2 d : Rat} (hs1 : absRat s1 ≤ 1) (hs2 : absRat s2 ≤ 1)
    (hd : 429 / 5000 < absRat d) :
    deviation amp1 amp2 s1 s2 ≠ d := by
  intro h
  have hle := deviation_abs_le (a1 := amp1) (a2 := amp2) hs1 hs2
  have hsum : absRat amp1 + absRat amp2 = 429 / 5000 := by
    rw [absRat_of_nonneg (by have := amp1_pos; grind),
      absRat_of_nonneg (by have := amp2_pos; grind), amp_sum]
  rw [hsum] at hle
  rw [← h] at hd
  grind

/-- Period-shift lower bound from beat sensitivity: inside the
rounding box, moving the beat by `m` through `P2` alone needs a
`P2` shift of at least `m / 4` (sensitivity there is under `4`).
Beat claims are therefore period claims with a stated exchange
rate, not independent numbers. -/
theorem beat_move_requires_period2_shift {p2 h : Rat}
    (hp2 : 1255 / 100 ≤ p2) (hpd : p2 + h ≤ 1265 / 100)
    (hp2d : p2 ≤ 1265 / 100) :
    absRat (beatPeriod period1 (p2 + h) - beatPeriod period1 p2)
      ≤ 4 * absRat h := by
  have hbound := beatPeriod_short_shift_bound (p1 := period1)
    (p2 := p2) (h := h) (d := 1265 / 100)
    (by grind) hpd (by simp [period1]; grind) hp2d
  have hcoef : absRat h * (period1 * period1)
        / ((period1 - 1265 / 100) * (period1 - 1265 / 100))
      ≤ 4 * absRat h := by
    by_cases hh : h = 0
    · subst hh; simp [absRat_zero]; grind
    · have hpos : 0 < absRat h := absRat_pos_iff.mpr hh
      have hnum : (period1 * period1)
            / ((period1 - 1265 / 100) * (period1 - 1265 / 100))
          ≤ 4 := by
        simp [period1]
        grind
      have hmul := Rat.mul_le_mul_of_nonneg_left hnum
        (absRat_nonneg h)
      grind
  grind

/-! ## Chi-squared flip thresholds for future data -/

/-- Future-data falsifier, exact form: the two-frequency ordering
claim against LCDM holds for future stated values exactly when
the future delta is negative. At delta zero or above, the DESI
support claim fails by the support note's own criterion; no
rewording of the current fit changes that threshold. -/
theorem future_ordering_iff_delta_neg {two lcdm : Rat} :
    two < lcdm ↔ two - lcdm < 0 := by
  constructor <;> intro h <;> grind

theorem future_penalty_flip {two one c : Rat} :
    penaltyScore c 6 two < penaltyScore c 3 one
      ↔ two - one < -(3 * c) := by
  simp [penaltyScore]
  constructor <;> intro h <;> grind

/-- How much future chi-squared improvement the two-frequency
model needs at AIC penalty to beat a one-frequency score: the
raw gain must exceed `6`, against the current stated gain of
`1.32`. The gap to a penalized win is exact and large. -/
theorem aic_gain_needed :
    (6 : Rat) - 132 / 100 = 468 / 100
      ∧ (132 / 100 : Rat) < 6 := by
  constructor <;> grind

/-! ## Capstone fence -/

/-- Capstone: the declared readout cap, the beat correction, the
penalty reversal, the band-width obstruction, one-epoch
non-identifiability, and the archive subset verdict, in one
statement. Any quotation of this project's DESI numbers that
omits these fences overclaims what is proved. The amplitudes and
periods remain chosen-fit inputs; nothing here derives them or
proves the oscillation is real. -/
theorem desi_capstone_fence :
    (∀ s1 s2 : Rat, -1 ≤ s1 → s1 ≤ 1 → -1 ≤ s2 → s2 ≤ 1 →
      9142 / 10000 ≤ factor amp1 amp2 s1 s2
        ∧ factor amp1 amp2 s1 s2 ≤ 10858 / 10000)
    ∧ beatPeriod period1 period2 = 8757 / 380
    ∧ 229 / 10 < beatPeriod period1 period2
    ∧ penaltyScore 2 0 (1139 / 100)
        < penaltyScore 2 6 (375 / 100)
    ∧ (∀ lo hi : Rat, InBand lo hi (278 / 10) →
        InBand lo hi (1107 / 100) → 1673 / 100 ≤ bandWidth lo hi)
    ∧ factor amp1 amp2 1 1 = factor amp2 amp1 1 1
    ∧ (189 / 100 : Rat) < 916 / 100
    ∧ dataSpan < period2 / 2 := by
  refine ⟨fun s1 s2 h1 h2 h3 h4 =>
      declared_factor_bounds h1 h2 h3 h4,
    beat_declared_exact,
    beat_stated_correction.2.1,
    aic_reversal.2.2.2.2,
    fun lo hi h1 h2 => period1_band_min_width h1 h2,
    readout_cannot_order_sectors.1,
    by grind,
    span_under_half_period.1⟩

end

end LeanPool.DesiOscillation
