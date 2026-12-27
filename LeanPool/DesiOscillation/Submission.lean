/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DesiOscillation.Basic
public import LeanPool.DesiOscillation.Beat
public import LeanPool.DesiOscillation.ChiSquared
public import LeanPool.DesiOscillation.Falsification
public import LeanPool.DesiOscillation.Identifiability

challenge_pair

open LeanPool.DesiOscillation

public theorem declared_factor_bounds_challenge :
    ∀ {s1 s2 : Rat} (_hs1lo : -1 ≤ s1) (_hs1hi : s1 ≤ 1)
      (_hs2lo : -1 ≤ s2) (_hs2hi : s2 ≤ 1),
      9142 / 10000 ≤ factor amp1 amp2 s1 s2
        ∧ factor amp1 amp2 s1 s2 ≤ 10858 / 10000
    := declared_factor_bounds

public theorem span_under_half_period_challenge :
    dataSpan < period2 / 2 ∧ dataSpan < period1 / 4
    := span_under_half_period

public theorem beatPeriod_interval_challenge :
    ∀ {a b c d p1 p2 : Rat} (_hc : 0 < c) (_hcd : c ≤ d)
      (_hda : d < a) (_hab : a ≤ b)
      (_hp1 : a ≤ p1 ∧ p1 ≤ b) (_hp2 : c ≤ p2 ∧ p2 ≤ d),
      beatPeriod b c ≤ beatPeriod p1 p2
        ∧ beatPeriod p1 p2 ≤ beatPeriod a d
    := beatPeriod_interval

public theorem beat_stated_correction_challenge :
    beatPeriod period1 period2 - 229 / 10 = 11 / 76
      ∧ 229 / 10 < beatPeriod period1 period2
      ∧ 14 / 100 < beatPeriod period1 period2 - 229 / 10
      ∧ beatPeriod period1 period2 - 229 / 10 < 15 / 100
    := beat_stated_correction

public theorem beat_rounding_box_challenge :
    ∀ {p1 p2 : Rat}
      (_hp1 : 2775 / 100 ≤ p1 ∧ p1 ≤ 2785 / 100)
      (_hp2 : 1255 / 100 ≤ p2 ∧ p2 ≤ 1265 / 100),
      2284 / 100 ≤ beatPeriod p1 p2 ∧ beatPeriod p1 p2 ≤ 2325 / 100
    := beat_rounding_box

public theorem beatPeriod_short_shift_bound_challenge :
    ∀ {p1 p2 h d : Rat} (_hp2 : 0 < p2) (_hpd : p2 + h ≤ d)
      (_hd : d < p1) (_hp2d : p2 ≤ d),
      absRat (beatPeriod p1 (p2 + h) - beatPeriod p1 p2)
        ≤ absRat h * (p1 * p1) / ((p1 - d) * (p1 - d))
    := beatPeriod_short_shift_bound

public theorem beat_spread_across_fits_challenge :
    17 < beatPeriod period1 period2
      - beatPeriod (1829 / 100) (422 / 100)
    := beat_spread_across_fits

public theorem chi2Pairs_perturb_bound_challenge :
    ∀ l : List (Rat × Rat × Rat),
      absRat (chi2Pairs (l.map (fun p => (p.1 + p.2.1, p.2.2)))
          - chi2Pairs (l.map (fun p => (p.1, p.2.2))))
        ≤ (l.map (fun p =>
            (2 * absRat p.1 * absRat p.2.1 + p.2.1 * p.2.1)
              / (p.2.2 * p.2.2))).sum
    := chi2Pairs_perturb_bound

public theorem chi2Pairs_separation_bound_challenge :
    ∀ l : List (Rat × Rat × Rat),
      chi2Pairs (l.map (fun p => (p.1 - p.2.1, p.2.2)))
        ≤ 2 * (chi2Pairs (l.map (fun p => (p.1, p.2.2)))
          + chi2Pairs (l.map (fun p => (p.2.1, p.2.2))))
    := chi2Pairs_separation_bound

public theorem chi2_ordering_drift_robust_challenge :
    (378 / 100 : Rat) < 508 / 100 ∧ (378 / 100 : Rat) < 1138 / 100
    := chi2_ordering_drift_robust

public theorem penalty_threshold_one_frequency_challenge :
    ∀ {c : Rat},
      penaltyScore c 6 (375 / 100) < penaltyScore c 3 (507 / 100)
        ↔ c < 11 / 25
    := penalty_threshold_one_frequency

public theorem aic_reversal_challenge :
    penaltyScore 2 6 (375 / 100) = 63 / 4
      ∧ penaltyScore 2 3 (507 / 100) = 1107 / 100
      ∧ penaltyScore 2 0 (1139 / 100) = 1139 / 100
      ∧ penaltyScore 2 3 (507 / 100)
        < penaltyScore 2 0 (1139 / 100)
      ∧ penaltyScore 2 0 (1139 / 100)
        < penaltyScore 2 6 (375 / 100)
    := aic_reversal

public theorem two_epoch_unique_iff_challenge :
    ∀ {s1 s2 t1 t2 : Rat},
      (∀ a1 a2 b1 b2 : Rat,
        deviation a1 a2 s1 s2 = deviation b1 b2 s1 s2 →
        deviation a1 a2 t1 t2 = deviation b1 b2 t1 t2 →
        a1 = b1 ∧ a2 = b2)
      ↔ sineDet s1 s2 t1 t2 ≠ 0
    := two_epoch_unique_iff

public theorem recovery_error_bound_challenge :
    ∀ {s1 s2 t1 t2 e f : Rat}
      (_hdet : sineDet s1 s2 t1 t2 ≠ 0),
      absRat ((e * t2 - f * s2) / sineDet s1 s2 t1 t2)
        ≤ (absRat t2 * absRat e + absRat s2 * absRat f)
          / absRat (sineDet s1 s2 t1 t2)
    := recovery_error_bound

public theorem aliasing_at_samples_challenge :
    ∀ {w : Rat → Rat} {per : Rat}
      (_hper : ∀ x, w (x + per) = w x)
      (phase0 omega step : Rat) (_hstep : step ≠ 0) (n : Nat),
      w (phaseAt phase0 (omega + per / step) (n * step))
        = w (phaseAt phase0 omega (n * step))
    := aliasing_at_samples

public theorem period1_band_min_width_challenge :
    ∀ {lo hi : Rat} (_h1 : InBand lo hi (278 / 10))
      (_h2 : InBand lo hi (1107 / 100)),
      1673 / 100 ≤ bandWidth lo hi
    := period1_band_min_width

public theorem desi_capstone_fence_challenge :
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
    ∧ dataSpan < period2 / 2
    := desi_capstone_fence
