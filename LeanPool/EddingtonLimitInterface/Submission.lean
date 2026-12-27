/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.EddingtonLimitInterface.Attainment
public import LeanPool.EddingtonLimitInterface.Basic
public import LeanPool.EddingtonLimitInterface.Evolution
public import LeanPool.EddingtonLimitInterface.Falsification
public import LeanPool.EddingtonLimitInterface.Interval
public import LeanPool.EddingtonLimitInterface.PhysicalInterval
public import LeanPool.EddingtonLimitInterface.Regimes

/-! Exercises for Eddington-limit readouts and luminosity relaxation. -/

open LeanPool.EddingtonLimitInterface

challenge_pair

public theorem softening_exact_challenge :
    ∀ {lum k M op H sigma : Rat}
      (_hk : 0 < k) (_hM : 0 < M)
      (_hop : 0 < op) (_hH : 0 < H) (_hs : 0 < sigma),
    0 < soft H sigma ∧ soft H sigma < 1
    ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1
    ∧ soft H sigma + hesitance H sigma = 1
    ∧ margin lum k M op H sigma < sharpMargin lum k M op
    ∧ margin lum k M op H sigma - sharpMargin lum k M op
        = -(k * M / op * hesitance H sigma)
    ∧ margin lum k M op H H
        = k * M / op / 2 - lum :=
  softening_exact

public theorem margin_ordering_challenge :
    ∀ {lum k M op H s1 s2 r2 op3 : Rat}
      (_hk : 0 < k) (_hM : 0 < M) (_hop : 0 < op)
      (_hH : 0 < H) (_h1 : 0 ≤ s1) (_hwidth : s1 < s2)
      (_hr2 : M < r2) (_hop3 : op < op3),
    soft H s2 < soft H s1
    ∧ hesitance H s1 < hesitance H s2
    ∧ margin lum k M op H s2 < margin lum k M op H s1
    ∧ margin lum k M op H s1 < margin lum k r2 op H s1
    ∧ margin lum k M op3 H s1 < margin lum k M op H s1
    ∧ (margin lum k M op H s1 = margin lum k M op H s2
        ↔ s1 = s2) :=
  margin_ordering

public theorem margin_inj_width_challenge :
    ∀ {lum k M op H s1 s2 : Rat}
      (_hk : 0 < k) (_hM : 0 < M) (_hop : 0 < op)
      (_hH : 0 < H) (_h1 : 0 ≤ s1) (_h2 : 0 ≤ s2),
    margin lum k M op H s1 = margin lum k M op H s2 ↔ s1 = s2 :=
  margin_inj_width

public theorem blowout_threshold_exact_challenge :
    ∀ {lum k M op H sigma : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hop : 0 < op) (_hH : 0 < H) (_hs : 0 < sigma),
    (0 < margin lum k M op H sigma
      ↔ op < critOpacity lum k M H sigma)
    ∧ (margin lum k M op H sigma = 0
      ↔ op = critOpacity lum k M H sigma)
    ∧ (margin lum k M op H sigma < 0
      ↔ critOpacity lum k M H sigma < op)
    ∧ (0 < margin lum k M op H sigma
      ↔ critMass lum k op H sigma < M)
    ∧ (margin lum k M op H sigma < 0
      ↔ M < critMass lum k op H sigma)
    ∧ critOpacity lum k M H sigma < sharpCritOpacity lum k M
    ∧ lum * op / k < critMass lum k op H sigma
    ∧ margin lum k M (critOpacity lum k M H sigma) H sigma = 0 :=
  blowout_threshold_exact

public theorem crit_ratio_exact_challenge :
    ∀ {lum k r1 r2 r3 H sigma : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_h1 : 0 < r1)
      (_h2 : r1 < r2) (_h3 : 0 < r3) (_hH : 0 < H)
      (_hs : 0 ≤ sigma),
    critOpacity lum k r1 H sigma / sharpCritOpacity lum k r1
        = soft H sigma
    ∧ critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma
        = r1 / r2
    ∧ critOpacity lum k r1 H sigma
        / critOpacity lum k r2 H sigma < 1
    ∧ (critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma)
        * (critOpacity lum k r2 H sigma / critOpacity lum k r3 H sigma)
        * (critOpacity lum k r3 H sigma / critOpacity lum k r1 H sigma)
        = 1 :=
  crit_ratio_exact

public theorem width_identification_challenge :
    ∀ {lum k M H sigma y : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hy : y ≠ 0),
    recoveredSigma lum k M H (critOpacity lum k M H sigma)
        = sigma
    ∧ critOpacity lum k M H (recoveredSigma lum k M H y) = y
    ∧ recoveredLuminosity k M H sigma
        (critOpacity lum k M H sigma) = lum
    ∧ (∀ t : Rat, 0 ≤ t →
        critOpacity lum k M H t = critOpacity lum k M H sigma
        → t = sigma) :=
  width_identification

public theorem crit_threshold_challenge :
    ∀ {lum k M H sigma y : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hy : 0 < y),
    (y < critOpacity lum k M H sigma
      ↔ sigma < recoveredSigma lum k M H y)
    ∧ (critOpacity lum k M H sigma = y
      ↔ sigma = recoveredSigma lum k M H y)
    ∧ critOpacity lum k M H (recoveredSigma lum k M H y)
        = y :=
  crit_threshold

public theorem margin_accumulation_exact_challenge :
    ∀ {lum k M op H sigma : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hop : 0 < op) (_hH : 0 < H) (_hs : 0 < sigma),
    marginSum lum k M op H sigma 0 = 0
    ∧ (∀ n : Nat, marginSum lum k M op H sigma (n + 1)
        = marginSum lum k M op H sigma n
          + margin lum k M op H sigma)
    ∧ (∀ n : Nat, 0 < n →
        marginSum lum k M op H sigma n
          < (n : Rat) * sharpMargin lum k M op
        ∧ marginSum lum k M op H sigma n
          < (n : Rat) * limitTerm k M op H sigma)
    ∧ (∀ n : Nat,
        marginSum lum k M op H sigma n
          - (n : Rat) * sharpMargin lum k M op
          = -((n : Rat) * (k * M / op * hesitance H sigma))) :=
  margin_accumulation_exact

public theorem interval_crit_bounds_challenge :
    ∀ {lum k M H sigma lo hi : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hlo : 0 < lo)
      (_h1 : lo ≤ critOpacity lum k M H sigma)
      (_h2 : critOpacity lum k M H sigma ≤ hi),
    recoveredSigma lum k M H hi ≤ sigma
    ∧ sigma ≤ recoveredSigma lum k M H lo
    ∧ recoveredSigma lum k M H lo
        - recoveredSigma lum k M H hi
        = H * k * M / lum * ((hi - lo) / (lo * hi))
    ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
        ∧ recoveredSigma lum k M H y
          = recoveredSigma lum k M H lo)
    ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
        ∧ recoveredSigma lum k M H y
          = recoveredSigma lum k M H hi) :=
  interval_crit_bounds

public theorem interval_width_bounds_challenge :
    ∀ {lum k M H lo hi : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hH : 0 < H) (_hlo : 0 ≤ lo) (_hhi : lo ≤ hi),
    critOpacity lum k M H hi ≤ critOpacity lum k M H lo
    ∧ (∀ s : Rat, lo ≤ s → s ≤ hi →
        critOpacity lum k M H hi ≤ critOpacity lum k M H s
        ∧ critOpacity lum k M H s ≤ critOpacity lum k M H lo)
    ∧ critOpacity lum k M H lo - critOpacity lum k M H hi
        = k * M * H / lum * ((hi - lo) / ((H + lo) * (H + hi)))
    ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi
        ∧ critOpacity lum k M H s = critOpacity lum k M H lo)
    ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi
        ∧ critOpacity lum k M H s = critOpacity lum k M H hi) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {lum k r1 r2 H sigma lo1 hi1 lo2 hi2 : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_h1 : 0 < r1)
      (_h2 : 0 < r2) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_hlo1 : 0 < lo1) (_hlo2 : 0 < lo2)
      (_ha1 : lo1 ≤ critOpacity lum k r1 H sigma)
      (_hb1 : critOpacity lum k r1 H sigma ≤ hi1)
      (_ha2 : lo2 ≤ critOpacity lum k r2 H sigma)
      (_hb2 : critOpacity lum k r2 H sigma ≤ hi2),
    recoveredSigma lum k r1 H hi1 ≤ sigma
    ∧ sigma ≤ recoveredSigma lum k r1 H lo1
    ∧ recoveredSigma lum k r2 H hi2 ≤ sigma
    ∧ sigma ≤ recoveredSigma lum k r2 H lo2
    ∧ recoveredSigma lum k r1 H hi1
        ≤ recoveredSigma lum k r2 H lo2
    ∧ recoveredSigma lum k r2 H hi2
        ≤ recoveredSigma lum k r1 H lo1 :=
  interval_common_width

public theorem evolution_closed_form_challenge :
    ∀ {k M op H sigma target gain x : Rat}
      (_h0 : 0 < gain) (_h1 : gain ≤ 1)
      (_hx : 0 ≤ x) (_ht : 0 ≤ target),
    (∀ n : Nat, lumIter target gain x n - target
        = powR (1 - gain) n * (x - target)
      ∧ lumIter target gain x n
        = target + powR (1 - gain) n * (x - target)
      ∧ margin (lumIter target gain x n) k M op H sigma
        = margin target k M op H sigma
          - powR (1 - gain) n * (x - target)
      ∧ 0 ≤ lumIter target gain x n)
    ∧ (∀ n : Nat, lumIter target gain target n = target)
    ∧ (margin target k M op H sigma < 0 →
        ∃ n : Nat,
          margin (lumIter target gain x n) k M op H sigma
            < 0) :=
  evolution_closed_form

public theorem deviation_accumulation_challenge :
    ∀ {target gain x : Rat},
    devAccum target gain x 0 = 0
    ∧ (∀ n : Nat, devAccum target gain x (n + 1)
        = devAccum target gain x n
          + (lumIter target gain x n - target))
    ∧ (∀ n : Nat, devAccum target gain x n
        = (x - target) * geomSum (1 - gain) n)
    ∧ (∀ n : Nat, devAccum target 0 x n
        = (n : Rat) * (x - target)) :=
  deviation_accumulation

public theorem tolerance_attainment_challenge :
    ∀ {k M op H sigma target gain x eps : Rat}
      (_h0 : 0 < gain) (_h1 : gain ≤ 1)
      (_heps : 0 < eps),
    ∃ n : Nat, absR (lumIter target gain x n - target) < eps
      ∧ absR (margin (lumIter target gain x n) k M op H sigma
          - margin target k M op H sigma) < eps
      ∧ ∀ m : Nat,
          absR (lumIter target gain x (n + m) - target)
            < eps :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {target gain x : Rat}
      {n : Nat} (_hn : 0 < n),
    (lumIter target gain x n = target
      ↔ gain = 1 ∨ x = target)
    ∧ lumIter target 1 x 1 = target
    ∧ lumIter target gain target n = target :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {lum k M H target x y : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hH : 0 < H) (_hx : x ≠ target) (_hy : 0 < y),
    (∃ gain : Rat, x + gain * (target - x) = y
      ∧ ∀ gain2 : Rat, x + gain2 * (target - x) = y
        → gain2 = gain)
    ∧ (∃ sigma : Rat, critOpacity lum k M H sigma = y
      ∧ ∀ sigma2 : Rat, critOpacity lum k M H sigma2 = y
        → sigma2 = sigma)
    ∧ (∃ lum2 : Rat, critOpacity lum2 k M H 0 = y
      ∧ ∀ lum3 : Rat, critOpacity lum3 k M H 0 = y
        → lum3 = lum2) :=
  driven_attainment

public theorem gain_regimes_challenge :
    ∀ {target gain x : Rat},
    lumIter target 0 x 1 = x
    ∧ lumIter target 1 x 1 = target
    ∧ lumIter target 2 x 1 - target = -(x - target)
    ∧ (0 < gain → gain < 1 → x ≠ target →
        absR (lumIter target gain x 1 - target)
          < absR (x - target))
    ∧ (gain < 0 ∨ 2 < gain → x ≠ target →
        absR (x - target)
          < absR (lumIter target gain x 1 - target)) :=
  gain_regimes

public theorem width_scaling_regimes_challenge :
    ∀ {lum k M op H sigma t : Rat}
      (_hH : 0 < H) (_hs : 0 < sigma) (_ht : 0 < t),
    soft (t * H) (t * sigma) = soft H sigma
    ∧ hesitance (t * H) (t * sigma) = hesitance H sigma
    ∧ critOpacity lum k M (t * H) (t * sigma)
        = critOpacity lum k M H sigma
    ∧ margin lum k M op H H = k * M / op / 2 - lum
    ∧ hesitance H sigma < 1
    ∧ soft H sigma < H / sigma :=
  width_scaling_regimes

public theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat,
        0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma →
        f (critOpacity lum k M H sigma) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat,
        0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma →
        f (critOpacity lum k M H sigma) = lum)
    ∧ (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat,
        0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma →
        f (critOpacity lum k M H sigma) = M)
    ∧ (¬ ∃ f : Rat → Rat, ∀ lum k r1 r2 H sigma : Rat,
        0 < lum → 0 < k → 0 < r1 → 0 < r2 → 0 < H →
        0 ≤ sigma →
        f (critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma)
          = sigma)
    ∧ (∀ lum k op H : Rat,
        margin lum k 2 op H H = margin lum k 1 op H 0) :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {lum k M op H s1 s2 : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hop : 0 < op) (_hH : 0 < H) (_h1 : 0 < s1)
      (_hwidth : s1 < s2),
    margin lum k M op H s2 < margin lum k M op H s1
    ∧ margin lum k M op H s1 < sharpMargin lum k M op
    ∧ hesitance H s1 < hesitance H s2
    ∧ critOpacity lum k M H s1 < sharpCritOpacity lum k M
    ∧ critOpacity lum k M H s2 < critOpacity lum k M H s1 :=
  falsification_kill_criteria

public theorem capstone_eddington_limit_interface_challenge :
    ∀ {lum k M op H sigma r2 : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M)
      (_hop : 0 < op) (_hH : 0 < H) (_hs : 0 < sigma)
      (_hr2 : M < r2),
    soft H sigma + hesitance H sigma = 1
    ∧ margin lum k M op H sigma < sharpMargin lum k M op
    ∧ (margin lum k M op H sigma < 0
        ↔ critOpacity lum k M H sigma < op)
    ∧ recoveredSigma lum k M H (critOpacity lum k M H sigma)
        = sigma
    ∧ critOpacity lum k M H sigma
        / critOpacity lum k r2 H sigma < 1
    ∧ marginSum lum k M op H sigma 1
        - sharpMargin lum k M op
        = -(k * M / op * hesitance H sigma) :=
  capstone_eddington_limit_interface

public theorem physical_width_inverse_iff_challenge :
    ∀ {lum k M H y : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M) (_hH : 0 < H),
    (∃! sigma : Rat, 0 ≤ sigma ∧ critOpacity lum k M H sigma = y) ↔
      0 < y ∧ y ≤ sharpCritOpacity lum k M :=
  physical_width_inverse_iff

public theorem physical_interval_crit_iff_challenge :
    ∀ {lum k M H sigma lo hi : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M) (_hH : 0 < H)
      (_hlo : 0 < lo) (_horder : lo ≤ hi),
    (0 ≤ sigma ∧ lo ≤ critOpacity lum k M H sigma ∧ critOpacity lum k M H sigma ≤ hi) ↔
      physicalWidthLower lum k M H hi ≤ sigma ∧ sigma ≤ recoveredSigma lum k M H lo :=
  physical_interval_crit_iff

public theorem physical_interval_endpoints_challenge :
    ∀ {lum k M H lo hi : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hM : 0 < M) (_hH : 0 < H)
      (_hlo : 0 < lo) (_horder : lo ≤ hi) (_hreachable : lo ≤ sharpCritOpacity lum k M),
    IsLeast {sigma : Rat | 0 ≤ sigma ∧ lo ≤ critOpacity lum k M H sigma ∧
      critOpacity lum k M H sigma ≤ hi} (physicalWidthLower lum k M H hi) ∧
    IsGreatest {sigma : Rat | 0 ≤ sigma ∧ lo ≤ critOpacity lum k M H sigma ∧
      critOpacity lum k M H sigma ≤ hi} (recoveredSigma lum k M H lo) ∧
    critOpacity lum k M H (physicalWidthLower lum k M H hi) =
      min hi (sharpCritOpacity lum k M) ∧
    critOpacity lum k M H (recoveredSigma lum k M H lo) = lo :=
  physical_interval_endpoints

public theorem physical_common_width_interval_iff_challenge :
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      (windows : ι → CriticalOpacityWindow) (lum k H sigma : Rat)
      (_hlum : 0 < lum) (_hk : 0 < k) (_hH : 0 < H)
      (_hM : ∀ i, 0 < (windows i).mass) (_hlo : ∀ i, 0 < (windows i).lower)
      (_horder : ∀ i, (windows i).lower ≤ (windows i).upper),
    (0 ≤ sigma ∧ ∀ i, (windows i).Fits lum k H sigma) ↔
      commonWidthLower windows lum k H ≤ sigma ∧ sigma ≤ commonWidthUpper windows lum k H :=
  physical_common_width_interval_iff

public theorem physical_common_width_feasible_iff_challenge :
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      (windows : ι → CriticalOpacityWindow) (lum k H : Rat)
      (_hlum : 0 < lum) (_hk : 0 < k) (_hH : 0 < H)
      (_hM : ∀ i, 0 < (windows i).mass) (_hlo : ∀ i, 0 < (windows i).lower)
      (_horder : ∀ i, (windows i).lower ≤ (windows i).upper),
    (∃ sigma : Rat, 0 ≤ sigma ∧ ∀ i, (windows i).Fits lum k H sigma) ↔
      commonWidthLower windows lum k H ≤ commonWidthUpper windows lum k H :=
  physical_common_width_feasible_iff


public theorem critOpacity_eq_iff_width_ratio_eq_challenge :
    ∀ {lum k mass scale₁ scale₂ width₁ width₂ : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hmass : 0 < mass)
      (_hscale₁ : 0 < scale₁) (_hscale₂ : 0 < scale₂)
      (_hwidth₁ : 0 ≤ width₁) (_hwidth₂ : 0 ≤ width₂),
    critOpacity lum k mass scale₁ width₁ = critOpacity lum k mass scale₂ width₂ ↔
      width₁ / scale₁ = width₂ / scale₂ :=
  critOpacity_eq_iff_width_ratio_eq

public theorem physical_scale_width_fit_iff_challenge :
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      (windows : ι → CriticalOpacityWindow) {lum k scale width : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k) (_hscale : 0 < scale)
      (_hmass : ∀ i, 0 < (windows i).mass) (_hlower : ∀ i, 0 < (windows i).lower)
      (_horder : ∀ i, (windows i).lower ≤ (windows i).upper),
    (0 ≤ width ∧ ∀ i, (windows i).Fits lum k scale width) ↔
      scale * commonWidthLower windows lum k 1 ≤ width ∧
        width ≤ scale * commonWidthUpper windows lum k 1 :=
  physical_scale_width_fit_iff

public theorem physical_width_with_scale_band_iff_challenge :
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      (windows : ι → CriticalOpacityWindow) {lum k scaleLower scaleUpper width : Rat}
      (_hlum : 0 < lum) (_hk : 0 < k)
      (_hscaleLower : 0 < scaleLower) (_hscaleOrder : scaleLower ≤ scaleUpper)
      (_hmass : ∀ i, 0 < (windows i).mass) (_hlower : ∀ i, 0 < (windows i).lower)
      (_horder : ∀ i, (windows i).lower ≤ (windows i).upper)
      (_hfit : commonWidthLower windows lum k 1 ≤ commonWidthUpper windows lum k 1),
    (∃ scale ∈ Set.Icc scaleLower scaleUpper,
      0 ≤ width ∧ ∀ i, (windows i).Fits lum k scale width) ↔
      width ∈ Set.Icc (scaleLower * commonWidthLower windows lum k 1)
        (scaleUpper * commonWidthUpper windows lum k 1) :=
  physical_width_with_scale_band_iff
