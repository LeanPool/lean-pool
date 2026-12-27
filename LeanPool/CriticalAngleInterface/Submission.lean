/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.CriticalAngleInterface.Attainment
public import LeanPool.CriticalAngleInterface.Basic
public import LeanPool.CriticalAngleInterface.Evolution
public import LeanPool.CriticalAngleInterface.Falsification
public import LeanPool.CriticalAngleInterface.Interval
public import LeanPool.CriticalAngleInterface.Regimes

open LeanPool.CriticalAngleInterface

challenge_pair

public theorem softening_exact_challenge :
    ∀ {r H sigma s : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 < sigma) (_hsin : 0 < s),
    0 < soft H sigma ∧
      soft H sigma < 1 ∧
      0 < hes H sigma ∧
      hes H sigma < 1 ∧
      soft H sigma + hes H sigma = 1 ∧
      soft H H = 1 / 2 ∧
      effRatio r H sigma < r ∧
      transSine r H sigma s < sharpSine r s ∧
      sharpMargin r s < margin r H sigma s ∧
      margin r H sigma s = sharpMargin r s + r * s * hes H sigma :=
  softening_exact

public theorem feasibility_threshold_challenge :
    ∀ {r H sigma s : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma),
    transSine r H sigma (critSine r H sigma) = 1 ∧
      (transSine r H sigma s ≤ 1 ↔ s ≤ critSine r H sigma) ∧
      (transSine r H sigma s < 1 ↔ s < critSine r H sigma) ∧
      (transSine r H sigma s = 1 ↔ s = critSine r H sigma) ∧
      (0 ≤ margin r H sigma s ↔ s ≤ critSine r H sigma) ∧
      0 < critSine r H sigma :=
  feasibility_threshold

public theorem critical_sine_ordering_challenge :
    ∀ {r H sigma s1 s2 r2 : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 < sigma)
      (_h12 : s1 < s2) (_hr2 : r < r2),
    sharpCrit r < critSine r H sigma ∧
      critSine r H s1 < critSine r H s2 ∧
      critSine r2 H sigma < critSine r H sigma ∧
      (∀ a b : Rat, critSine r H a = critSine r H b → a = b) ∧
      critSine r H sigma / sharpCrit r = (H + sigma) / H :=
  critical_sine_ordering

public theorem elimination_threshold_challenge :
    ∀ {r H sigma s : Rat} (_hr : 1 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hsin : s ≤ 1),
    (1 ≤ critSine r H sigma ↔ elimWidth H r ≤ sigma) ∧
      (critSine r H sigma < 1 ↔ sigma < elimWidth H r) ∧
      0 < elimWidth H r ∧
      (elimWidth H r ≤ sigma → transSine r H sigma s ≤ 1) ∧
      (sigma < elimWidth H r → 1 < transSine r H sigma 1) :=
  elimination_threshold

public theorem ratio_closure_exact_challenge :
    ∀ {r H sigma s1 s2 s3 : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_h1 : 0 < s1) (_h2 : 0 < s2) (_h3 : 0 < s3),
    transSine r H sigma s2 / transSine r H sigma s1 = s2 / s1 ∧
      (transSine r H sigma s2 / transSine r H sigma s1) * (transSine r H sigma s3 / transSine r
        H sigma s2) * (transSine r H sigma s1 / transSine r H sigma s3) = 1 ∧
      transSine r H sigma s2 - transSine r H sigma s1 = effRatio r H sigma * (s2 - s1) ∧
      margin r H sigma s2 - margin r H sigma s1 = -(effRatio r H sigma * (s2 - s1)) :=
  ratio_closure_exact

public theorem width_identification_challenge :
    ∀ {r H sigma s : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hsin : 0 < s),
    recoveredWidth r H s (transSine r H sigma s) = sigma ∧
      recoveredRatio H sigma s (transSine r H sigma s) = r ∧
      recoveredSine r H sigma (transSine r H sigma s) = s ∧
      (∀ x y : Rat, 0 ≤ x → 0 ≤ y → transSine r H x s = transSine r H y s → x = y) :=
  width_identification

public theorem readout_threshold_challenge :
    ∀ {r H sigma s Y : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hsin : 0 < s)
      (_hY : 0 < Y),
    (transSine r H sigma s < Y ↔ H * (r * s / Y - 1) < sigma) ∧
      (transSine r H sigma s = Y ↔ sigma = H * (r * s / Y - 1)) ∧
      (transSine r H sigma s ≤ 1 ↔ s ≤ critSine r H sigma) :=
  readout_threshold

public theorem interval_readout_bounds_challenge :
    ∀ {r H sigma s lo hi : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_hsin : 0 < s) (_hlo : 0 < lo) (_h1 : lo ≤ transSine r H sigma s)
      (_h2 : transSine r H sigma s ≤ hi),
    max 0 (recoveredWidth r H s hi) ≤ sigma ∧
      sigma ≤ recoveredWidth r H s lo ∧
      0 ≤ recoveredWidth r H s lo ∧
      (hi ≤ r * s → recoveredWidth r H s lo - max 0 (recoveredWidth r H s hi) = H * (r * s / lo
        - r * s / hi)) ∧
      (r * s ≤ hi → max 0 (recoveredWidth r H s hi) = 0) ∧
      (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s ∧ recoveredWidth r H s t = max 0 (recoveredWidth r
        H s hi)) ∧
      (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s ∧ recoveredWidth r H s t = recoveredWidth r H s
        lo) ∧
      (∀ x : Rat, max 0 (recoveredWidth r H s hi) ≤ x → x ≤ recoveredWidth r H s lo → ∃ t : Rat,
        lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s ∧ recoveredWidth r H s t = x) :=
  interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {r H s lo hi x : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hsin : 0 < s) (_hlo : 0 ≤ lo)
      (_hhi : lo ≤ hi) (_hx1 : lo ≤ x) (_hx2 : x ≤ hi),
    transSine r H hi s ≤ transSine r H x s ∧
      transSine r H x s ≤ transSine r H lo s ∧
      transSine r H lo s - transSine r H hi s = r * H * s / (H + lo) - r * H * s / (H + hi) ∧
      (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ transSine r H y s = transSine r H lo s) ∧
      (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ transSine r H y s = transSine r H hi s) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {r H sigma s1 s2 lo1 hi1 lo2 hi2 : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_hsin1 : 0 < s1) (_hsin2 : 0 < s2) (_hlo1 : 0 < lo1) (_hlo2 : 0 < lo2)
      (_ha1 : lo1 ≤ transSine r H sigma s1) (_ha2 : transSine r H sigma s1 ≤ hi1)
      (_hb1 : lo2 ≤ transSine r H sigma s2) (_hb2 : transSine r H sigma s2 ≤ hi2),
    max 0 (recoveredWidth r H s1 hi1) ≤ sigma ∧
      sigma ≤ recoveredWidth r H s1 lo1 ∧
      max 0 (recoveredWidth r H s2 hi2) ≤ sigma ∧
      sigma ≤ recoveredWidth r H s2 lo2 ∧
      ¬ (recoveredWidth r H s1 lo1 < max 0 (recoveredWidth r H s2 hi2)) ∧
      ¬ (recoveredWidth r H s2 lo2 < max 0 (recoveredWidth r H s1 hi1)) :=
  interval_common_width

public theorem interval_common_physical_width_challenge :
    ∀ {r H s1 s2 lo1 hi1 lo2 hi2 : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs1 : 0 < s1)
      (_hs2 : 0 < s2) (_hlo1 : 0 < lo1) (_hlo2 : 0 < lo2),
    (∃ sigma : Rat, 0 ≤ sigma ∧
      (lo1 ≤ transSine r H sigma s1 ∧ transSine r H sigma s1 ≤ hi1 ∧
        transSine r H sigma s1 ≤ 1) ∧
      (lo2 ≤ transSine r H sigma s2 ∧ transSine r H sigma s2 ≤ hi2 ∧
        transSine r H sigma s2 ≤ 1)) ↔
    (lo1 ≤ physicalReadoutUpper r s1 hi1 ∧ lo2 ≤ physicalReadoutUpper r s2 hi2 ∧
      max (recoveredWidth r H s1 (physicalReadoutUpper r s1 hi1))
          (recoveredWidth r H s2 (physicalReadoutUpper r s2 hi2)) ≤
        min (recoveredWidth r H s1 lo1) (recoveredWidth r H s2 lo2)) :=
  interval_common_physical_width

public theorem evolution_closed_form_challenge :
    ∀ {r H sigma s0 delta : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_hd : 0 < delta),
    (∀ n : Nat, ramp s0 delta n = s0 + (n : Rat) * delta) ∧
      (∀ n : Nat, ramp s0 delta n < ramp s0 delta (n + 1)) ∧
      (∃ n : Nat, critSine r H sigma < ramp s0 delta n) ∧
      (∃ N : Nat, ∀ n : Nat, N ≤ n → critSine r H sigma < ramp s0 delta n) ∧
      (∀ n : Nat, margin r H sigma (ramp s0 delta n) < 0 ↔ critSine r H sigma < ramp s0 delta n)
        ∧
      (∃ n : Nat, critSine r H sigma < ramp s0 delta n ∧ ∀ m : Nat, m < n → ramp s0 delta m ≤
        critSine r H sigma) ∧
      (1 ≤ critSine r H sigma → ∀ n : Nat, ramp s0 delta n ≤ 1 → 0 ≤ margin r H sigma (ramp s0
        delta n)) ∧
      (∀ n : Nat, ramp s0 delta n ≤ 1 → critSine r H sigma < ramp s0 delta n → critSine r H
        sigma < 1 ∧ margin r H sigma (ramp s0 delta n) < 0) ∧
      (critSine r H sigma < 1 → delta ≤ 1 - critSine r H sigma → s0 ≤ 1 → ∃ n : Nat, ramp s0
        delta n ≤ 1 ∧ critSine r H sigma < ramp s0 delta n) ∧
      (∀ n : Nat, ¬ (ramp 0 2 n ≤ 1 ∧ (1 : Rat) / 2 < ramp 0 2 n)) :=
  evolution_closed_form

public theorem ramp_bounded_crossing_iff_first_challenge :
    ∀ {s0 delta threshold : Rat} (_hd : 0 < delta),
    ∃ first : Nat, threshold < ramp s0 delta first ∧
      (∀ earlier : Nat, earlier < first → ramp s0 delta earlier ≤ threshold) ∧
      ((∃ sample : Nat, ramp s0 delta sample ≤ 1 ∧ threshold < ramp s0 delta sample) ↔
        ramp s0 delta first ≤ 1) :=
  ramp_bounded_crossing_iff_first

public theorem accumulation_exact_challenge :
    ∀ {r H sigma s0 delta : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 < sigma)
      (_h0 : 0 < s0) (_hd : 0 ≤ delta),
    (∀ n : Nat, 2 * rampSum r H sigma s0 delta n = effRatio r H sigma * (2 * (n : Rat) * s0 +
        delta * (n : Rat) * ((n : Rat) - 1))) ∧
      (∀ n : Nat, rampSum r H sigma s0 delta n = soft H sigma * rampSum r H 0 s0 delta n) ∧
      (∀ n : Nat, 0 ≤ rampSum r H sigma s0 delta n) ∧
      (∀ n : Nat, 0 < n → rampSum r H sigma s0 delta n < rampSum r H 0 s0 delta n) ∧
      rampSum r H sigma s0 delta 0 = 0 ∧
      (∀ n : Nat, (∀ k : Nat, k < n → ramp s0 delta k ≤ critSine r H sigma) → rampSum r H sigma
        s0 delta n ≤ (n : Rat)) ∧
      (1 ≤ critSine r H sigma → ∀ n : Nat, (∀ k : Nat, k < n → ramp s0 delta k ≤ 1) → rampSum r
        H sigma s0 delta n ≤ (n : Rat)) :=
  accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {r H s eps Y : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hsin : 0 < s) (_he : 0 < eps),
    (∃ sigma : Rat, 0 ≤ sigma ∧ transSine r H sigma s < eps) ∧
      (∃ sigma : Rat, 0 ≤ sigma ∧ 1 - eps < margin r H sigma s) ∧
      (∃ sigma : Rat, 0 ≤ sigma ∧ Y < critSine r H sigma) ∧
      (∀ s1 s2 : Rat, 0 ≤ s1 → s1 < s2 → transSine r H s2 s < transSine r H s1 s) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {r H sigma s0 delta : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_hd : 0 < delta) (_hstart : critSine r H sigma < s0),
    (∀ n : Nat, ramp s0 delta n = critSine r H sigma ↔ (n : Rat) * delta = critSine r H sigma -
        s0) ∧
      (∀ n : Nat, ramp s0 delta n ≠ critSine r H sigma) ∧
      ramp s0 delta 0 = s0 ∧
      (∀ n : Nat, ramp s0 delta n < ramp s0 delta (n + 1)) ∧
      (∀ n : Nat, margin r H sigma (ramp s0 delta n) < 0) :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {r H sigma s Y : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hsin : 0 < s)
      (_hY : 0 < Y) (_hY2 : Y < r * s),
    0 < recoveredWidth r H s Y ∧
      transSine r H (recoveredWidth r H s Y) s = Y ∧
      (∀ x y : Rat, 0 ≤ x → 0 ≤ y → transSine r H x s = Y → transSine r H y s = Y → x = y) ∧
      (∀ a b : Rat, transSine a H sigma s = Y → transSine b H sigma s = Y → a = b) ∧
      (∀ a b : Rat, transSine r H sigma a = Y → transSine r H sigma b = Y → a = b) :=
  driven_attainment

public theorem ratio_regimes_challenge :
    ∀ {r H sigma s : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hsin : s ≤ 1),
    (r ≤ 1 → transSine r H sigma s ≤ 1) ∧
      (r = 1 → sharpCrit r = 1) ∧
      transSine r H 0 s = sharpSine r s ∧
      critSine r H 0 = sharpCrit r ∧
      margin r H sigma 0 = 1 ∧
      (1 < r → sharpCrit r < 1) ∧
      (r ≤ 1 → elimWidth H r ≤ 0) :=
  ratio_regimes

public theorem scaling_regimes_challenge :
    ∀ {r H sigma s lam : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 < sigma) (_hl : 0 < lam),
    soft (lam * H) (lam * sigma) = soft H sigma ∧
      transSine r (lam * H) (lam * sigma) s = transSine r H sigma s ∧
      critSine r (lam * H) (lam * sigma) = critSine r H sigma ∧
      transSine (r / lam) H sigma (lam * s) = transSine r H sigma s ∧
      elimWidth (lam * H) r = lam * elimWidth H r ∧
      sharpSine r s = r * s :=
  scaling_regimes

public theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ r H sigma s : Rat, 0 < r → 0 < H → 0 ≤ sigma → 0 < s → f (transSine r
        H sigma s) = sigma) ∧
      (¬ ∃ f : Rat → Rat, ∀ r H sigma s1 s2 : Rat, 0 < r → 0 < H → 0 ≤ sigma → 0 < s1 → 0 < s2 →
        f (transSine r H sigma s2 / transSine r H sigma s1) = sigma) ∧
      (¬ ∃ f : Rat → Rat, ∀ r H sigma : Rat, 0 < r → 0 < H → 0 ≤ sigma → f (critSine r H sigma)
        = r) ∧
      transSine 2 1 0 (1 / 4) = transSine 2 1 1 (1 / 2) :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {r H sigma s1 s2 s3 : Rat} (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 < sigma)
      (_h1 : 0 < s1) (_h2 : 0 < s2) (_h3 : 0 < s3),
    critSine r H sigma / sharpCrit r = (H + sigma) / H ∧
      (transSine r H sigma s2 / transSine r H sigma s1) * (transSine r H sigma s3 / transSine r
        H sigma s2) * (transSine r H sigma s1 / transSine r H sigma s3) = 1 ∧
      recoveredWidth r H s1 (transSine r H sigma s1) = recoveredWidth r H s2 (transSine r H
        sigma s2) ∧
      margin r H sigma s1 = sharpMargin r s1 + r * s1 * hes H sigma ∧
      (transSine r H sigma s1 ≤ 1 ↔ s1 ≤ critSine r H sigma) ∧
      (1 ≤ critSine r H sigma ↔ elimWidth H r ≤ sigma) ∧
      sharpCrit r < critSine r H sigma :=
  falsification_kill_criteria

public theorem capstone_critical_angle_interface_challenge :
    ∀ {r H sigma s : Rat} (_hr : 1 < r) (_hH : 0 < H) (_hs : 0 < sigma) (_hsin : 0 < s)
      (_hsin1 : s ≤ 1),
    transSine r H sigma s < sharpSine r s ∧
      sharpCrit r < critSine r H sigma ∧
      (transSine r H sigma s ≤ 1 ↔ s ≤ critSine r H sigma) ∧
      recoveredWidth r H s (transSine r H sigma s) = sigma ∧
      (elimWidth H r ≤ sigma → transSine r H sigma s ≤ 1) ∧
      margin r H sigma s = sharpMargin r s + r * s * hes H sigma :=
  capstone_critical_angle_interface

public theorem marginRamp_margin_challenge :
    ∀ (r H sigma gain s0 : Rat) (n : Nat),
      margin r H sigma (marginRamp r H sigma gain s0 n) =
        (1 - gain * effRatio r H sigma) ^ n * margin r H sigma s0 :=
  marginRamp_margin

public theorem marginRamp_feasible_and_attains_tolerance_challenge :
    ∀ {r H sigma gain s0 eps : Rat}
      (_hr : 0 < r) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_gain_pos : 0 < gain * effRatio r H sigma) (_gain_lt : gain * effRatio r H sigma < 1)
      (_start_nonneg : 0 ≤ s0) (_start_below : s0 < critSine r H sigma)
      (_physical : critSine r H sigma ≤ 1) (_eps_pos : 0 < eps),
    (∀ n : Nat, 0 ≤ marginRamp r H sigma gain s0 n ∧
      marginRamp r H sigma gain s0 n < critSine r H sigma ∧
      marginRamp r H sigma gain s0 n ≤ 1)
      ∧ (∀ n : Nat, marginRamp r H sigma gain s0 n < marginRamp r H sigma gain s0 (n + 1))
      ∧ (∃ n : Nat, margin r H sigma (marginRamp r H sigma gain s0 n) < eps) :=
  marginRamp_feasible_and_attains_tolerance
