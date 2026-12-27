/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DiffusionWidthInterface.Attainment
public import LeanPool.DiffusionWidthInterface.Basic
public import LeanPool.DiffusionWidthInterface.Evolution
public import LeanPool.DiffusionWidthInterface.Falsification
public import LeanPool.DiffusionWidthInterface.Interval
public import LeanPool.DiffusionWidthInterface.Regimes

open LeanPool.DiffusionWidthInterface

challenge_pair

theorem intercept_exact_challenge :
    ∀ {a sigma t : Rat} (_ha : 0 < a) (_ht : 0 < t) (_hs : 0 < sigma) ,
    msd a sigma 0 = sigma * sigma ∧ msd a sigma t - sharpMsd a t = excess sigma ∧ sharpMsd a t < msd a sigma t ∧ (∀ t2 : Rat, msd a sigma t2 - sharpMsd a t2 = excess sigma) ∧ msd a sigma ((sigma * sigma) / a) = 2 * (sigma * sigma) ∧ fracExcess a sigma ((sigma * sigma) / a) = 1 := intercept_exact

theorem readout_ordering_challenge :
    ∀ {a s1 s2 t a2 t2 : Rat} (_ha : 0 < a) (_ht : 0 < t) (_hs1 : 0 ≤ s1) (_hs : s1 < s2) (_ha2 : a < a2) (_ht2 : t < t2) ,
    msd a s1 t < msd a s2 t ∧ msd a s1 t < msd a2 s1 t ∧ msd a s1 t < msd a s1 t2 ∧ (msd a s1 t = msd a s2 t → s1 = s2) ∧ fracExcess a s1 t < fracExcess a s2 t := readout_ordering

theorem target_time_exact_challenge :
    ∀ {a sigma Y : Rat} (_ha : 0 < a) (_hY : sigma * sigma < Y) ,
    0 < critTime a sigma Y ∧ msd a sigma (critTime a sigma Y) = Y ∧ (∀ t : Rat, msd a sigma t < Y ↔ t < critTime a sigma Y) ∧ (∀ t : Rat, msd a sigma t = Y ↔ t = critTime a sigma Y) ∧ (∀ t : Rat, Y < msd a sigma t ↔ critTime a sigma Y < t) := target_time_exact

theorem ratio_closure_exact_challenge :
    ∀ {a sigma t1 t2 t3 : Rat} (_ha : 0 < a) (_hs : 0 < sigma) (_h1 : 0 < t1) (_h12 : t1 < t2) (_h23 : t2 < t3) ,
    1 < msd a sigma t2 / msd a sigma t1 ∧ msd a sigma t2 / msd a sigma t1 < t2 / t1 ∧ (msd a sigma t2 / msd a sigma t1) * (msd a sigma t3 / msd a sigma t2) * (msd a sigma t1 / msd a sigma t3) = 1 ∧ (msd a sigma t3 - msd a sigma t2) / (msd a sigma t2 - msd a sigma t1) = (t3 - t2) / (t2 - t1) ∧ slope (msd a sigma t1) (msd a sigma t2) t1 t2 = slope (msd a sigma t2) (msd a sigma t3) t2 t3 ∧ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = intercept (msd a sigma t2) (msd a sigma t3) t2 t3 := ratio_closure_exact

theorem width_identification_challenge :
    ∀ {a sigma t1 t2 : Rat} (_ha : 0 < a) (_hs : 0 ≤ sigma) (_h1 : 0 < t1) (_h : t1 < t2) ,
    slope (msd a sigma t1) (msd a sigma t2) t1 t2 = a ∧ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = sigma * sigma ∧ 0 ≤ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 ∧ (∀ t : Rat, intercept (msd a sigma t1) (msd a sigma t2) t1 t2 + slope (msd a sigma t1) (msd a sigma t2) t1 t2 * t = msd a sigma t) ∧ recoveredCoeff sigma t1 (msd a sigma t1) = a := width_identification

theorem readout_threshold_challenge :
    ∀ {a sigma t Y : Rat} (_ha : 0 < a) (_ht : 0 < t) (_hs : 0 ≤ sigma) ,
    (msd a sigma t < Y ↔ sigma * sigma < Y - a * t) ∧ (msd a sigma t = Y ↔ sigma * sigma = Y - a * t) ∧ (Y < msd a sigma t ↔ Y - a * t < sigma * sigma) ∧ (msd a sigma t < Y ↔ t < critTime a sigma Y) := readout_threshold

theorem accumulation_exact_challenge :
    ∀ {a sigma h : Rat} (_ha : 0 < a) (_hh : 0 < h) (_hs : 0 < sigma) ,
    walkSum a sigma h 0 = 0 ∧ (∀ n : Nat, walkSum a sigma h (n + 1) = walkSum a sigma h n + walk a sigma h n) ∧ (∀ n : Nat, 2 * walkSum a sigma h n = 2 * (n : Rat) * (sigma * sigma) + a * h * (n : Rat) * ((n : Rat) - 1)) ∧ (∀ n : Nat, walkSum a sigma h n - walkSum a 0 h n = (n : Rat) * (sigma * sigma)) ∧ (∀ n : Nat, 0 < n → walkSum a 0 h n < walkSum a sigma h n) := accumulation_exact

theorem interval_readout_bounds_challenge :
    ∀ {a sigma t lo hi : Rat} (_h1 : lo ≤ msd a sigma t) (_h2 : msd a sigma t ≤ hi) ,
    lo - a * t ≤ sigma * sigma ∧ sigma * sigma ≤ hi - a * t ∧ (hi - a * t) - (lo - a * t) = hi - lo ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = lo - a * t) ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = hi - a * t) := interval_readout_bounds

theorem interval_width_bounds_challenge :
    ∀ {a lo hi t s : Rat} (_hlo : 0 ≤ lo) (_hhi : lo ≤ hi) (_hs1 : lo ≤ s) (_hs2 : s ≤ hi) ,
    msd a lo t ≤ msd a s t ∧ msd a s t ≤ msd a hi t ∧ msd a hi t - msd a lo t = hi * hi - lo * lo ∧ (∃ x : Rat, lo ≤ x ∧ x ≤ hi ∧ msd a x t = msd a lo t) ∧ (∃ x : Rat, lo ≤ x ∧ x ≤ hi ∧ msd a x t = msd a hi t) := interval_width_bounds

theorem interval_common_width_challenge :
    ∀ {a sigma t1 t2 lo1 hi1 lo2 hi2 : Rat} (_ha1 : lo1 ≤ msd a sigma t1) (_ha2 : msd a sigma t1 ≤ hi1) (_hb1 : lo2 ≤ msd a sigma t2) (_hb2 : msd a sigma t2 ≤ hi2) ,
    lo1 - a * t1 ≤ sigma * sigma ∧ sigma * sigma ≤ hi1 - a * t1 ∧ lo2 - a * t2 ≤ sigma * sigma ∧ sigma * sigma ≤ hi2 - a * t2 ∧ ¬ (hi1 - a * t1 < lo2 - a * t2) ∧ ¬ (hi2 - a * t2 < lo1 - a * t1) := interval_common_width

theorem evolution_closed_form_challenge :
    ∀ {a sigma h Y : Rat} (_ha : 0 < a) (_hh : 0 < h) (_hs : 0 ≤ sigma) ,
    (∀ n : Nat, walk a sigma h n = sigma * sigma + (n : Rat) * (a * h)) ∧ (∀ n : Nat, walk a sigma h n < walk a sigma h (n + 1)) ∧ (∀ n : Nat, sigma * sigma ≤ walk a sigma h n) ∧ (∃ n : Nat, Y < walk a sigma h n) ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n → Y < walk a sigma h n) ∧ (∀ n : Nat, walk a sigma h n = msd a sigma ((n : Rat) * h)) := evolution_closed_form

theorem deviation_accumulation_challenge :
    ∀ {a sigma h : Rat} (_ha : 0 < a) (_hh : 0 < h) (_hs : 0 < sigma) ,
    (∀ n : Nat, walkSum a sigma h n - walkSum a 0 h n = (n : Rat) * (sigma * sigma)) ∧ (∀ n : Nat, 0 ≤ walkSum a sigma h n) ∧ (∀ n : Nat, walkSum a sigma h n ≤ walkSum a sigma h (n + 1)) ∧ (∀ n : Nat, 0 < n → walkSum a 0 h n < walkSum a sigma h n) ∧ walkSum a sigma h 0 = 0 := deviation_accumulation

theorem tolerance_attainment_challenge :
    ∀ {a sigma eps Y : Rat} (_ha : 0 < a) (_he : 0 < eps) (_hs : 0 ≤ sigma) ,
    (∃ t : Rat, 0 < t ∧ fracExcess a sigma t < eps) ∧ (∃ t : Rat, 0 < t ∧ Y < msd a sigma t) ∧ (∀ t1 t2 : Rat, 0 < t1 → t1 < t2 → 0 < sigma → fracExcess a sigma t2 < fracExcess a sigma t1) := tolerance_attainment

theorem finite_arrival_obstruction_challenge :
    ∀ {a sigma h Y : Rat} (_ha : 0 < a) (_hh : 0 < h) (_hs : 0 < sigma) (_hY : Y < sigma * sigma) ,
    (∀ n : Nat, walk a sigma h n = Y ↔ (n : Rat) * (a * h) = Y - sigma * sigma) ∧ (∀ n : Nat, walk a sigma h n ≠ Y) ∧ walk a sigma h 0 = sigma * sigma ∧ (∀ n : Nat, 0 < n → sigma * sigma < walk a sigma h n) := finite_arrival_obstruction

theorem driven_attainment_challenge :
    ∀ {a sigma t Y : Rat} (_ha : 0 < a) (_ht : 0 < t) (_hs : 0 ≤ sigma) (_hY : sigma * sigma < Y) ,
    msd (recoveredCoeff sigma t Y) sigma t = Y ∧ 0 < recoveredCoeff sigma t Y ∧ msd a sigma (critTime a sigma Y) = Y ∧ (∀ a1 a2 : Rat, msd a1 sigma t = Y → msd a2 sigma t = Y → a1 = a2) ∧ (∀ t1 t2 : Rat, msd a sigma t1 = Y → msd a sigma t2 = Y → t1 = t2) ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → 0 ≤ s2 → msd a s1 t = Y → msd a s2 t = Y → s1 = s2) := driven_attainment

theorem step_regimes_challenge :
    ∀ {a sigma h : Rat} (_ha : 0 < a) (_hh : 0 < h) (_hs : 0 < sigma) ,
    (∀ n : Nat, walk a 0 h n = (n : Rat) * (a * h)) ∧ (∀ n : Nat, walk a sigma 0 n = sigma * sigma) ∧ (∀ n : Nat, walk a sigma h n < walk a sigma h (n + 1)) ∧ (∀ n : Nat, walk a sigma h (n + 1) - walk a sigma h n = a * h) ∧ 0 < a * h := step_regimes

theorem width_scaling_regimes_challenge :
    ∀ {a sigma t lam h : Rat} (_ha : 0 < a) (_ht : 0 < t) (_hs : 0 < sigma) (_hl : 0 < lam) ,
    msd (a / lam) sigma (lam * t) = msd a sigma t ∧ excess (lam * sigma) = lam * lam * excess sigma ∧ fracExcess a sigma (lam * t) = fracExcess a sigma t / lam ∧ (∀ n : Nat, walk (a / lam) sigma (lam * h) n = walk a sigma h n) ∧ sharpMsd a t < msd a sigma t := width_scaling_regimes

theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ a sigma t : Rat, 0 < a → 0 ≤ sigma → 0 < t → f (msd a sigma t) = sigma) ∧ (¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat, t1 < t2 → f (slope (msd a sigma t1) (msd a sigma t2) t1 t2) = sigma) ∧ (∀ a sigma t : Rat, msd a (-sigma) t = msd a sigma t) ∧ (¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat, t1 < t2 → f (intercept (msd a sigma t1) (msd a sigma t2) t1 t2) = a) ∧ (¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat, 0 < a → 0 ≤ sigma → 0 < t1 → t1 < t2 → f (msd a sigma t2 / msd a sigma t1) = sigma) := degeneracy_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {a sigma t1 t2 t3 : Rat} (_ha : 0 < a) (_hs : 0 < sigma) (_h1 : 0 < t1) (_h12 : t1 < t2) (_h23 : t2 < t3) ,
    (∀ t : Rat, msd a sigma t - sharpMsd a t = excess sigma) ∧ slope (msd a sigma t1) (msd a sigma t2) t1 t2 = slope (msd a sigma t2) (msd a sigma t3) t2 t3 ∧ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = intercept (msd a sigma t2) (msd a sigma t3) t2 t3 ∧ (msd a sigma t3 - msd a sigma t1) * (t2 - t1) = (msd a sigma t2 - msd a sigma t1) * (t3 - t1) ∧ 0 ≤ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 ∧ msd a sigma t2 / msd a sigma t1 < t2 / t1 ∧ 1 < msd a sigma t2 / msd a sigma t1 := falsification_kill_criteria

theorem capstone_diffusion_width_interface_challenge :
    ∀ {a sigma t1 t2 Y : Rat} (_ha : 0 < a) (_hs : 0 < sigma) (_h1 : 0 < t1) (_h12 : t1 < t2) ,
    sharpMsd a t1 < msd a sigma t1 ∧ slope (msd a sigma t1) (msd a sigma t2) t1 t2 = a ∧ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = sigma * sigma ∧ (∃ n : Nat, Y < walk a sigma t1 n) ∧ (∀ t : Rat, msd a sigma t - sharpMsd a t = excess sigma) := capstone_diffusion_width_interface
