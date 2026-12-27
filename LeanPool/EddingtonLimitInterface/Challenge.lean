/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.EddingtonLimitInterface.Attainment
public import LeanPool.EddingtonLimitInterface.Basic
public import LeanPool.EddingtonLimitInterface.Evolution
public import LeanPool.EddingtonLimitInterface.Falsification
public import LeanPool.EddingtonLimitInterface.Interval
public import LeanPool.EddingtonLimitInterface.Regimes

open LeanPool.EddingtonLimitInterface

challenge_pair


theorem softening_exact_challenge :
    ∀ {lum k M op H sigma : Rat}
    (_hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma) ,
    0 < soft H sigma ∧ soft H sigma < 1 ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1 ∧ soft H sigma + hesitance H sigma = 1 ∧ margin lum k M op H sigma < sharpMargin lum k M op ∧ margin lum k M op H sigma - sharpMargin lum k M op = -(k * M / op * hesitance H sigma) ∧ margin lum k M op H H = k * M / op / 2 - lum := sorry

theorem margin_ordering_challenge :
    ∀ {lum k M op H s1 s2 r2 op3 : Rat}
    (hk : 0 < k) (hM : 0 < M) (hop : 0 < op)
    (hH : 0 < H) (h1 : 0 ≤ s1) (hwidth : s1 < s2)
    (hr2 : M < r2) (hop3 : op < op3) ,
    soft H s2 < soft H s1 ∧ hesitance H s1 < hesitance H s2 ∧ margin lum k M op H s2 < margin lum k M op H s1 ∧ margin lum k M op H s1 < margin lum k r2 op H s1 ∧ margin lum k M op3 H s1 < margin lum k M op H s1 ∧ (margin lum k M op H s1 = margin lum k M op H s2 ↔ s1 = s2) := sorry

theorem blowout_threshold_exact_challenge :
    ∀ {lum k M op H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma) ,
    (0 < margin lum k M op H sigma ↔ op < critOpacity lum k M H sigma) ∧ (margin lum k M op H sigma = 0 ↔ op = critOpacity lum k M H sigma) ∧ (margin lum k M op H sigma < 0 ↔ critOpacity lum k M H sigma < op) ∧ (0 < margin lum k M op H sigma ↔ critMass lum k op H sigma < M) ∧ (margin lum k M op H sigma < 0 ↔ M < critMass lum k op H sigma) ∧ critOpacity lum k M H sigma < sharpCritOpacity lum k M ∧ lum * op / k < critMass lum k op H sigma ∧ margin lum k M (critOpacity lum k M H sigma) H sigma = 0 := sorry

theorem crit_ratio_exact_challenge :
    ∀ {lum k r1 r2 r3 H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (h1 : 0 < r1)
    (h2 : r1 < r2) (h3 : 0 < r3) (hH : 0 < H)
    (hs : 0 ≤ sigma) ,
    critOpacity lum k r1 H sigma / sharpCritOpacity lum k r1 = soft H sigma ∧ critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma = r1 / r2 ∧ critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma < 1 ∧ (critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma) * (critOpacity lum k r2 H sigma / critOpacity lum k r3 H sigma) * (critOpacity lum k r3 H sigma / critOpacity lum k r1 H sigma) = 1 := sorry

theorem width_identification_challenge :
    ∀ {lum k M H sigma y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hy : y ≠ 0) ,
    recoveredSigma lum k M H (critOpacity lum k M H sigma) = sigma ∧ critOpacity lum k M H (recoveredSigma lum k M H y) = y ∧ recoveredLuminosity k M H sigma (critOpacity lum k M H sigma) = lum ∧ (∀ t : Rat, 0 ≤ t → critOpacity lum k M H t = critOpacity lum k M H sigma → t = sigma) := sorry

theorem crit_threshold_challenge :
    ∀ {lum k M H sigma y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hy : 0 < y) ,
    (y < critOpacity lum k M H sigma ↔ sigma < recoveredSigma lum k M H y) ∧ (critOpacity lum k M H sigma = y ↔ sigma = recoveredSigma lum k M H y) ∧ critOpacity lum k M H (recoveredSigma lum k M H y) = y := sorry

theorem margin_accumulation_exact_challenge :
    ∀ {lum k M op H sigma : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma) ,
    marginSum lum k M op H sigma 0 = 0 ∧ (∀ n : Nat, marginSum lum k M op H sigma (n + 1) = marginSum lum k M op H sigma n + margin lum k M op H sigma) ∧ (∀ n : Nat, 0 < n → marginSum lum k M op H sigma n < (n : Rat) * sharpMargin lum k M op ∧ marginSum lum k M op H sigma n < (n : Rat) * limitTerm k M op H sigma) ∧ (∀ n : Nat, marginSum lum k M op H sigma n - (n : Rat) * sharpMargin lum k M op = -((n : Rat) * (k * M / op * hesitance H sigma))) := sorry

theorem interval_crit_bounds_challenge :
    ∀ {lum k M H sigma lo hi : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hlo : 0 < lo)
    (h1 : lo ≤ critOpacity lum k M H sigma)
    (h2 : critOpacity lum k M H sigma ≤ hi) ,
    recoveredSigma lum k M H hi ≤ sigma ∧ sigma ≤ recoveredSigma lum k M H lo ∧ recoveredSigma lum k M H lo - recoveredSigma lum k M H hi = H * k * M / lum * ((hi - lo) / (lo * hi)) ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ recoveredSigma lum k M H y = recoveredSigma lum k M H lo) ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ recoveredSigma lum k M H y = recoveredSigma lum k M H hi) := sorry

theorem interval_width_bounds_challenge :
    ∀ {lum k M H lo hi : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hlo : 0 ≤ lo) (hhi : lo ≤ hi) ,
    critOpacity lum k M H hi ≤ critOpacity lum k M H lo ∧ (∀ s : Rat, lo ≤ s → s ≤ hi → critOpacity lum k M H hi ≤ critOpacity lum k M H s ∧ critOpacity lum k M H s ≤ critOpacity lum k M H lo) ∧ critOpacity lum k M H lo - critOpacity lum k M H hi = k * M * H / lum * ((hi - lo) / ((H + lo) * (H + hi))) ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi ∧ critOpacity lum k M H s = critOpacity lum k M H lo) ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi ∧ critOpacity lum k M H s = critOpacity lum k M H hi) := sorry

theorem interval_common_width_challenge :
    ∀ {lum k r1 r2 H sigma lo1 hi1 lo2 hi2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (h1 : 0 < r1)
    (h2 : 0 < r2) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (ha1 : lo1 ≤ critOpacity lum k r1 H sigma)
    (hb1 : critOpacity lum k r1 H sigma ≤ hi1)
    (ha2 : lo2 ≤ critOpacity lum k r2 H sigma)
    (hb2 : critOpacity lum k r2 H sigma ≤ hi2) ,
    recoveredSigma lum k r1 H hi1 ≤ sigma ∧ sigma ≤ recoveredSigma lum k r1 H lo1 ∧ recoveredSigma lum k r2 H hi2 ≤ sigma ∧ sigma ≤ recoveredSigma lum k r2 H lo2 ∧ recoveredSigma lum k r1 H hi1 ≤ recoveredSigma lum k r2 H lo2 ∧ recoveredSigma lum k r2 H hi2 ≤ recoveredSigma lum k r1 H lo1 := sorry

theorem evolution_closed_form_challenge :
    ∀ {k M op H sigma target gain x : Rat}
    (h0 : 0 < gain) (h1 : gain ≤ 1)
    (hx : 0 ≤ x) (ht : 0 ≤ target) ,
    (∀ n : Nat, lumIter target gain x n - target = powR (1 - gain) n * (x - target) ∧ lumIter target gain x n = target + powR (1 - gain) n * (x - target) ∧ margin (lumIter target gain x n) k M op H sigma = margin target k M op H sigma - powR (1 - gain) n * (x - target) ∧ 0 ≤ lumIter target gain x n) ∧ (∀ n : Nat, lumIter target gain target n = target) ∧ (margin target k M op H sigma < 0 → ∃ n : Nat, margin (lumIter target gain x n) k M op H sigma < 0) := sorry

theorem deviation_accumulation_challenge :
    ∀ {target gain x : Rat} ,
    devAccum target gain x 0 = 0 ∧ (∀ n : Nat, devAccum target gain x (n + 1) = devAccum target gain x n + (lumIter target gain x n - target)) ∧ (∀ n : Nat, devAccum target gain x n = (x - target) * geomSum (1 - gain) n) ∧ (∀ n : Nat, devAccum target 0 x n = (n : Rat) * (x - target)) := sorry

theorem tolerance_attainment_challenge :
    ∀ {k M op H sigma target gain x eps : Rat}
    (h0 : 0 < gain) (h1 : gain ≤ 1)
    (heps : 0 < eps) ,
    ∃ n : Nat, absR (lumIter target gain x n - target) < eps ∧ absR (margin (lumIter target gain x n) k M op H sigma - margin target k M op H sigma) < eps ∧ ∀ m : Nat, absR (lumIter target gain x (n + m) - target) < eps := sorry

theorem finite_arrival_obstruction_challenge :
    ∀ {target gain x : Rat}
    {n : Nat} (hn : 0 < n) ,
    (lumIter target gain x n = target ↔ gain = 1 ∨ x = target) ∧ lumIter target 1 x 1 = target ∧ lumIter target gain target n = target := sorry

theorem driven_attainment_challenge :
    ∀ {lum k M H target x y : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hH : 0 < H) (hx : x ≠ target) (hy : 0 < y) ,
    (∃ gain : Rat, x + gain * (target - x) = y ∧ ∀ gain2 : Rat, x + gain2 * (target - x) = y → gain2 = gain) ∧ (∃ sigma : Rat, critOpacity lum k M H sigma = y ∧ ∀ sigma2 : Rat, critOpacity lum k M H sigma2 = y → sigma2 = sigma) ∧ (∃ lum2 : Rat, critOpacity lum2 k M H 0 = y ∧ ∀ lum3 : Rat, critOpacity lum3 k M H 0 = y → lum3 = lum2) := sorry

theorem gain_regimes_challenge :
    ∀ {target gain x : Rat} ,
    lumIter target 0 x 1 = x ∧ lumIter target 1 x 1 = target ∧ lumIter target 2 x 1 - target = -(x - target) ∧ (0 < gain → gain < 1 → x ≠ target → absR (lumIter target gain x 1 - target) < absR (x - target)) ∧ (gain < 0 ∨ 2 < gain → x ≠ target → absR (x - target) < absR (lumIter target gain x 1 - target)) := sorry

theorem width_scaling_regimes_challenge :
    ∀ {lum k M op H sigma t : Rat}
    (_hP : 0 < lum) (_hk : 0 < k) (_hr : 0 < M)
    (_hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma)
    (ht : 0 < t) ,
    soft (t * H) (t * sigma) = soft H sigma ∧ hesitance (t * H) (t * sigma) = hesitance H sigma ∧ critOpacity lum k M (t * H) (t * sigma) = critOpacity lum k M H sigma ∧ margin lum k M op H H = k * M / op / 2 - lum ∧ hesitance H sigma < 1 ∧ soft H sigma < H / sigma := sorry

theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat, 0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma → f (critOpacity lum k M H sigma) = sigma) ∧ (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat, 0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma → f (critOpacity lum k M H sigma) = lum) ∧ (¬ ∃ f : Rat → Rat, ∀ lum k M H sigma : Rat, 0 < lum → 0 < k → 0 < M → 0 < H → 0 ≤ sigma → f (critOpacity lum k M H sigma) = M) ∧ (¬ ∃ f : Rat → Rat, ∀ lum k r1 r2 H sigma : Rat, 0 < lum → 0 < k → 0 < r1 → 0 < r2 → 0 < H → 0 ≤ sigma → f (critOpacity lum k r1 H sigma / critOpacity lum k r2 H sigma) = sigma) ∧ (∀ lum k op H : Rat, margin lum k 2 op H H = margin lum k 1 op H 0) := sorry

theorem falsification_kill_criteria_challenge :
    ∀ {lum k M op H s1 s2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (h1 : 0 < s1)
    (hwidth : s1 < s2) ,
    margin lum k M op H s2 < margin lum k M op H s1 ∧ margin lum k M op H s1 < sharpMargin lum k M op ∧ hesitance H s1 < hesitance H s2 ∧ critOpacity lum k M H s1 < sharpCritOpacity lum k M ∧ critOpacity lum k M H s2 < critOpacity lum k M H s1 := sorry

theorem capstone_eddington_limit_interface_challenge :
    ∀ {lum k M op H sigma r2 : Rat}
    (hlum : 0 < lum) (hk : 0 < k) (hM : 0 < M)
    (hop : 0 < op) (hH : 0 < H) (hs : 0 < sigma)
    (hr2 : M < r2) ,
    soft H sigma + hesitance H sigma = 1 ∧ margin lum k M op H sigma < sharpMargin lum k M op ∧ (margin lum k M op H sigma < 0 ↔ critOpacity lum k M H sigma < op) ∧ recoveredSigma lum k M H (critOpacity lum k M H sigma) = sigma ∧ critOpacity lum k M H sigma / critOpacity lum k r2 H sigma < 1 ∧ marginSum lum k M op H sigma 1 - sharpMargin lum k M op = -(k * M / op * hesitance H sigma) := sorry
