/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/
module

meta import LeanPoolLinters.Challenge

public import LeanPool.LangmuirAdsorptionInterface.Attainment
public import LeanPool.LangmuirAdsorptionInterface.Basic
public import LeanPool.LangmuirAdsorptionInterface.Evolution
public import LeanPool.LangmuirAdsorptionInterface.Falsification
public import LeanPool.LangmuirAdsorptionInterface.Interval
public import LeanPool.LangmuirAdsorptionInterface.Regimes

open LeanPool.LangmuirAdsorptionInterface

challenge_pair

public theorem coverage_profile_exact_challenge :
    ∀ {H sigma a b : Rat}
    (_hH : 0 < H) (_hs : 0 < sigma) (_ha : 0 < a)
    (_hb : 0 < b),
    0 < cover1 H sigma a b
      ∧ cover1 H sigma a b < 1
      ∧ 0 < cover2 H sigma a b
      ∧ cover2 H sigma a b < 1
      ∧ 0 < emptyShare H sigma a b
      ∧ emptyShare H sigma a b < 1
      ∧ 0 < totalCover H sigma a b
      ∧ totalCover H sigma a b < 1
      ∧ cover1 H sigma a b + cover2 H sigma a b
          + emptyShare H sigma a b = 1
      ∧ totalCover H sigma a b
          = cover1 H sigma a b
            + cover2 H sigma a b
      ∧ cover1 H sigma a b < sharp1 a b
      ∧ totalCover H sigma a b < sharpTotal a b
      ∧ sharpEmpty a b < emptyShare H sigma a b :=
  coverage_profile_exact

public theorem half_coverage_threshold_challenge :
    ∀ {H sigma a b : Rat}
    (_hH : 0 < H) (_hs : 0 < sigma) (_ha : 0 < a)
    (_hb : 0 < b),
    (totalCover H sigma a b = 1 / 2
      ↔ sigma = H * (a + b - 1))
      ∧ (totalCover H sigma a b < 1 / 2
        ↔ H * (a + b - 1) < sigma)
      ∧ (1 / 2 < totalCover H sigma a b
        ↔ sigma < H * (a + b - 1))
      ∧ (emptyShare H sigma a b = 1 / 2
        ↔ sigma = H * (a + b - 1))
      ∧ (cover1 H sigma a b = cover2 H sigma a b
        ↔ a = b)
      ∧ (cover1 H sigma a b < cover2 H sigma a b
        ↔ a < b) :=
  half_coverage_threshold

public theorem selectivity_exact_challenge :
    ∀ {H sigma a b : Rat}
    (_hH : 0 < H) (_hs : 0 < sigma) (_ha : 0 < a)
    (_hb : 0 < b),
    cover1 H sigma a b / cover2 H sigma a b
        = selectivity a b
      ∧ (∀ s2 : Rat, 0 < s2 →
          cover1 H sigma a b / cover2 H sigma a b
            = cover1 H s2 a b / cover2 H s2 a b)
      ∧ cover1 H sigma a b / totalCover H sigma a b
          = a / (a + b)
      ∧ cover2 H sigma a b / totalCover H sigma a b
          = b / (a + b)
      ∧ (cover1 H sigma a b < cover2 H sigma a b
          ↔ a < b) :=
  selectivity_exact

public theorem cross_readout_consistency_challenge :
    ∀ {H sigma a b : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
    (_ha : 0 < a) (_hb : 0 < b),
    recWidth H (a + b) (emptyShare H sigma a b)
        = sigma
      ∧ recSoft (a + b) (emptyShare H sigma a b)
          = soft H sigma
      ∧ recLoad H sigma (emptyShare H sigma a b)
          = a + b
      ∧ totalCover H sigma a b
          / emptyShare H sigma a b
          = H * (a + b) / (H + sigma)
      ∧ cover1 H sigma a b / emptyShare H sigma a b
          = H * a / (H + sigma)
      ∧ cover2 H sigma a b / emptyShare H sigma a b
          = H * b / (H + sigma) :=
  cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {H a b : Rat}
    (_hH : 0 < H) (_ha : 0 < a) (_hb : 0 < b),
    (∀ s1 s2 : Rat, 0 < s1 → 0 < s2 →
      emptyShare H s1 a b = emptyShare H s2 a b
        → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → 0 < s2 →
          totalCover H s1 a b = totalCover H s2 a b
            → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → 0 < s2 →
          cover1 H s1 a b = cover1 H s2 a b
            → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 →
          cover1 H s2 a b < cover1 H s1 a b)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 →
          totalCover H s2 a b
            < totalCover H s1 a b)
      ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 →
          emptyShare H s1 a b
            < emptyShare H s2 a b) :=
  width_identification

public theorem monotonicity_exact_challenge :
    ∀ {H sigma a b : Rat}
    (_hH : 0 < H) (_hs : 0 < sigma) (_ha : 0 < a)
    (_hb : 0 < b),
    (∀ H2 : Rat, H < H2 →
      totalCover H sigma a b
        < totalCover H2 sigma a b)
      ∧ (∀ H2 : Rat, H < H2 →
          emptyShare H2 sigma a b
            < emptyShare H sigma a b)
      ∧ (∀ a2 : Rat, a < a2 →
          cover1 H sigma a b
            < cover1 H sigma a2 b)
      ∧ (∀ a2 : Rat, a < a2 →
          cover2 H sigma a2 b
            < cover2 H sigma a b)
      ∧ (∀ a2 : Rat, a < a2 →
          totalCover H sigma a b
            < totalCover H sigma a2 b)
      ∧ (∀ a2 : Rat, a < a2 →
          emptyShare H sigma a2 b
            < emptyShare H sigma a b) :=
  monotonicity_exact

public theorem interval_readout_bounds_challenge :
    ∀ {H sigma a b e1 e2 : Rat} (_hH : 0 < H)
    (_hs : 0 < sigma) (_ha : 0 < a) (_hb : 0 < b)
    (_he1 : sharpEmpty a b < e1)
    (_hlo : e1 ≤ emptyShare H sigma a b)
    (_hhi : emptyShare H sigma a b ≤ e2)
    (_he2 : e2 < 1),
    recWidth H (a + b) e1 ≤ sigma
      ∧ sigma ≤ recWidth H (a + b) e2
      ∧ recWidth H (a + b) e2
          - recWidth H (a + b) e1
          = H * (a + b) * (e2 - e1)
            / ((1 - e1) * (1 - e2))
      ∧ emptyShare H (recWidth H (a + b) e1) a b
          = e1
      ∧ emptyShare H (recWidth H (a + b) e2) a b
          = e2 :=
  interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {H s1 s2 a b : Rat} (_hH : 0 < H) (_hs1 : 0 < s1)
    (_ha : 0 < a) (_hb : 0 < b),
    (∀ s : Rat, s1 ≤ s → s ≤ s2 →
      cover1 H s2 a b ≤ cover1 H s a b
        ∧ cover1 H s a b ≤ cover1 H s1 a b
        ∧ cover2 H s2 a b ≤ cover2 H s a b
        ∧ cover2 H s a b ≤ cover2 H s1 a b
        ∧ totalCover H s2 a b ≤ totalCover H s a b
        ∧ totalCover H s a b ≤ totalCover H s1 a b
        ∧ emptyShare H s1 a b ≤ emptyShare H s a b
        ∧ emptyShare H s a b ≤ emptyShare H s2 a b
        ∧ cover1 H s a b / cover2 H s a b
            = selectivity a b) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {H sigma a b c d e1 e2 f1 f2 : Rat} (_hH : 0 < H)
    (_hs : 0 ≤ sigma) (_ha : 0 < a) (_hb : 0 < b)
    (_hc : 0 < c) (_hd : 0 < d)
    (_hlo : e1 ≤ emptyShare H sigma a b)
    (_hhi : emptyShare H sigma a b ≤ e2)
    (_he2 : e2 < 1)
    (_glo : f1 ≤ emptyShare H sigma c d)
    (_ghi : emptyShare H sigma c d ≤ f2)
    (_hf2 : f2 < 1),
    ¬ recWidth H (a + b) e2
        < recWidth H (c + d) f1
      ∧ ¬ recWidth H (c + d) f2
          < recWidth H (a + b) e1
      ∧ recWidth H (a + b) e1 ≤ sigma
      ∧ sigma ≤ recWidth H (a + b) e2
      ∧ recWidth H (c + d) f1 ≤ sigma
      ∧ sigma ≤ recWidth H (c + d) f2 :=
  interval_common_width

public theorem interval_common_width_iff_challenge :
    ∀ {H a b c d e1 e2 f1 f2 : Rat}
      (_hH : 0 < H) (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c) (_hd : 0 < d)
      (_he1 : e1 < 1) (_he2 : e2 < 1) (_hf1 : f1 < 1) (_hf2 : f2 < 1),
    let lower := max 0 (max (recWidth H (a + b) e1) (recWidth H (c + d) f1))
    let upper := min (recWidth H (a + b) e2) (recWidth H (c + d) f2)
    (∀ sigma : Rat, (0 ≤ sigma ∧ emptyShareInBand H sigma a b e1 e2 ∧
      emptyShareInBand H sigma c d f1 f2) ↔ (lower ≤ sigma ∧ sigma ≤ upper)) ∧
    ((∃ sigma : Rat, 0 ≤ sigma ∧ emptyShareInBand H sigma a b e1 e2 ∧
      emptyShareInBand H sigma c d f1 f2) ↔ lower ≤ upper) :=
  interval_common_width_iff

public theorem calibrated_load_width_recovery_challenge :
    ∀ {H sigma a b increment : Rat}
    (_scalePositive : 0 < H) (_widthNonnegative : 0 ≤ sigma)
    (_firstPositive : 0 < a) (_secondPositive : 0 < b) (_incrementPositive : 0 < increment),
    let baseline := emptyOdds (emptyShare H sigma a b)
    let change := emptyOdds (emptyShare H sigma (a + increment) b) - baseline
    0 < change ∧ change ≤ increment ∧
      sigma = H * (increment / change - 1) ∧ a + b = increment * baseline / change :=
  calibrated_load_width_recovery

public theorem calibrated_load_width_band_iff_challenge :
    ∀ {H sigma increment total lower upper raisedLower
    raisedUpper : Rat}
    (_scalePositive : 0 < H) (_widthNonnegative : 0 ≤ sigma)
    (_incrementPositive : 0 < increment) (_lowerPositive : 0 < lower)
    (_lowerLeUpper : lower ≤ upper) (_upperLtOne : upper < 1)
    (_raisedLowerPositive : 0 < raisedLower) (_raisedLowerLeUpper : raisedLower ≤ raisedUpper),
    let factor := soft H sigma
    (∃ a b : Rat, 0 < a ∧ 0 < b ∧ a + b = total ∧
      emptyShareInBand H sigma a b lower upper ∧
      emptyShareInBand H sigma (a + increment) b raisedLower raisedUpper) ↔
    max (emptyOdds upper) (emptyOdds raisedUpper - factor * increment) ≤ factor * total ∧
      factor * total ≤ min (emptyOdds lower) (emptyOdds raisedLower - factor * increment) :=
  calibrated_load_width_band_iff

public theorem calibrated_width_band_iff_challenge :
    ∀ {H sigma increment lower upper raisedLower
    raisedUpper : Rat}
    (_scalePositive : 0 < H) (_widthNonnegative : 0 ≤ sigma)
    (_incrementPositive : 0 < increment) (_lowerPositive : 0 < lower)
    (_lowerLeUpper : lower ≤ upper) (_upperLtOne : upper < 1)
    (_raisedLowerPositive : 0 < raisedLower) (_raisedLowerLeUpper : raisedLower ≤ raisedUpper),
    let shift := soft H sigma * increment
    (∃ a b : Rat, 0 < a ∧ 0 < b ∧ emptyShareInBand H sigma a b lower upper ∧
      emptyShareInBand H sigma (a + increment) b raisedLower raisedUpper) ↔
    emptyOdds raisedUpper - emptyOdds lower ≤ shift ∧
      shift ≤ emptyOdds raisedLower - emptyOdds upper :=
  calibrated_width_band_iff

public theorem displacement_evolution_challenge :
    ∀ {H sigma a b d : Rat} (_hH : 0 < H)
    (_hs : 0 < sigma) (_ha : 0 < a) (_hb : 0 < b)
    (_hd : 0 < d),
    (∀ n : Nat,
      cover2 H sigma (loadRamp a d (n + 1)) b
          < cover2 H sigma (loadRamp a d n) b
        ∧ cover1 H sigma (loadRamp a d n) b
            < cover1 H sigma (loadRamp a d (n + 1)) b
        ∧ totalCover H sigma (loadRamp a d n) b
            < totalCover H sigma
                (loadRamp a d (n + 1)) b
        ∧ emptyShare H sigma
              (loadRamp a d (n + 1)) b
            < emptyShare H sigma (loadRamp a d n) b)
      ∧ (∀ m n : Nat, m ≤ n →
          cover2 H sigma (loadRamp a d n) b
            ≤ cover2 H sigma (loadRamp a d m) b
            ∧ cover1 H sigma (loadRamp a d m) b
                ≤ cover1 H sigma (loadRamp a d n) b
            ∧ totalCover H sigma (loadRamp a d m) b
                ≤ totalCover H sigma
                    (loadRamp a d n) b)
      ∧ (∀ n : Nat,
          cover1 H sigma (loadRamp a d n) b
            + cover2 H sigma (loadRamp a d n) b
            + emptyShare H sigma (loadRamp a d n) b
            = 1
            ∧ cover1 H sigma (loadRamp a d n) b
                / cover2 H sigma (loadRamp a d n) b
                = loadRamp a d n / b) :=
  displacement_evolution

public theorem crossing_evolution_challenge :
    ∀ {H sigma a b d : Rat} (_hH : 0 < H)
    (_hs : 0 < sigma) (_ha : 0 < a) (_hb : 0 < b)
    (_hd : 0 < d),
    (∃ n : Nat,
      totalCover H (widthRamp sigma d n) a b < 1 / 2
        ∧ ∀ m : Nat, n ≤ m →
            totalCover H (widthRamp sigma d m) a b
              < 1 / 2)
      ∧ (∃ n : Nat,
          1 / 2 < totalCover H sigma
              (loadRamp a d n) b
            ∧ ∀ m : Nat, n ≤ m →
                1 / 2 < totalCover H sigma
                  (loadRamp a d m) b)
      ∧ (∀ t : Rat, t < 1 → ∃ n : Nat,
          t < cover1 H sigma (loadRamp a d n) b)
      ∧ (∀ eps : Rat, 0 < eps → ∃ n : Nat,
          cover2 H sigma (loadRamp a d n) b
            < eps) :=
  crossing_evolution

public theorem accumulation_exact_challenge :
    ∀ {H sigma a b d : Rat}
    (_hH : 0 < H) (_hs : 0 < sigma) (_ha : 0 < a)
    (_hb : 0 < b) (_hd : 0 < d),
    (∀ n : Nat,
      accumTotal H sigma a b d (n + 1)
        = accumTotal H sigma a b d n
          + totalCover H sigma (loadRamp a d n) b)
      ∧ (∀ n : Nat,
          (n : Rat) * totalCover H sigma a b
              ≤ accumTotal H sigma a b d n
            ∧ accumTotal H sigma a b d n ≤ n
            ∧ 0 ≤ accumTotal H sigma a b d n)
      ∧ (∀ n : Nat,
          accumTotal H sigma a b d n
            ≤ accumTotal H sigma a b d (n + 1))
      ∧ accumTotal H sigma a b d 0 = 0 :=
  accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {H a b : Rat}
    (_hH : 0 < H) (_ha : 0 < a) (_hb : 0 < b),
    (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
      ∧ totalCover H s a b < eps)
      ∧ (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
          ∧ cover1 H s a b < eps)
      ∧ (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
          ∧ 1 - eps < emptyShare H s a b)
      ∧ (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
          ∧ sharpTotal a b - eps
              < totalCover H s a b) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {H sigma a b : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
    (_ha : 0 < a) (_hb : 0 < b),
    emptyShare H sigma a b ≠ 0
      ∧ totalCover H sigma a b ≠ 1
      ∧ cover1 H sigma a b ≠ sharp1 a b
      ∧ totalCover H sigma a b ≠ sharpTotal a b
      ∧ emptyShare H sigma a b ≠ sharpEmpty a b
      ∧ cover1 H sigma a b ≠ 0
      ∧ cover2 H sigma a b ≠ 0 :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {H a b : Rat}
    (_hH : 0 < H) (_ha : 0 < a) (_hb : 0 < b),
    (∀ t : Rat, 0 < t → t < sharpTotal a b →
      ∃ s : Rat, 0 < s ∧ totalCover H s a b = t
        ∧ ∀ s2 : Rat, 0 < s2 →
            totalCover H s2 a b = t → s2 = s)
      ∧ (∀ e : Rat, sharpEmpty a b < e → e < 1 →
          ∃ s : Rat, 0 < s ∧ emptyShare H s a b = e
            ∧ ∀ s2 : Rat, 0 < s2 →
                emptyShare H s2 a b = e → s2 = s)
      ∧ (∀ t : Rat, 0 < t → t < sharp1 a b →
          ∃ s : Rat, 0 < s ∧ cover1 H s a b = t
            ∧ ∀ s2 : Rat, 0 < s2 →
                cover1 H s2 a b = t → s2 = s) :=
  driven_attainment

public theorem width_regimes_challenge :
    ∀ {H a b : Rat} (_hH : 0 < H)
    (_ha : 0 < a) (_hb : 0 < b),
    (cover1 H 0 a b = sharp1 a b
      ∧ emptyShare H 0 a b = sharpEmpty a b
      ∧ totalCover H 0 a b = sharpTotal a b
      ∧ soft H 0 = 1)
      ∧ (soft H H = 1 / 2
          ∧ cover1 H H a b = a / (2 + a + b)
          ∧ emptyShare H H a b = 2 / (2 + a + b)
          ∧ totalCover H H a b
              = (a + b) / (2 + a + b))
      ∧ (∀ sigma : Rat, 0 < sigma →
          cover2 H sigma a 0 = 0
            ∧ cover1 H sigma a 0
                + emptyShare H sigma a 0 = 1)
      ∧ (∀ sigma : Rat, 0 < sigma →
          totalCover H sigma a b
            < H * (a + b) / sigma) :=
  width_regimes

public theorem scaling_regimes_challenge :
    ∀ {H sigma a b : Rat}
    (_hH : 0 < H) (_hs : 0 < sigma) (_ha : 0 < a)
    (_hb : 0 < b),
    (∀ c : Rat, 0 < c →
      cover1 (c * H) (c * sigma) a b
          = cover1 H sigma a b
        ∧ emptyShare (c * H) (c * sigma) a b
            = emptyShare H sigma a b
        ∧ totalCover (c * H) (c * sigma) a b
            = totalCover H sigma a b
        ∧ soft (c * H) (c * sigma) = soft H sigma)
      ∧ (∀ K P c : Rat, c ≠ 0 →
          load (c * K) (P / c) = load K P)
      ∧ (∀ c : Rat, 0 < c →
          selectivity (c * a) (c * b)
            = selectivity a b)
      ∧ (∀ L e c : Rat,
          recWidth (c * H) L e
            = c * recWidth H L e) :=
  scaling_regimes

public theorem degeneracy_obstruction_challenge :
    ∀ {H a b : Rat}
    (_hH : 0 < H) (_ha : 0 < a) (_hb : 0 < b),
    (¬ ∃ f : Rat → Rat, ∀ sigma : Rat, 0 < sigma →
        f (cover1 H sigma a b
          / cover2 H sigma a b) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ H sigma a b : Rat,
          0 < H → 0 < sigma → 0 < a → 0 < b →
          f (cover1 H sigma a b) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ H sigma a b : Rat,
          0 < H → 0 < sigma → 0 < a → 0 < b →
          f (emptyShare H sigma a b) = sigma) :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {H sigma a b : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
    (_ha : 0 < a) (_hb : 0 < b),
    (cover1 H sigma a b + cover2 H sigma a b
        + emptyShare H sigma a b = 1)
      ∧ (cover1 H sigma a b / cover2 H sigma a b
          = a / b)
      ∧ (totalCover H sigma a b < sharpTotal a b)
      ∧ (sharpEmpty a b < emptyShare H sigma a b)
      ∧ (∀ d : Rat, 0 < d →
          cover2 H sigma (a + d) b
            < cover2 H sigma a b)
      ∧ ((totalCover H sigma a b = 1 / 2)
          ↔ sigma = H * (a + b - 1))
      ∧ (∀ e : Rat, emptyShare H sigma a b = e →
          recWidth H (a + b) e = sigma) :=
  falsification_kill_criteria

public theorem capstone_langmuir_adsorption_interface_challenge :
    ∀ {H sigma a b : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
    (_ha : 0 < a) (_hb : 0 < b),
    (cover1 H sigma a b + cover2 H sigma a b
        + emptyShare H sigma a b = 1
      ∧ cover1 H sigma a b / cover2 H sigma a b
          = a / b
      ∧ totalCover H sigma a b < sharpTotal a b)
      ∧ ((totalCover H sigma a b = 1 / 2)
          ↔ sigma = H * (a + b - 1))
      ∧ (∀ d : Rat, 0 < d →
          cover2 H sigma (a + d) b
            < cover2 H sigma a b
            ∧ cover1 H sigma a b
                < cover1 H sigma (a + d) b)
      ∧ (¬ ∃ f : Rat → Rat, ∀ s : Rat, 0 < s →
          f (cover1 H s a b / cover2 H s a b) = s)
      ∧ (∀ t : Rat, 0 < t → t < sharpTotal a b →
          ∃ s : Rat, 0 < s
            ∧ totalCover H s a b = t
            ∧ ∀ s2 : Rat, 0 < s2 →
                totalCover H s2 a b = t → s2 = s) :=
  capstone_langmuir_adsorption_interface
