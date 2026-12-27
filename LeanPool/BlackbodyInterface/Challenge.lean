/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.BlackbodyInterface.Attainment
public import LeanPool.BlackbodyInterface.Basic
public import LeanPool.BlackbodyInterface.Evolution
public import LeanPool.BlackbodyInterface.Falsification
public import LeanPool.BlackbodyInterface.Interval
public import LeanPool.BlackbodyInterface.Regimes

open LeanPool.BlackbodyInterface

challenge_pair


theorem softening_exact_challenge :
    ∀ {T H sigma : Rat} (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) ,
    soften H sigma + hesitance H sigma = 1
      ∧ 0 < soften H sigma ∧ soften H sigma < 1
      ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1
      ∧ soften H H = 1 / 2 ∧ hesitance H H = 1 / 2
      ∧ effTemp T H sigma < T
      ∧ effTemp T H sigma
        = T - T * hesitance H sigma
      ∧ 0 < T * hesitance H sigma := sorry

theorem flux_exact_challenge :
    ∀ {a T H sigma : Rat} (ha : 0 < a) (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) ,
    0 < flux a T H sigma
      ∧ flux a T H sigma < sharpFlux a T
      ∧ flux a T H sigma / sharpFlux a T
        = quartic (soften H sigma)
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ sharpFlux a T - flux a T H sigma
        = sharpFlux a T
          * (1 - quartic (soften H sigma))
      ∧ flux a T H sigma / a
        = quartic (effTemp T H sigma) := sorry

theorem peak_exact_challenge :
    ∀ {b T H sigma : Rat} (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) ,
    0 < peak b T H sigma
      ∧ sharpPeak b T < peak b T H sigma
      ∧ peak b T H sigma
        = sharpPeak b T / soften H sigma
      ∧ peak b T H H = 2 * sharpPeak b T
      ∧ peak b T H sigma * effTemp T H sigma = b
      ∧ recoveredTemp b (peak b T H sigma)
        = effTemp T H sigma := sorry

theorem cross_readout_invariant_challenge :
    ∀ {a b T H sigma : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) ,
    flux a T H sigma * quartic (peak b T H sigma)
      = a * quartic b
      ∧ sharpFlux a T * quartic (sharpPeak b T)
        = a * quartic b
      ∧ quartic (recoveredTemp b (peak b T H sigma))
        = flux a T H sigma / a
      ∧ (∀ lam : Rat, 0 < lam →
          recoveredTemp b lam ≠ effTemp T H sigma →
          quartic (recoveredTemp b lam)
            ≠ flux a T H sigma / a) := sorry

theorem readout_ordering_challenge :
    ∀ {a b T H s1 s2 : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs1 : 0 ≤ s1) (h : s1 < s2) ,
    flux a T H s2 < flux a T H s1
      ∧ peak b T H s1 < peak b T H s2
      ∧ effTemp T H s2 < effTemp T H s1
      ∧ (flux a T H s1 = flux a T H s2 → s1 = s2)
      ∧ (peak b T H s1 = peak b T H s2 → s1 = s2) := sorry

theorem width_identification_challenge :
    ∀ {a b T H sigma : Rat} (_ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) ,
    recoveredWidth T H (effTemp T H sigma) = sigma
      ∧ recoveredWidthFromPeak T H b
          (peak b T H sigma) = sigma
      ∧ 0 < effTemp T H sigma
      ∧ effTemp T H sigma ≤ T
      ∧ (∀ e : Rat, 0 < e → e ≤ T →
          effTemp T H (recoveredWidth T H e) = e
          ∧ 0 ≤ recoveredWidth T H e) := sorry

theorem readout_threshold_challenge :
    ∀ {a b T H sigma e lam : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) (hlam : 0 < lam) ,
    (flux a T H sigma < a * quartic e
      ↔ effTemp T H sigma < e)
      ∧ (flux a T H sigma = a * quartic e
        ↔ effTemp T H sigma = e)
      ∧ (peak b T H sigma < lam
        ↔ b / lam < effTemp T H sigma)
      ∧ (lam < peak b T H sigma
        ↔ effTemp T H sigma < b / lam)
      ∧ (effTemp T H sigma < e
        ↔ recoveredWidth T H e < sigma) := sorry

theorem interval_readout_bounds_challenge :
    ∀ {T H sigma lo hi : Rat} (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) (hlo : 0 < lo) (h1 : lo ≤ effTemp T H sigma) (h2 : effTemp T H sigma ≤ hi) (hloT : lo ≤ T) (hhiT : hi ≤ T) ,
    recoveredWidth T H hi ≤ sigma
      ∧ sigma ≤ recoveredWidth T H lo
      ∧ recoveredWidth T H lo - recoveredWidth T H hi
        = H * T * (hi - lo) / (lo * hi)
      ∧ effTemp T H (recoveredWidth T H lo) = lo
      ∧ effTemp T H (recoveredWidth T H hi) = hi := sorry

theorem interval_width_bounds_challenge :
    ∀ {a b T H sigma slo shi : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hslo : 0 ≤ slo) (h1 : slo ≤ sigma) (h2 : sigma ≤ shi) ,
    flux a T H shi ≤ flux a T H sigma
      ∧ flux a T H sigma ≤ flux a T H slo
      ∧ peak b T H slo ≤ peak b T H sigma
      ∧ peak b T H sigma ≤ peak b T H shi
      ∧ flux a T H slo - flux a T H shi
        = sharpFlux a T
          * (quartic (soften H slo)
            - quartic (soften H shi)) := sorry

theorem interval_common_width_challenge :
    ∀ {t1 t2 H sigma lo1 hi1 lo2 hi2 : Rat} (ht1 : 0 < t1) (ht2 : 0 < t2) (hH : 0 < H) (hs : 0 ≤ sigma) (hlo1 : 0 < lo1) (hlo2 : 0 < lo2) (h1 : lo1 ≤ effTemp t1 H sigma) (h2 : effTemp t1 H sigma ≤ hi1) (h3 : lo2 ≤ effTemp t2 H sigma) (h4 : effTemp t2 H sigma ≤ hi2) ,
    recoveredWidth t1 H hi1
        ≤ recoveredWidth t2 H lo2
      ∧ recoveredWidth t2 H hi2
        ≤ recoveredWidth t1 H lo1
      ∧ (recoveredWidth t1 H lo1
          < recoveredWidth t2 H hi2 →
        ¬ ∃ s : Rat, 0 ≤ s
          ∧ lo1 ≤ effTemp t1 H s
          ∧ effTemp t1 H s ≤ hi1
          ∧ lo2 ≤ effTemp t2 H s
          ∧ effTemp t2 H s ≤ hi2) := sorry

theorem evolution_closed_form_challenge :
    ∀ {a b T0 h H sigma : Rat} (ha : 0 < a) (hb : 0 < b) (hT0 : 0 < T0) (hh : 0 < h) (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) ,
    effTemp (ramp T0 h n) H sigma
        = soften H sigma * (T0 + n * h)
      ∧ flux a (ramp T0 h n) H sigma
        = a * quartic (soften H sigma * (T0 + n * h))
      ∧ peak b (ramp T0 h n) H sigma
        = b / (soften H sigma * (T0 + n * h))
      ∧ flux a (ramp T0 h n) H sigma
        < flux a (ramp T0 h (n + 1)) H sigma
      ∧ peak b (ramp T0 h (n + 1)) H sigma
        < peak b (ramp T0 h n) H sigma
      ∧ (∀ Y : Rat, ∃ m : Nat,
          Y < flux a (ramp T0 h m) H sigma)
      ∧ (∀ Y : Rat, 0 < Y → ∃ m : Nat,
          peak b (ramp T0 h m) H sigma < Y) := sorry

theorem deviation_accumulation_challenge :
    ∀ {a b T0 h H sigma : Rat} (ha : 0 < a) (hT0 : 0 < T0) (hh : 0 ≤ h) (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) ,
    effTempSum T0 h H sigma n
        = soften H sigma
          * (n * T0 + h * (n * (n - 1) / 2))
      ∧ invariantSum a b T0 h H sigma n
        = n * (a * quartic b)
      ∧ 0 ≤ fluxSum a T0 h H sigma n
      ∧ fluxSum a T0 h H sigma n
        ≤ fluxSum a T0 h H sigma (n + 1) := sorry

theorem tolerance_attainment_challenge :
    ∀ {a b T H eps Y : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (heps : 0 < eps) ,
    (∃ sigma : Rat, 0 ≤ sigma
      ∧ effTemp T H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
        ∧ flux a T H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
        ∧ Y < peak b T H sigma) := sorry

theorem finite_arrival_obstruction_challenge :
    ∀ {a b T H sigma : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) ,
    effTemp T H sigma ≠ 0
      ∧ flux a T H sigma ≠ 0
      ∧ flux a T H sigma ≠ sharpFlux a T
      ∧ peak b T H sigma ≠ sharpPeak b T
      ∧ 0 < effTemp T H sigma := sorry

theorem driven_attainment_challenge :
    ∀ {b T H sigma e lam Y : Rat} (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) (hle : e ≤ T) (hlam : 0 < lam) ,
    (0 ≤ recoveredWidth T H e
      ∧ effTemp T H (recoveredWidth T H e) = e)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → 0 ≤ s2 →
          effTemp T H s1 = e → effTemp T H s2 = e →
          s1 = s2)
      ∧ peak b (b / (lam * soften H sigma)) H sigma
        = lam
      ∧ flux (Y / quartic (effTemp T H sigma)) T H sigma
        = Y
      ∧ peak (lam * effTemp T H sigma) T H sigma
        = lam := sorry

theorem temp_regimes_challenge :
    ∀ {a b T H sigma : Rat} (hT : 0 < T) (hH : 0 < H) ,
    effTemp T H 0 = T
      ∧ flux a T H 0 = sharpFlux a T
      ∧ peak b T H 0 = sharpPeak b T
      ∧ effTemp T H H = T / 2
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ peak b T H H = 2 * sharpPeak b T
      ∧ effTemp 0 H sigma = 0
      ∧ flux a 0 H sigma = 0 := sorry

theorem width_scaling_regimes_challenge :
    ∀ {k a b T H sigma eps : Rat} (hk : 0 < k) (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) (heps : 0 < eps) ,
    effTemp T (k * H) (k * sigma)
        = effTemp T H sigma
      ∧ flux a T (k * H) (k * sigma)
        = flux a T H sigma
      ∧ peak b T (k * H) (k * sigma)
        = peak b T H sigma
      ∧ effTemp (k * T) H sigma
        = k * effTemp T H sigma
      ∧ flux a (k * T) H sigma
        = quartic k * flux a T H sigma
      ∧ peak b (k * T) H sigma
        = peak b T H sigma / k
      ∧ (H / eps < sigma → soften H sigma < eps) := sorry

theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat -> Rat, ∀ a T H sigma : Rat,
      f (flux a T H sigma) = sigma)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ a T H sigma : Rat,
        f (flux a T H sigma) = T)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ b T H sigma : Rat,
        f (peak b T H sigma) = sigma)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ b T H sigma : Rat,
        f (peak b T H sigma) = T)
      ∧ (¬ ∃ f : Rat -> Rat, ∀ a b T H sigma : Rat,
        f (flux a T H sigma
          * quartic (peak b T H sigma)) = sigma) := sorry

theorem falsification_kill_criteria_challenge :
    ∀ {a b T H sigma : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) ,
    flux a T H sigma / sharpFlux a T
        = quartic (soften H sigma)
      ∧ peak b T H sigma
        = sharpPeak b T / soften H sigma
      ∧ flux a T H sigma
          * quartic (peak b T H sigma)
        = a * quartic b
      ∧ flux a T H sigma < sharpFlux a T
      ∧ sharpPeak b T < peak b T H sigma
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ peak b T H H = 2 * sharpPeak b T := sorry

theorem capstone_blackbody_interface_challenge :
    ∀ {a b T H sigma : Rat} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hs : 0 < sigma) ,
    flux a T H sigma * quartic (peak b T H sigma)
        = a * quartic b
      ∧ recoveredWidthFromPeak T H b
          (peak b T H sigma) = sigma
      ∧ flux a T H sigma < sharpFlux a T
      ∧ sharpPeak b T < peak b T H sigma
      ∧ effTemp T H sigma < T := sorry
