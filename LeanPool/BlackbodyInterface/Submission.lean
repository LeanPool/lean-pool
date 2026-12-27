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
public import LeanPool.BlackbodyInterface.JointReadout
public import LeanPool.BlackbodyInterface.Regimes

/-! Exercises for calibrated flux and peak readouts. -/

open LeanPool.BlackbodyInterface

challenge_pair

public theorem softening_exact_challenge :
    ∀ {T H sigma : Rat}
      (_hT : 0 < T) (_hH : 0 < H) (_hs : 0 < sigma),
    soften H sigma + hesitance H sigma = 1
      ∧ 0 < soften H sigma ∧ soften H sigma < 1
      ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1
      ∧ soften H H = 1 / 2 ∧ hesitance H H = 1 / 2
      ∧ effTemp T H sigma < T
      ∧ effTemp T H sigma
        = T - T * hesitance H sigma
      ∧ 0 < T * hesitance H sigma :=
  softening_exact

public theorem flux_exact_challenge :
    ∀ {a T H sigma : Rat}
      (_ha : 0 < a) (_hT : 0 < T) (_hH : 0 < H)
      (_hs : 0 < sigma),
    0 < flux a T H sigma
      ∧ flux a T H sigma < sharpFlux a T
      ∧ flux a T H sigma / sharpFlux a T
        = quartic (soften H sigma)
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ sharpFlux a T - flux a T H sigma
        = sharpFlux a T
          * (1 - quartic (soften H sigma))
      ∧ flux a T H sigma / a
        = quartic (effTemp T H sigma) :=
  flux_exact

public theorem peak_exact_challenge :
    ∀ {b T H sigma : Rat}
      (_hb : 0 < b) (_hT : 0 < T) (_hH : 0 < H)
      (_hs : 0 < sigma),
    0 < peak b T H sigma
      ∧ sharpPeak b T < peak b T H sigma
      ∧ peak b T H sigma
        = sharpPeak b T / soften H sigma
      ∧ peak b T H H = 2 * sharpPeak b T
      ∧ peak b T H sigma * effTemp T H sigma = b
      ∧ recoveredTemp b (peak b T H sigma)
        = effTemp T H sigma :=
  peak_exact

public theorem cross_readout_invariant_challenge :
    ∀ {a b T H sigma : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_hs : 0 ≤ sigma),
    flux a T H sigma * quartic (peak b T H sigma)
      = a * quartic b
      ∧ sharpFlux a T * quartic (sharpPeak b T)
        = a * quartic b
      ∧ quartic (recoveredTemp b (peak b T H sigma))
        = flux a T H sigma / a
      ∧ (∀ lam : Rat, 0 < lam →
          recoveredTemp b lam ≠ effTemp T H sigma →
          quartic (recoveredTemp b lam)
            ≠ flux a T H sigma / a) :=
  cross_readout_invariant

public theorem readout_ordering_challenge :
    ∀ {a b T H s1 s2 : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_hs1 : 0 ≤ s1) (_h : s1 < s2),
    flux a T H s2 < flux a T H s1
      ∧ peak b T H s1 < peak b T H s2
      ∧ effTemp T H s2 < effTemp T H s1
      ∧ (flux a T H s1 = flux a T H s2 → s1 = s2)
      ∧ (peak b T H s1 = peak b T H s2 → s1 = s2) :=
  readout_ordering

public theorem width_identification_challenge :
    ∀ {b T H sigma : Rat}
      (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_hs : 0 ≤ sigma),
    recoveredWidth T H (effTemp T H sigma) = sigma
      ∧ recoveredWidthFromPeak T H b
          (peak b T H sigma) = sigma
      ∧ 0 < effTemp T H sigma
      ∧ effTemp T H sigma ≤ T
      ∧ (∀ e : Rat, 0 < e → e ≤ T →
          effTemp T H (recoveredWidth T H e) = e
          ∧ 0 ≤ recoveredWidth T H e) :=
  width_identification

public theorem readout_threshold_challenge :
    ∀ {a b T H sigma e lam : Rat}
      (_ha : 0 < a) (_hT : 0 < T)
      (_hH : 0 < H) (_hs : 0 ≤ sigma) (_he : 0 < e)
      (_hlam : 0 < lam),
    (flux a T H sigma < a * quartic e
      ↔ effTemp T H sigma < e)
      ∧ (flux a T H sigma = a * quartic e
        ↔ effTemp T H sigma = e)
      ∧ (peak b T H sigma < lam
        ↔ b / lam < effTemp T H sigma)
      ∧ (lam < peak b T H sigma
        ↔ effTemp T H sigma < b / lam)
      ∧ (effTemp T H sigma < e
        ↔ recoveredWidth T H e < sigma) :=
  readout_threshold

public theorem interval_readout_bounds_challenge :
    ∀ {T H sigma lo hi : Rat}
      (_hT : 0 < T) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_hlo : 0 < lo) (_h1 : lo ≤ effTemp T H sigma)
      (_h2 : effTemp T H sigma ≤ hi)
      (_hhiT : hi ≤ T),
    recoveredWidth T H hi ≤ sigma
      ∧ sigma ≤ recoveredWidth T H lo
      ∧ recoveredWidth T H lo - recoveredWidth T H hi
        = H * T * (hi - lo) / (lo * hi)
      ∧ effTemp T H (recoveredWidth T H lo) = lo
      ∧ effTemp T H (recoveredWidth T H hi) = hi :=
  interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {a b T H sigma slo shi : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_hslo : 0 ≤ slo)
      (_h1 : slo ≤ sigma) (_h2 : sigma ≤ shi),
    flux a T H shi ≤ flux a T H sigma
      ∧ flux a T H sigma ≤ flux a T H slo
      ∧ peak b T H slo ≤ peak b T H sigma
      ∧ peak b T H sigma ≤ peak b T H shi
      ∧ flux a T H slo - flux a T H shi
        = sharpFlux a T
          * (quartic (soften H slo)
            - quartic (soften H shi)) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {t1 t2 H sigma lo1 hi1 lo2 hi2 : Rat}
      (_ht1 : 0 < t1) (_ht2 : 0 < t2) (_hH : 0 < H)
      (_hs : 0 ≤ sigma) (_hlo1 : 0 < lo1) (_hlo2 : 0 < lo2)
      (_h1 : lo1 ≤ effTemp t1 H sigma)
      (_h2 : effTemp t1 H sigma ≤ hi1)
      (_h3 : lo2 ≤ effTemp t2 H sigma)
      (_h4 : effTemp t2 H sigma ≤ hi2),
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
          ∧ effTemp t2 H s ≤ hi2) :=
  interval_common_width

public theorem evolution_closed_form_challenge :
    ∀ {a b T0 h H sigma : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT0 : 0 < T0)
      (_hh : 0 < h) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (n : Nat),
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
          peak b (ramp T0 h m) H sigma < Y) :=
  evolution_closed_form

public theorem deviation_accumulation_challenge :
    ∀ {a b T0 h H sigma : Rat}
      (_ha : 0 < a) (_hT0 : 0 < T0) (_hh : 0 ≤ h)
      (_hH : 0 < H) (_hs : 0 ≤ sigma) (n : Nat),
    effTempSum T0 h H sigma n
        = soften H sigma
          * (n * T0 + h * (n * (n - 1) / 2))
      ∧ invariantSum a b T0 h H sigma n
        = n * (a * quartic b)
      ∧ 0 ≤ fluxSum a T0 h H sigma n
      ∧ fluxSum a T0 h H sigma n
        ≤ fluxSum a T0 h H sigma (n + 1) :=
  deviation_accumulation

public theorem tolerance_attainment_challenge :
    ∀ {a b T H eps Y : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_heps : 0 < eps),
    (∃ sigma : Rat, 0 ≤ sigma
      ∧ effTemp T H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
        ∧ flux a T H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
        ∧ Y < peak b T H sigma) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {a b T H sigma : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_hs : 0 < sigma),
    effTemp T H sigma ≠ 0
      ∧ flux a T H sigma ≠ 0
      ∧ flux a T H sigma ≠ sharpFlux a T
      ∧ peak b T H sigma ≠ sharpPeak b T
      ∧ 0 < effTemp T H sigma :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {b T H sigma e lam Y : Rat}
      (_hb : 0 < b) (_hT : 0 < T) (_hH : 0 < H)
      (_hs : 0 ≤ sigma) (_he : 0 < e) (_hle : e ≤ T)
      (_hlam : 0 < lam),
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
        = lam :=
  driven_attainment

public theorem temp_regimes_challenge :
    ∀ {a b T H sigma : Rat}
      (_hT : 0 < T) (_hH : 0 < H),
    effTemp T H 0 = T
      ∧ flux a T H 0 = sharpFlux a T
      ∧ peak b T H 0 = sharpPeak b T
      ∧ effTemp T H H = T / 2
      ∧ flux a T H H = sharpFlux a T / 16
      ∧ peak b T H H = 2 * sharpPeak b T
      ∧ effTemp 0 H sigma = 0
      ∧ flux a 0 H sigma = 0 :=
  temp_regimes

public theorem width_scaling_regimes_challenge :
    ∀ {k a b T H sigma eps : Rat}
      (_hk : 0 < k) (_hT : 0 < T) (_hH : 0 < H)
      (_hs : 0 ≤ sigma) (_heps : 0 < eps),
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
      ∧ (H / eps < sigma → soften H sigma < eps) :=
  width_scaling_regimes

public theorem degeneracy_obstruction_challenge :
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
          * quartic (peak b T H sigma)) = sigma) :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {a b T H sigma : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_hs : 0 < sigma),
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
      ∧ peak b T H H = 2 * sharpPeak b T :=
  falsification_kill_criteria

public theorem capstone_blackbody_interface_challenge :
    ∀ {a b T H sigma : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T)
      (_hH : 0 < H) (_hs : 0 < sigma),
    flux a T H sigma * quartic (peak b T H sigma)
        = a * quartic b
      ∧ recoveredWidthFromPeak T H b
          (peak b T H sigma) = sigma
      ∧ flux a T H sigma < sharpFlux a T
      ∧ sharpPeak b T < peak b T H sigma
      ∧ effTemp T H sigma < T :=
  capstone_blackbody_interface

public theorem calibrated_joint_readout_iff_challenge :
    ∀ {a b T H f lam : Rat}
      (_hb : 0 < b) (_hT : 0 < T) (_hH : 0 < H),
    (∃! sigma : Rat, 0 ≤ sigma ∧ flux a T H sigma = f ∧ peak b T H sigma = lam) ↔
      sharpPeak b T ≤ lam ∧ f * quartic lam = a * quartic b :=
  calibrated_joint_readout_iff

public theorem calibrated_joint_windows_iff_challenge :
    ∀ {a b T H flo fhi plo phi : Rat}
      (_hb : 0 < b) (_hT : 0 < T) (_hH : 0 < H),
    (∃ sigma : Rat, 0 ≤ sigma ∧ flo ≤ flux a T H sigma ∧ flux a T H sigma ≤ fhi ∧
      plo ≤ peak b T H sigma ∧ peak b T H sigma ≤ phi) ↔
    ∃ lam : Rat, max plo (sharpPeak b T) ≤ lam ∧ lam ≤ phi ∧
      flo * quartic lam ≤ a * quartic b ∧ a * quartic b ≤ fhi * quartic lam :=
  calibrated_joint_windows_iff

public theorem calibrated_quartic_flux_windows_iff_challenge :
    ∀ {a b T H elo ehi plo phi : Rat}
      (_ha : 0 < a) (_hb : 0 < b) (_hT : 0 < T) (_hH : 0 < H)
      (_helo : 0 < elo) (_hehi : 0 < ehi) (_hplo : 0 < plo) (_hphi : 0 < phi),
    (∃ sigma : Rat, 0 ≤ sigma ∧ a * quartic elo ≤ flux a T H sigma ∧
      flux a T H sigma ≤ a * quartic ehi ∧ plo ≤ peak b T H sigma ∧ peak b T H sigma ≤ phi) ↔
      max elo (b / phi) ≤ min T (min ehi (b / plo)) :=
  calibrated_quartic_flux_windows_iff

public theorem calibrated_common_width_feasible_iff_challenge :
    ∀ {t1 t2 H lo1 hi1 lo2 hi2 : Rat}
      (_ht1 : 0 < t1) (_ht2 : 0 < t2) (_hH : 0 < H)
      (_hlo1 : 0 < lo1) (_hhi1 : 0 < hi1) (_hlo2 : 0 < lo2) (_hhi2 : 0 < hi2),
    (∃ sigma : Rat, 0 ≤ sigma ∧ lo1 ≤ effTemp t1 H sigma ∧ effTemp t1 H sigma ≤ hi1 ∧
      lo2 ≤ effTemp t2 H sigma ∧ effTemp t2 H sigma ≤ hi2) ↔
    max 0 (max (recoveredWidth t1 H hi1) (recoveredWidth t2 H hi2)) ≤
      min (recoveredWidth t1 H lo1) (recoveredWidth t2 H lo2) :=
  calibrated_common_width_feasible_iff

public theorem calibrated_ramp_parameters_challenge :
    ∀ {b T0 h H sigma lam0 lam1 : Rat}
      (_hT0 : 0 < T0) (_hh : 0 < h) (_hH : 0 < H) (_hs : 0 ≤ sigma)
      (_hl0 : 0 < lam0) (_hl1 : 0 < lam1)
      (_hpeak0 : peak b (ramp T0 h 0) H sigma = lam0)
      (_hpeak1 : peak b (ramp T0 h 1) H sigma = lam1),
    rampRecoveredShare b h lam0 lam1 = soften H sigma ∧
      T0 = (b / lam0) / rampRecoveredShare b h lam0 lam1 ∧
      sigma = recoveredWidth 1 H (rampRecoveredShare b h lam0 lam1) :=
  calibrated_ramp_parameters

public theorem calibrated_ramp_feasible_iff_challenge :
    ∀ {b h H lam0 lam1 : Rat}
      (_hb : 0 < b) (_hh : 0 < h) (_hH : 0 < H) (_hl0 : 0 < lam0) (_hl1 : 0 < lam1),
    (∃! state : Rat × Rat, 0 < state.1 ∧ 0 ≤ state.2 ∧
      peak b (ramp state.1 h 0) H state.2 = lam0 ∧
      peak b (ramp state.1 h 1) H state.2 = lam1) ↔
    0 < rampRecoveredShare b h lam0 lam1 ∧ rampRecoveredShare b h lam0 lam1 ≤ 1 :=
  calibrated_ramp_feasible_iff

public theorem calibrated_ramp_effective_window_challenge :
    ∀ {H firstLo firstHi secondLo secondHi stepLo stepHi : Rat}
    (_hH : 0 < H) (_hfirst : 0 < firstLo) (_hfirstWindow : firstLo ≤ firstHi)
    (_hsecondWindow : secondLo ≤ secondHi) (_hgap : firstHi < secondLo)
    (_hphysical : secondHi - firstLo ≤ stepLo) (_hstepWindow : stepLo ≤ stepHi),
    let lower := rampStateFromEffective H stepLo firstLo secondHi
    let upper := rampStateFromEffective H stepHi firstHi secondLo
    (∀ {start width step : Rat}, 0 ≤ width → stepLo ≤ step → step ≤ stepHi →
      firstLo ≤ effTemp (ramp start step 0) H width →
      effTemp (ramp start step 0) H width ≤ firstHi →
      secondLo ≤ effTemp (ramp start step 1) H width →
      effTemp (ramp start step 1) H width ≤ secondHi →
      lower.1 ≤ start ∧ start ≤ upper.1 ∧ lower.2 ≤ width ∧ width ≤ upper.2) ∧
    (0 < lower.1 ∧ 0 ≤ lower.2 ∧
      effTemp (ramp lower.1 stepLo 0) H lower.2 = firstLo ∧
      effTemp (ramp lower.1 stepLo 1) H lower.2 = secondHi) ∧
    (0 < upper.1 ∧ 0 ≤ upper.2 ∧
      effTemp (ramp upper.1 stepHi 0) H upper.2 = firstHi ∧
      effTemp (ramp upper.1 stepHi 1) H upper.2 = secondLo) :=
  calibrated_ramp_effective_window
