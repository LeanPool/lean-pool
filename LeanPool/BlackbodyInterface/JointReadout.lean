/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.BlackbodyInterface.Attainment
public import LeanPool.BlackbodyInterface.Interval
public import Mathlib.Basic.ExistsUnique
import LeanPool.BlackbodyInterface.Evolution
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated blackbody observations

A flux and wavelength pair determines an effective temperature. A known sharp
temperature and scale can then determine the nonnegative width. The joint
interval tests account for both observations, and for the rational domain of
the model. A ramp with calibrated positive increment gives another way to
determine width and starting temperature from two peak readings.
-/

namespace LeanPool.BlackbodyInterface

public section

private theorem calibrated_peak_attained {b T H lam : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) (hsharp : sharpPeak b T ≤ lam) :
    0 ≤ recoveredWidthFromPeak T H b lam ∧
      peak b T H (recoveredWidthFromPeak T H b lam) = lam := by
  have hlam := (sharpPeak_pos hb hT).trans_le hsharp
  have hmul := (div_le_iff₀ hT).1 hsharp
  exact driven_peak_width_attained hb hH hlam
    ((div_le_iff₀ hlam).2 (by rwa [mul_comm] at hmul))

/-- For fixed coefficients, positive calibrated sharp temperature, and positive scale, an exact
flux and peak pair is feasible at a unique nonnegative width exactly when the peak is at least
its sharp value and the pair satisfies the flux–peak invariant. -/
theorem calibrated_joint_readout_iff {a b T H f lam : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) :
    (∃! sigma : Rat, 0 ≤ sigma ∧ flux a T H sigma = f ∧ peak b T H sigma = lam) ↔
      sharpPeak b T ≤ lam ∧ f * quartic lam = a * quartic b := by
  constructor
  · rintro ⟨sigma, ⟨hs, hf, hp⟩, _⟩
    exact ⟨hp ▸ peak_ge_sharp hb hT hH hs, hf ▸ hp ▸ cross_invariant hT hH hs⟩
  · rintro ⟨hsharp, hinv⟩
    let width := recoveredWidthFromPeak T H b lam
    have ⟨hw, hp⟩ := calibrated_peak_attained hb hT hH hsharp
    have hvalue : flux a T H width * quartic lam = a * quartic b :=
      hp ▸ cross_invariant hT hH hw
    refine ⟨width, ⟨hw, ?_, hp⟩, ?_⟩
    · exact mul_right_cancel₀ (quartic_pos ((sharpPeak_pos hb hT).trans_le hsharp)).ne'
        (hvalue.trans hinv.symm)
    · rintro sigma ⟨hs, _, hpeak⟩
      exact equal_peak_width_eq hb hT hH hs hw (hpeak.trans hp.symm)

/-- Arbitrary rational flux and peak intervals admit a shared physical width exactly when some
rational wavelength in the clipped peak interval satisfies the two quartic inequalities.
The rational witness condition also covers interval endpoints that force a single peak value. -/
theorem calibrated_joint_windows_iff {a b T H flo fhi plo phi : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ flo ≤ flux a T H sigma ∧ flux a T H sigma ≤ fhi ∧
      plo ≤ peak b T H sigma ∧ peak b T H sigma ≤ phi) ↔
    ∃ lam : Rat, max plo (sharpPeak b T) ≤ lam ∧ lam ≤ phi ∧
      flo * quartic lam ≤ a * quartic b ∧ a * quartic b ≤ fhi * quartic lam := by
  constructor
  · rintro ⟨sigma, hs, hflo, hfhi, hplo, hphi⟩
    have hq := quartic_pos (peak_pos hb hT hH hs)
    have hinv := cross_invariant (a := a) (b := b) hT hH hs
    refine ⟨peak b T H sigma, max_le hplo (peak_ge_sharp hb hT hH hs), hphi, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hflo hq.le).trans_eq hinv
    · exact hinv.symm.trans_le (mul_le_mul_of_nonneg_right hfhi hq.le)
  · rintro ⟨lam, hlo, hhi, hflo, hfhi⟩
    have hsharp := (le_max_right plo _).trans hlo
    have hq := quartic_pos ((sharpPeak_pos hb hT).trans_le hsharp)
    obtain ⟨sigma, ⟨hs, hf, hp⟩, _⟩ :=
      (calibrated_joint_readout_iff hb hT hH).2
        ⟨hsharp, div_mul_cancel₀ _ hq.ne'⟩
    exact ⟨sigma, hs, hf ▸ (le_div_iff₀ hq).2 hflo,
      hf ▸ (div_le_iff₀ hq).2 hfhi, hp.symm ▸ (le_max_left plo _).trans hlo, hp.symm ▸ hhi⟩

private theorem scaled_quartic_le_iff {a x y : Rat} (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : a * quartic x ≤ a * quartic y ↔ x ≤ y := by
  constructor
  · intro h
    exact le_of_not_gt fun hgt =>
      (not_lt_of_ge h) (Rat.mul_lt_mul_of_pos_left (quartic_lt_quartic hy hgt) ha)
  · intro h
    exact Rat.mul_le_mul_of_nonneg_left (quartic_le_quartic hx h) ha.le

/-- When the flux endpoints are given by positive rational equivalent temperatures, the exact
joint feasibility test is an endpoint comparison. The peak bounds invert in reverse order and
the maximum effective temperature is the independently calibrated sharp temperature. -/
theorem calibrated_quartic_flux_windows_iff {a b T H elo ehi plo phi : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (helo : 0 < elo) (hehi : 0 < ehi) (hplo : 0 < plo) (hphi : 0 < phi) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ a * quartic elo ≤ flux a T H sigma ∧
      flux a T H sigma ≤ a * quartic ehi ∧ plo ≤ peak b T H sigma ∧ peak b T H sigma ≤ phi) ↔
      max elo (b / phi) ≤ min T (min ehi (b / plo)) := by
  constructor
  · rintro ⟨sigma, hs, hflo, hfhi, hlow, hhigh⟩
    have hp := effTemp_pos hT hH hs
    have hlo := (scaled_quartic_le_iff ha helo.le hp.le).1 hflo
    have hhi := (scaled_quartic_le_iff ha hp.le hehi.le).1 hfhi
    have h := interval_peak_eff_bounds hb hT hH hs hplo hlow hhigh
    exact (max_le hlo h.1).trans (le_min (effTemp_le_T hT hH hs) (le_min hhi h.2))
  · intro h
    let e := max elo (b / phi)
    have he : 0 < e := helo.trans_le (le_max_left _ _)
    have heT : e ≤ T := h.trans (min_le_left _ _)
    have helast : e ≤ min ehi (b / plo) := h.trans (min_le_right _ _)
    have hehi' : e ≤ ehi := helast.trans (min_le_left _ _)
    have hepeak : e ≤ b / plo := helast.trans (min_le_right _ _)
    have hget := driven_width_attained hH he heT
    refine ⟨recoveredWidth T H e, hget.1, ?_, ?_, ?_, ?_⟩
    · rw [flux_def, hget.2]
      exact (scaled_quartic_le_iff ha helo.le he.le).2 (le_max_left _ _)
    · rw [flux_def, hget.2]
      exact (scaled_quartic_le_iff ha he.le hehi.le).2 hehi'
    · rw [peak_def, hget.2, le_div_iff₀ he, mul_comm]
      exact (le_div_iff₀ hplo).1 hepeak
    · rw [peak_def, hget.2, div_le_iff₀ he, mul_comm]
      exact (div_le_iff₀ hphi).1 (le_max_right _ _)

private theorem calibrated_temperature_width_iff {T H sigma lo hi : Rat}
    (hT : 0 < T) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 < hi) :
    (0 ≤ sigma ∧ lo ≤ effTemp T H sigma ∧ effTemp T H sigma ≤ hi) ↔
      max 0 (recoveredWidth T H hi) ≤ sigma ∧ sigma ≤ recoveredWidth T H lo := by
  constructor
  · rintro ⟨hs, hl, hh⟩
    have hb := interval_eff_width_bounds hT hH hs hlo hl hh
    exact ⟨max_le hs hb.1, hb.2⟩
  · rintro ⟨hmin, hmax⟩
    have hs := (le_max_left 0 _).trans hmin
    have hUpper : effTemp T H sigma ≤ hi ↔ recoveredWidth T H hi ≤ sigma := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, effTemp_lt_iff_width_gt hH hs hhi,
        effTemp_eq_iff_width_eq hT hH hs hhi]
    refine ⟨hs, ?_, hUpper.2 ((le_max_right 0 _).trans hmin)⟩
    have hLower := not_congr (effTemp_lt_iff_width_gt (T := T) hH hs hlo)
    simpa only [not_lt] using hLower.mpr (not_lt_of_ge hmax)

/-- Two calibrated sharp temperatures admit a shared physical width fitting both
effective-temperature intervals exactly when the clipped inverse intervals intersect. -/
theorem calibrated_common_width_feasible_iff {t1 t2 H lo1 hi1 lo2 hi2 : Rat}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hH : 0 < H)
    (hlo1 : 0 < lo1) (hhi1 : 0 < hi1) (hlo2 : 0 < lo2) (hhi2 : 0 < hi2) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ lo1 ≤ effTemp t1 H sigma ∧ effTemp t1 H sigma ≤ hi1 ∧
      lo2 ≤ effTemp t2 H sigma ∧ effTemp t2 H sigma ≤ hi2) ↔
    max 0 (max (recoveredWidth t1 H hi1) (recoveredWidth t2 H hi2)) ≤
      min (recoveredWidth t1 H lo1) (recoveredWidth t2 H lo2) := by
  constructor
  · rintro ⟨sigma, hs, hl1, hh1, hl2, hh2⟩
    have h1 := (calibrated_temperature_width_iff ht1 hH hlo1 hhi1).1 ⟨hs, hl1, hh1⟩
    have h2 := (calibrated_temperature_width_iff ht2 hH hlo2 hhi2).1 ⟨hs, hl2, hh2⟩
    exact (max_le hs (max_le ((le_max_right 0 _).trans h1.1)
      ((le_max_right 0 _).trans h2.1))).trans (le_min h1.2 h2.2)
  · intro h
    let sigma := max 0 (max (recoveredWidth t1 H hi1) (recoveredWidth t2 H hi2))
    have hzero : 0 ≤ sigma := le_max_left _ _
    have hlo : max (recoveredWidth t1 H hi1) (recoveredWidth t2 H hi2) ≤ sigma := le_max_right _ _
    have h1 := (calibrated_temperature_width_iff ht1 hH hlo1 hhi1).2
      ⟨max_le hzero ((le_max_left _ _).trans hlo), h.trans (min_le_left _ _)⟩
    have h2 := (calibrated_temperature_width_iff ht2 hH hlo2 hhi2).2
      ⟨max_le hzero ((le_max_right _ _).trans hlo), h.trans (min_le_right _ _)⟩
    exact ⟨sigma, hzero, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩

/-- Softening share from two positive peak readings at a calibrated ramp increment. -/
@[expose] def rampRecoveredShare (b h lam0 lam1 : Rat) : Rat :=
  (b / lam1 - b / lam0) / h

/-- For a known positive increment, two consecutive initial peak readings determine both
the starting temperature and the physical width. -/
theorem calibrated_ramp_parameters {b T0 h H sigma lam0 lam1 : Rat}
    (hT0 : 0 < T0) (hh : 0 < h) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hl0 : 0 < lam0) (hl1 : 0 < lam1)
    (hpeak0 : peak b (ramp T0 h 0) H sigma = lam0)
    (hpeak1 : peak b (ramp T0 h 1) H sigma = lam1) :
    rampRecoveredShare b h lam0 lam1 = soften H sigma ∧
      T0 = (b / lam0) / rampRecoveredShare b h lam0 lam1 ∧
      sigma = recoveredWidth 1 H (rampRecoveredShare b h lam0 lam1) := by
  have htemp0 := effTemp_eq_of_peak_eq (ramp_pos hT0 hh.le 0) hH hs hl0 hpeak0
  have htemp1 := effTemp_eq_of_peak_eq (ramp_pos hT0 hh.le 1) hH hs hl1 hpeak1
  rw [ramp_zero, effTemp_def] at htemp0
  rw [ramp_succ, ramp_zero, effTemp_def] at htemp1
  have hshare : rampRecoveredShare b h lam0 lam1 = soften H sigma := by
    rw [rampRecoveredShare, div_eq_iff hh.ne']
    nlinarith only [htemp0, htemp1]
  refine ⟨hshare, ?_, ?_⟩
  · rw [hshare, eq_div_iff (soften_pos hH hs).ne']
    exact htemp0
  · rw [hshare, ← show effTemp 1 H sigma = soften H sigma by simp [effTemp_def]]
    exact (recoveredWidth_eq zero_lt_one hH hs).symm

/-- A calibrated positive increment admits exactly one physical start temperature and width
fitting the two peak readings precisely when the inferred share is in `(0, 1]`. -/
theorem calibrated_ramp_feasible_iff {b h H lam0 lam1 : Rat}
    (hb : 0 < b) (hh : 0 < h) (hH : 0 < H) (hl0 : 0 < lam0) (hl1 : 0 < lam1) :
    (∃! state : Rat × Rat, 0 < state.1 ∧ 0 ≤ state.2 ∧
      peak b (ramp state.1 h 0) H state.2 = lam0 ∧
      peak b (ramp state.1 h 1) H state.2 = lam1) ↔
    0 < rampRecoveredShare b h lam0 lam1 ∧ rampRecoveredShare b h lam0 lam1 ≤ 1 := by
  constructor
  · rintro ⟨⟨start, width⟩, ⟨hstart, hwidth, h0, h1⟩, _⟩
    have h := (calibrated_ramp_parameters hstart hh hH hwidth hl0 hl1 h0 h1).1
    rw [h]
    exact ⟨soften_pos hH hwidth, soften_le_one hH hwidth⟩
  · rintro ⟨hq, hql⟩
    let q := rampRecoveredShare b h lam0 lam1
    let start := (b / lam0) / q
    let width := recoveredWidth 1 H q
    have hstart : 0 < start := div_pos (div_pos hb hl0) hq
    have hwidth : 0 ≤ width := recoveredWidth_nonneg hH hq hql
    have hsoft : soften H width = q := by
      simpa only [effTemp_def, one_mul] using effTemp_recovered hH hq hql
    have he0 : start * q = b / lam0 := div_mul_cancel₀ _ hq.ne'
    have he1 : q * h = b / lam1 - b / lam0 := div_mul_cancel₀ _ hh.ne'
    have inverse {lam : Rat} (hlam : 0 < lam) : b / (b / lam) = lam := by
      field_simp [hb.ne', hlam.ne']
    refine ⟨(start, width), ⟨hstart, hwidth, ?_, ?_⟩, ?_⟩
    · rw [ramp_zero, peak_def, effTemp_def, hsoft, he0, inverse hl0]
    · rw [ramp_succ, ramp_zero, peak_def, effTemp_def, hsoft]
      rw [show (start + h) * q = b / lam1 by nlinarith only [he0, he1], inverse hl1]
    · rintro ⟨t, s⟩ ⟨ht, hs, hp0, hp1⟩
      have heq := calibrated_ramp_parameters ht hh hH hs hl0 hl1 hp0 hp1
      exact Prod.ext heq.2.1 heq.2.2

/-- Starting temperature and width recovered from two consecutive effective temperatures. -/
@[expose] def rampStateFromEffective (H h first second : Rat) : Rat × Rat :=
  (first * h / (second - first), H * (h / (second - first) - 1))

private theorem ramp_state_from_effective_eq {H h start width : Rat}
    (hH : 0 < H) (hh : 0 < h) (hw : 0 ≤ width) :
    rampStateFromEffective H h (effTemp (ramp start h 0) H width)
      (effTemp (ramp start h 1) H width) = (start, width) := by
  have hsoft := soften_pos hH hw
  have hdenominator := add_pos_of_pos_of_nonneg hH hw
  have hgap : effTemp (ramp start h 1) H width - effTemp (ramp start h 0) H width =
      h * soften H width := by
    simp only [ramp_succ, ramp_zero, effTemp_def]
    ring
  apply Prod.ext
  · change effTemp (ramp start h 0) H width * h /
        (effTemp (ramp start h 1) H width - effTemp (ramp start h 0) H width) = start
    rw [hgap, ramp_zero, effTemp_def]
    field_simp [hh.ne', hsoft.ne']
  · change H * (h /
        (effTemp (ramp start h 1) H width - effTemp (ramp start h 0) H width) - 1) = width
    rw [hgap, soften_def]
    field_simp [hh.ne', hH.ne', hdenominator.ne']
    ring

private theorem ramp_state_from_effective_realizes {H h first second : Rat}
    (hH : 0 < H) (hfirst : 0 < first) (hgap : first < second)
    (hstep : second - first ≤ h) :
    let state := rampStateFromEffective H h first second
    0 < state.1 ∧ 0 ≤ state.2 ∧
      effTemp (ramp state.1 h 0) H state.2 = first ∧
      effTemp (ramp state.1 h 1) H state.2 = second := by
  have hpos := sub_pos.mpr hgap
  have hh := hpos.trans_le hstep
  have hquotient : 1 ≤ h / (second - first) := (le_div_iff₀ hpos).mpr (by simpa using hstep)
  let state := rampStateFromEffective H h first second
  have hs : 0 < state.1 := div_pos (mul_pos hfirst hh) hpos
  have hw : 0 ≤ state.2 := mul_nonneg hH.le (sub_nonneg.mpr hquotient)
  have hsoft : soften H state.2 = (second - first) / h := by
    rw [soften_def]
    change H / (H + H * (h / (second - first) - 1)) = _
    rw [show H + H * (h / (second - first) - 1) = H * (h / (second - first)) by ring]
    field_simp [hH.ne', hpos.ne', hh.ne']
  refine ⟨hs, hw, ?_, ?_⟩
  · rw [ramp_zero, effTemp_def, hsoft]
    change first * h / (second - first) * ((second - first) / h) = _
    field_simp [hpos.ne', hh.ne']
  · rw [ramp_succ, ramp_zero, effTemp_def, hsoft]
    change (first * h / (second - first) + h) * ((second - first) / h) = _
    field_simp [hpos.ne', hh.ne']
    ring

private theorem ramp_state_from_effective_mono {H small large early late low high : Rat}
    (hH : 0 ≤ H) (hearly : 0 ≤ early) (hsmall : 0 ≤ small)
    (hstep : small ≤ large) (hfirst : early ≤ late) (hsecond : low ≤ high)
    (hgap : late < low) :
    (rampStateFromEffective H small early high).1 ≤ (rampStateFromEffective H large late low).1 ∧
    (rampStateFromEffective H small early high).2 ≤
      (rampStateFromEffective H large late low).2 := by
  have hdenom := sub_pos.mpr hgap
  have hdelta : low - late ≤ high - early := sub_le_sub hsecond hfirst
  refine ⟨div_le_div₀ (mul_nonneg (hearly.trans hfirst) (hsmall.trans hstep))
    (mul_le_mul hfirst hstep hsmall (hearly.trans hfirst)) hdenom hdelta, ?_⟩
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (div_le_div₀ (hsmall.trans hstep) hstep hdenom hdelta) 1) hH

/-- A joint rectangular error budget in the two effective-temperature readings and the ramp
increment gives exact simultaneous lower and upper bounds on starting temperature and width.
The two opposite corners realize the bounds when every reading pair has a positive gap and
every admissible increment is at least the largest possible gap. -/
theorem calibrated_ramp_effective_window {H firstLo firstHi secondLo secondHi stepLo stepHi : Rat}
    (hH : 0 < H) (hfirst : 0 < firstLo) (hfirstWindow : firstLo ≤ firstHi)
    (hsecondWindow : secondLo ≤ secondHi) (hgap : firstHi < secondLo)
    (hphysical : secondHi - firstLo ≤ stepLo) (hstepWindow : stepLo ≤ stepHi) :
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
      effTemp (ramp upper.1 stepHi 1) H upper.2 = secondLo) := by
  have hwide := (hfirstWindow.trans_lt hgap).trans_le hsecondWindow
  have hstep := (sub_pos.mpr hwide).trans_le hphysical
  refine ⟨?_, ramp_state_from_effective_realizes hH hfirst hwide hphysical,
    ramp_state_from_effective_realizes hH (hfirst.trans_le hfirstWindow) hgap
      ((sub_le_sub hsecondWindow hfirstWindow).trans (hphysical.trans hstepWindow))⟩
  intro start width step hw hstepLo hstepHi hfirstLo hfirstHi hsecondLo hsecondHi
  have hlo := ramp_state_from_effective_mono hH.le hfirst.le hstep.le hstepLo hfirstLo hsecondHi
    ((hfirstHi.trans_lt hgap).trans_le hsecondLo)
  have hhi := ramp_state_from_effective_mono hH.le (hfirst.le.trans hfirstLo)
    (hstep.le.trans hstepLo) hstepHi hfirstHi hsecondLo hgap
  rw [ramp_state_from_effective_eq hH (hstep.trans_le hstepLo) hw] at hlo hhi
  exact ⟨hlo.1, hhi.1, hlo.2, hhi.2⟩

end

end LeanPool.BlackbodyInterface
