/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.AcousticRulerInterface.Evolution
public import LeanPool.AcousticRulerInterface.Interval
public import Mathlib.Basic.ExistsUnique
import LeanPool.ScaleBridge.ThreeFront
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Physical angle bands and timed ruler calibration

Two angle bands constrain a common nonnegative width. Their intersection
predicts every attainable angle at a third positive distance. Timed observations
with a calibrated target width and gain can also separate the ruler and width.
-/

namespace LeanPool.AcousticRulerInterface

public section

/-- The model angle lies in the closed observation band at the specified distance. -/
@[expose] def inAngleBand (r sigma d lo hi : Rat) : Prop :=
  lo ≤ angle r sigma d ∧ angle r sigma d ≤ hi

/-- Lower width endpoint from two angle bands and the nonnegative-width constraint. -/
@[expose] def jointWidthLower (r d1 d2 lo1 lo2 : Rat) : Rat :=
  max (max 0 (lo1 * d1 - r)) (lo2 * d2 - r)

/-- Upper width endpoint from two angle bands. -/
@[expose] def jointWidthUpper (r d1 d2 hi1 hi2 : Rat) : Rat :=
  min (hi1 * d1 - r) (hi2 * d2 - r)

private theorem angle_band_width_iff {r sigma d lo hi : Rat} (hd : 0 < d) :
    inAngleBand r sigma d lo hi ↔ lo * d - r ≤ sigma ∧ sigma ≤ hi * d - r := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have h := interval_width_bounds (r := r) hd hlo hhi
    rwa [recoveredWidth_angle hd] at h
  · rintro ⟨hlo, hhi⟩
    exact interval_angle_of_width_bounds hd hlo hhi

/-- A nonnegative width fits both angle bands exactly when it belongs to the clipped
intersection of their inverse width intervals. -/
theorem physical_joint_width_iff {r sigma d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) :
    (0 ≤ sigma ∧ inAngleBand r sigma d1 lo1 hi1 ∧ inAngleBand r sigma d2 lo2 hi2) ↔
      jointWidthLower r d1 d2 lo1 lo2 ≤ sigma ∧ sigma ≤ jointWidthUpper r d1 d2 hi1 hi2 := by
  simp only [angle_band_width_iff h1, angle_band_width_iff h2,
    jointWidthLower, jointWidthUpper, max_le_iff, le_min_iff]
  tauto

/-- Two angle bands admit a common nonnegative width exactly when their clipped lower
endpoint is no greater than their joint upper endpoint. -/
theorem physical_two_distance_feasible_iff {r d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ inAngleBand r sigma d1 lo1 hi1 ∧
      inAngleBand r sigma d2 lo2 hi2) ↔
      jointWidthLower r d1 d2 lo1 lo2 ≤ jointWidthUpper r d1 d2 hi1 hi2 := by
  constructor
  · rintro ⟨sigma, h⟩
    have hw := (physical_joint_width_iff h1 h2).1 h
    exact hw.1.trans hw.2
  · intro h
    exact ⟨_, (physical_joint_width_iff h1 h2).2 ⟨le_rfl, h⟩⟩

/-- If the common physical width interval is nonempty, both of its endpoints reproduce
both observations within their bands. -/
theorem physical_two_distance_endpoints {r d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2)
    (h : jointWidthLower r d1 d2 lo1 lo2 ≤ jointWidthUpper r d1 d2 hi1 hi2) :
    let lower := jointWidthLower r d1 d2 lo1 lo2
    let upper := jointWidthUpper r d1 d2 hi1 hi2
    (0 ≤ lower ∧ inAngleBand r lower d1 lo1 hi1 ∧ inAngleBand r lower d2 lo2 hi2) ∧
    (0 ≤ upper ∧ inAngleBand r upper d1 lo1 hi1 ∧ inAngleBand r upper d2 lo2 hi2) :=
  ⟨(physical_joint_width_iff h1 h2).2 ⟨le_rfl, h⟩,
    (physical_joint_width_iff h1 h2).2 ⟨h, le_rfl⟩⟩

private theorem angle_width_le_iff {r x y d : Rat} (hd : 0 < d) :
    angle r x d ≤ angle r y d ↔ x ≤ y := by
  change (r + x) / d ≤ (r + y) / d ↔ x ≤ y
  rw [div_le_div_iff_of_pos_right hd, add_le_add_iff_left]

private theorem angle_width_lt_iff {r x y d : Rat} (hd : 0 < d) :
    angle r x d < angle r y d ↔ x < y := by
  change (r + x) / d < (r + y) / d ↔ x < y
  rw [div_lt_div_iff_of_pos_right hd, add_lt_add_iff_left]

/-- The exact third-distance prediction is the closed interval obtained by applying the angle
map to the two joint physical width endpoints. Every rational value in that interval is
attained, including both endpoints when the interval is nonempty. -/
theorem physical_third_prediction_iff {r d1 d2 d3 lo1 hi1 lo2 hi2 theta : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ inAngleBand r sigma d1 lo1 hi1 ∧
      inAngleBand r sigma d2 lo2 hi2 ∧ angle r sigma d3 = theta) ↔
      angle r (jointWidthLower r d1 d2 lo1 lo2) d3 ≤ theta ∧
        theta ≤ angle r (jointWidthUpper r d1 d2 hi1 hi2) d3 := by
  constructor
  · rintro ⟨sigma, hs, hb1, hb2, rfl⟩
    have hw := (physical_joint_width_iff h1 h2).1 ⟨hs, hb1, hb2⟩
    exact ⟨(angle_width_le_iff h3).2 hw.1, (angle_width_le_iff h3).2 hw.2⟩
  · rintro ⟨hlo, hhi⟩
    have hangle := angle_recoveredWidth (r := r) (theta := theta) h3
    have h := (physical_joint_width_iff h1 h2).2
      ⟨(angle_width_le_iff h3).1 (hangle ▸ hlo),
        (angle_width_le_iff h3).1 (hangle ▸ hhi)⟩
    exact ⟨_, h.1, h.2.1, h.2.2, hangle⟩

/-- Compared to the physical prediction from the first band, the second band raises the
lower endpoint exactly when its inverse lower bound exceeds the first clipped lower bound.
It lowers the upper endpoint exactly when its inverse upper bound is smaller. When the
joint prediction is feasible, either strict endpoint improvement is equivalent to a
strictly smaller prediction span. -/
theorem physical_third_prediction_tightening {r d1 d2 d3 lo1 hi1 lo2 hi2 : Rat}
    (h3 : 0 < d3) :
    let firstLo := max 0 (lo1 * d1 - r)
    let firstHi := hi1 * d1 - r
    let jointLo := jointWidthLower r d1 d2 lo1 lo2
    let jointHi := jointWidthUpper r d1 d2 hi1 hi2
    (angle r firstLo d3 < angle r jointLo d3 ↔ firstLo < lo2 * d2 - r) ∧
    (angle r jointHi d3 < angle r firstHi d3 ↔ hi2 * d2 - r < firstHi) ∧
    (angle r jointHi d3 - angle r jointLo d3 < angle r firstHi d3 - angle r firstLo d3 ↔
      firstLo < lo2 * d2 - r ∨ hi2 * d2 - r < firstHi) := by
  dsimp only
  have hlo : angle r (max 0 (lo1 * d1 - r)) d3 ≤
      angle r (jointWidthLower r d1 d2 lo1 lo2) d3 :=
    (angle_width_le_iff h3).2 (le_max_left _ _)
  have hhi : angle r (jointWidthUpper r d1 d2 hi1 hi2) d3 ≤
      angle r (hi1 * d1 - r) d3 := (angle_width_le_iff h3).2 (min_le_left _ _)
  have lower : angle r (max 0 (lo1 * d1 - r)) d3 <
      angle r (jointWidthLower r d1 d2 lo1 lo2) d3 ↔
      max 0 (lo1 * d1 - r) < lo2 * d2 - r := by
    rw [angle_width_lt_iff h3, jointWidthLower, lt_max_iff, or_iff_right (lt_irrefl _)]
  have upper : angle r (jointWidthUpper r d1 d2 hi1 hi2) d3 < angle r (hi1 * d1 - r) d3 ↔
      hi2 * d2 - r < hi1 * d1 - r := by
    rw [angle_width_lt_iff h3, jointWidthUpper, min_lt_iff, or_iff_right (lt_irrefl _)]
  refine ⟨lower, upper, ?_⟩
  rw [← lower, ← upper]
  constructor
  · intro h
    rcases lt_or_eq_of_le hlo with hl | hl
    · exact Or.inl hl
    · exact Or.inr (by linarith only [h, hl])
  · rintro (hl | hu)
    · linarith only [hl, hhi]
    · linarith only [hu, hlo]

/-- Initial width reconstructed from two successive absolute angles, their known distances,
and the calibrated relaxation target and gain. -/
@[expose] def timedInitialWidth (target gain d0 d1 theta0 theta1 : Rat) : Rat :=
  target - (theta1 * d1 - theta0 * d0) / gain

/-- Ruler reconstructed from the same two readings after recovering the initial width. -/
@[expose] def timedRuler (target gain d0 d1 theta0 theta1 : Rat) : Rat :=
  recoveredRuler (timedInitialWidth target gain d0 d1 theta0 theta1) d0 theta0

/-- Two absolute angle observations before and after one calibrated relaxation step
separately identify the ruler and initial width. The distances may differ. -/
theorem timed_ruler_width_recovery {r x target gain d0 d1 theta0 theta1 : Rat}
    (h0 : 0 < d0) (h1 : 0 < d1) (hg : gain ≠ 0)
    (hnear : angle r x d0 = theta0)
    (hnext : angle r (widthIter target gain x 1) d1 = theta1) :
    x = timedInitialWidth target gain d0 d1 theta0 theta1 ∧
      r = timedRuler target gain d0 d1 theta0 theta1 := by
  have e0 : theta0 * d0 = r + x := hnear ▸ angle_mul_dist h0
  have e1 : theta1 * d1 = r + (x + gain * (target - x)) := by
    have eh := angle_mul_dist (r := r) (sigma := widthIter target gain x 1) h1
    rwa [hnext, widthIter_one] at eh
  have first : ScaleBridge.loadModel x r 1 = theta0 * d0 := by
    unfold ScaleBridge.loadModel
    linarith only [e0]
  have second : ScaleBridge.loadModel x r (1 - gain) = theta1 * d1 - gain * target := by
    unfold ScaleBridge.loadModel
    linarith only [e1, mul_comm gain target, mul_comm gain x]
  have distinct : (1 : Rat) ≠ 1 - gain := by grind
  obtain ⟨slope, intercept⟩ := ScaleBridge.slope_forced distinct first second
  have recovered : ScaleBridge.slopeOf 1 (1 - gain) (theta0 * d0)
      (theta1 * d1 - gain * target) = timedInitialWidth target gain d0 d1 theta0 theta1 := by
    unfold ScaleBridge.slopeOf timedInitialWidth
    have denominator : 1 - gain - 1 = -gain := by ring
    rw [denominator]
    field_simp [hg]
    ring
  exact ⟨slope.trans recovered, by
    rw [intercept, ScaleBridge.interceptOf, recovered, timedRuler, recoveredRuler, mul_one]⟩

/-- For a nonnegative target and gain in (0, 2], two timed angles at known positive distances
fit a unique positive ruler with an entirely nonnegative trajectory exactly when the
reconstructed ruler is positive and the first two reconstructed widths are nonnegative. -/
theorem timed_ruler_width_feasible_iff {target gain d0 d1 theta0 theta1 : Rat}
    (h0 : 0 < d0) (h1 : 0 < d1) (hg : 0 < gain) (hg2 : gain ≤ 2) (ht : 0 ≤ target) :
    (∃! state : Rat × Rat, 0 < state.1 ∧ (∀ n : Nat, 0 ≤ widthIter target gain state.2 n) ∧
      angle state.1 state.2 d0 = theta0 ∧
      angle state.1 (widthIter target gain state.2 1) d1 = theta1) ↔
    0 < timedRuler target gain d0 d1 theta0 theta1 ∧
      0 ≤ timedInitialWidth target gain d0 d1 theta0 theta1 ∧
      0 ≤ theta1 * d1 - timedRuler target gain d0 d1 theta0 theta1 := by
  constructor
  · rintro ⟨⟨r, x⟩, ⟨hr, hxs, hnear, hnext⟩, _⟩
    obtain ⟨hx, hr'⟩ := timed_ruler_width_recovery h0 h1 hg.ne' hnear hnext
    have e : theta1 * d1 = r + widthIter target gain x 1 := hnext ▸ angle_mul_dist h1
    have hw : 0 ≤ theta1 * d1 - r := by linarith only [e, hxs 1]
    exact ⟨hr' ▸ hr, hx ▸ hxs 0, hr' ▸ hw⟩
  · rintro ⟨hr, hx, hfirst⟩
    let r := timedRuler target gain d0 d1 theta0 theta1
    let x := timedInitialWidth target gain d0 d1 theta0 theta1
    have hnear : angle r x d0 = theta0 := angle_recoveredRuler h0
    have hstep : theta1 * d1 - theta0 * d0 = gain * (target - x) := by
      have h : (theta1 * d1 - theta0 * d0) / gain = target - x := by
        dsimp only [x, timedInitialWidth]
        linarith
      simpa only [mul_comm (target - x) gain] using (div_eq_iff hg.ne').1 h
    have hnext : angle r (widthIter target gain x 1) d1 = theta1 := by
      have e0 : theta0 * d0 = r + x := hnear ▸ angle_mul_dist h0
      change (r + widthIter target gain x 1) / d1 = theta1
      rw [widthIter_one, div_eq_iff h1.ne']
      linarith only [e0, hstep]
    have hwidthOne : 0 ≤ widthIter target gain x 1 := by
      have e : theta1 * d1 = r + widthIter target gain x 1 := hnext ▸ angle_mul_dist h1
      change 0 ≤ theta1 * d1 - r at hfirst
      linarith only [e, hfirst]
    have hall := (widthIter_physical_iff ht hg.le hg2).2
      ⟨hx, widthIter_one target gain x ▸ hwidthOne⟩
    refine ⟨(r, x), ⟨hr, hall, hnear, hnext⟩, ?_⟩
    rintro ⟨r', x'⟩ ⟨_, _, hnear', hnext'⟩
    have h := timed_ruler_width_recovery h0 h1 hg.ne' hnear' hnext'
    exact Prod.ext h.2 h.1

/-- With the target width known only to lie in a closed band, the two successive readings
admit a physical trajectory precisely when the least candidate target lies in the band and
gives a positive ruler. The lower cutoff enforces nonnegativity of the target and both observed
widths. -/
theorem timed_target_band_feasible_iff {lo hi gain d0 d1 theta0 theta1 : Rat}
    (h0 : 0 < d0) (h1 : 0 < d1) (hg : 0 < gain) (hg2 : gain ≤ 2) :
    (∃ target : Rat, lo ≤ target ∧ target ≤ hi ∧ 0 ≤ target ∧
      ∃! state : Rat × Rat, 0 < state.1 ∧ (∀ n : Nat, 0 ≤ widthIter target gain state.2 n) ∧
        angle state.1 state.2 d0 = theta0 ∧
        angle state.1 (widthIter target gain state.2 1) d1 = theta1) ↔
      let difference := theta1 * d1 - theta0 * d0
      let offset := difference / gain
      let lower := max (max lo 0) (max offset (offset - difference))
      lower ≤ hi ∧ lower < theta0 * d0 + offset := by
  dsimp only
  let difference := theta1 * d1 - theta0 * d0
  let offset := difference / gain
  let lower := max (max lo 0) (max offset (offset - difference))
  have feasible (target : Rat) (ht : 0 ≤ target) :
      (∃! state : Rat × Rat, 0 < state.1 ∧ (∀ n : Nat, 0 ≤ widthIter target gain state.2 n) ∧
        angle state.1 state.2 d0 = theta0 ∧
        angle state.1 (widthIter target gain state.2 1) d1 = theta1) ↔
      offset ≤ target ∧ offset - difference ≤ target ∧ target < theta0 * d0 + offset := by
    rw [timed_ruler_width_feasible_iff h0 h1 hg hg2 ht]
    change (0 < theta0 * d0 - (target - offset) ∧ 0 ≤ target - offset ∧
      0 ≤ theta1 * d1 - (theta0 * d0 - (target - offset))) ↔ _
    dsimp only [difference]
    constructor
    · rintro ⟨ruler_pos, initial_nonneg, next_nonneg⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨initial_bound, next_bound, ruler_bound⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  change _ ↔ lower ≤ hi ∧ lower < theta0 * d0 + offset
  constructor
  · rintro ⟨target, hlo, hhi, ht, fit⟩
    obtain ⟨initial_bound, next_bound, ruler_bound⟩ := (feasible target ht).1 fit
    have least : lower ≤ target := max_le (max_le hlo ht) (max_le initial_bound next_bound)
    exact ⟨least.trans hhi, least.trans_lt ruler_bound⟩
  · rintro ⟨hhi, ruler_bound⟩
    have ht : 0 ≤ lower := (le_max_right lo 0).trans (le_max_left _ _)
    have initial_bound : offset ≤ lower := (le_max_left _ _).trans (le_max_right _ _)
    have next_bound : offset - difference ≤ lower := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨lower, (le_max_left lo 0).trans (le_max_left _ _), hhi, ht,
      (feasible lower ht).2 ⟨initial_bound, next_bound, ruler_bound⟩⟩

end

end LeanPool.AcousticRulerInterface
