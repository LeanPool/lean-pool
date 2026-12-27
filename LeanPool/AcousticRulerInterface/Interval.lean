/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Basic

/-! # Acoustic ruler interface: interval readouts

Interval-valued angle readouts force the width into explicit sharp bounds with endpoints attained; two distances admit a common width exactly when the width intervals overlap, so disjoint intervals falsify the candidate with errors included and no refit; a third distance is predicted inside the scaled interval with exact span.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known ruler
relation and the specified dynamics. No values
are assigned and no data is invented. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; no root or floating point.
-/

namespace LeanPool.AcousticRulerInterface

public section

theorem interval_width_bounds {r d lo hi theta : Rat} (hd : 0 < d) (hlo : lo ≤ theta) (hhi : theta ≤ hi) :
    lo * d - r ≤ recoveredWidth r d theta ∧ recoveredWidth r d theta ≤ hi * d - r := by
  unfold recoveredWidth
  have h1 := Rat.mul_le_mul_of_nonneg_right hlo (show (0 : Rat) ≤ d by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right hhi (show (0 : Rat) ≤ d by grind)
  grind

theorem interval_width_endpoint_lo {r d lo : Rat} (hd : 0 < d) :
    recoveredWidth r d lo = lo * d - r ∧ angle r (lo * d - r) d = lo := by
  constructor
  · rfl
  · have h := angle_recoveredWidth (r := r) (d := d) (theta := lo) hd
    unfold recoveredWidth at h
    exact h

theorem interval_width_endpoint_hi {r d hi : Rat} (hd : 0 < d) :
    recoveredWidth r d hi = hi * d - r ∧ angle r (hi * d - r) d = hi := by
  constructor
  · rfl
  · have h := angle_recoveredWidth (r := r) (d := d) (theta := hi) hd
    unfold recoveredWidth at h
    exact h

theorem interval_width_span {r d lo hi : Rat}  :
    (hi * d - r) - (lo * d - r) = (hi - lo) * d := by
  grind

theorem interval_angle_of_width_bounds {r d lo hi sigma : Rat} (hd : 0 < d) (hlo : lo * d - r ≤ sigma) (hhi : sigma ≤ hi * d - r) :
    lo ≤ angle r sigma d ∧ angle r sigma d ≤ hi := by
  unfold angle
  constructor
  · rw [le_div_iff_of_pos hd]; grind
  · rw [div_le_iff_of_pos hd]; grind

theorem interval_third_between {r sigma d1 d3 lo hi : Rat} (h1 : 0 < d1) (h3 : 0 < d3) (hlo : lo ≤ angle r sigma d1) (hhi : angle r sigma d1 ≤ hi) :
    lo * d1 / d3 ≤ angle r sigma d3 ∧ angle r sigma d3 ≤ hi * d1 / d3 := by
  have hm1 := Rat.mul_le_mul_of_nonneg_right hlo (show (0 : Rat) ≤ d1 by grind)
  have hm2 := Rat.mul_le_mul_of_nonneg_right hhi (show (0 : Rat) ≤ d1 by grind)
  rw [angle_mul_dist h1] at hm1 hm2
  constructor
  · unfold angle
    apply (div_le_div_of_pos h3 h3).mpr
    have hp := Rat.mul_le_mul_of_nonneg_right hm1 (show (0 : Rat) ≤ d3 by grind)
    grind
  · unfold angle
    apply (div_le_div_of_pos h3 h3).mpr
    have hp := Rat.mul_le_mul_of_nonneg_right hm2 (show (0 : Rat) ≤ d3 by grind)
    grind

theorem interval_prediction_span {d1 d3 lo hi : Rat}  :
    hi * d1 / d3 - lo * d1 / d3 = (hi - lo) * d1 / d3 := by
  by_cases h : d3 = 0
  · rw [h]; grind
  · grind

/-- Main: interval angle readout forces width into explicit sharp bounds, endpoints attained, span exact. -/
theorem interval_bounds_sharp {r d lo hi theta : Rat} (hd : 0 < d) (hlo : lo ≤ theta) (hhi : theta ≤ hi) :
    lo * d - r ≤ recoveredWidth r d theta ∧ recoveredWidth r d theta ≤ hi * d - r ∧ angle r (lo * d - r) d = lo ∧ angle r (hi * d - r) d = hi ∧ (hi * d - r) - (lo * d - r) = (hi - lo) * d := by
  obtain ⟨h1, h2⟩ := interval_width_bounds hd hlo hhi
  exact ⟨h1, h2, (interval_width_endpoint_lo hd).2,
    (interval_width_endpoint_hi hd).2, interval_width_span⟩
/-- Main: two interval readouts admit a common width iff the width intervals overlap; disjointness falsifies with errors included. -/
theorem interval_two_distance_feasibility {r d1 d2 lo1 hi1 lo2 hi2 : Rat} (h1 : 0 < d1) (h2 : 0 < d2) (hlo1 : lo1 ≤ hi1) (hlo2 : lo2 ≤ hi2) :
    (∃ sigma : Rat, lo1 ≤ angle r sigma d1 ∧ angle r sigma d1 ≤ hi1 ∧ lo2 ≤ angle r sigma d2 ∧ angle r sigma d2 ≤ hi2) ↔ lo1 * d1 - r ≤ hi2 * d2 - r ∧ lo2 * d2 - r ≤ hi1 * d1 - r := by
  constructor
  · rintro ⟨sigma, ha, hb, hc, hd'⟩
    obtain ⟨x1, x2⟩ := interval_width_bounds h1 ha hb
    obtain ⟨y1, y2⟩ := interval_width_bounds h2 hc hd'
    rw [recoveredWidth_angle h1] at x1 x2
    rw [recoveredWidth_angle h2] at y1 y2
    constructor <;> grind
  · rintro ⟨hc1, hc2⟩
    have hp1 := Rat.mul_le_mul_of_nonneg_right hlo1 (show (0 : Rat) ≤ d1 by grind)
    have hp2 := Rat.mul_le_mul_of_nonneg_right hlo2 (show (0 : Rat) ≤ d2 by grind)
    by_cases hle : lo1 * d1 - r ≤ lo2 * d2 - r
    · refine ⟨lo2 * d2 - r, ?_, ?_, ?_, ?_⟩
      · exact (interval_angle_of_width_bounds (r := r) (d := d1) (lo := lo1) (hi := hi1) (sigma := lo2 * d2 - r) h1 hle hc2).1
      · exact (interval_angle_of_width_bounds (r := r) (d := d1) (lo := lo1) (hi := hi1) (sigma := lo2 * d2 - r) h1 hle hc2).2
      · exact (interval_angle_of_width_bounds (r := r) (d := d2) (lo := lo2) (hi := hi2) (sigma := lo2 * d2 - r) h2 (by grind) (by grind)).1
      · exact (interval_angle_of_width_bounds (r := r) (d := d2) (lo := lo2) (hi := hi2) (sigma := lo2 * d2 - r) h2 (by grind) (by grind)).2
    · refine ⟨lo1 * d1 - r, ?_, ?_, ?_, ?_⟩
      · exact (interval_angle_of_width_bounds (r := r) (d := d1) (lo := lo1) (hi := hi1) (sigma := lo1 * d1 - r) h1 (by grind) (by grind)).1
      · exact (interval_angle_of_width_bounds (r := r) (d := d1) (lo := lo1) (hi := hi1) (sigma := lo1 * d1 - r) h1 (by grind) (by grind)).2
      · exact (interval_angle_of_width_bounds (r := r) (d := d2) (lo := lo2) (hi := hi2) (sigma := lo1 * d1 - r) h2 (by grind) hc1).1
      · exact (interval_angle_of_width_bounds (r := r) (d := d2) (lo := lo2) (hi := hi2) (sigma := lo1 * d1 - r) h2 (by grind) hc1).2
/-- Main: third-distance angle is predicted inside the scaled interval, span scaled by distance ratio exactly. -/
theorem interval_third_distance_prediction {r sigma d1 d3 lo hi : Rat} (h1 : 0 < d1) (h3 : 0 < d3) (hlo : lo ≤ angle r sigma d1) (hhi : angle r sigma d1 ≤ hi) :
    lo * d1 / d3 ≤ angle r sigma d3 ∧ angle r sigma d3 ≤ hi * d1 / d3 ∧ hi * d1 / d3 - lo * d1 / d3 = (hi - lo) * d1 / d3 := by
  obtain ⟨h1', h2'⟩ := interval_third_between h1 h3 hlo hhi
  exact ⟨h1', h2', interval_prediction_span⟩

