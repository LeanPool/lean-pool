/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.HubbleInterfaceReadout.Basic

/-! # Interval-valued readouts: sharp feasibility bounds

Candidate model only. Claims only what Lean proves.
No added numbers: distances and interval endpoints
are declared inputs; every bound below falls out of
the known Hubble relation and the candidate offset.

Real readouts arrive with uncertainty, not as exact
points. This module is the observation layer the
exact two-distance identification lacks: each
readout is known only to lie in a declared interval
at a declared positive distance. The feasible
(rate, offset) pairs are then a convex set, and the
question is what the intervals actually force.

Proved here: the offset and the rate each lie in an
explicit interval, both endpoints are attained at
readout corners, every intermediate value is
attained, and the interval widths are exact
functions of the readout widths and the inverse-
distance gap. Attaining an offset endpoint forces
the opposite rate endpoint, so the two projections
are sharp but not independent. The offset sign is
forced exactly when the near and far readout
intervals are disjoint in the matching order, and
zero offset is feasible exactly when they overlap.
A third readout between the two distances is
predicted inside a convex combination of the two
intervals, with no uncertainty amplification; a
third readout beyond the far distance is predicted
inside an extrapolated interval whose width strictly
exceeds the far readout width when either input interval has positive width. In both cases a
third interval is feasible exactly when it overlaps
the predicted interval, so disjointness falsifies
the candidate with errors included, no refit.
Finally the offset uncertainty strictly shrinks as
the second distance moves farther out, is amplified
by an exact factor at the midpoint distance, and is
unbounded as the second distance approaches the
first when the input intervals have positive total width.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout.
-/

namespace LeanPool.HubbleInterfaceReadout

public section

/-! ## Definitions -/

/-- A pair (rate, offset) is feasible for interval
readouts when its apparent rate at each distance
lies in the declared interval there. -/
@[expose] def feasibleReadout
    (d1 d2 lo1 hi1 lo2 hi2 H u : Rat) : Prop :=
  lo1 ≤ apparent H d1 u ∧ apparent H d1 u ≤ hi1
    ∧ lo2 ≤ apparent H d2 u ∧ apparent H d2 u ≤ hi2

/-- Inverse-distance gap between the two readout
distances. Positive when the first distance is the
nearer one. -/
@[expose] def invGap (d1 d2 : Rat) : Rat :=
  1 / d1 - 1 / d2

/-- Lowest offset any feasible pair can carry: near
readout at its low end, far readout at its high
end. -/
@[expose] def offsetLo (d1 d2 lo1 hi2 : Rat) : Rat :=
  (lo1 - hi2) / invGap d1 d2

/-- Highest offset any feasible pair can carry. -/
@[expose] def offsetHi (d1 d2 hi1 lo2 : Rat) : Rat :=
  (hi1 - lo2) / invGap d1 d2

/-- Lowest rate any feasible pair can carry. -/
@[expose] def rateLo (d1 d2 hi1 lo2 : Rat) : Rat :=
  (lo2 / d1 - hi1 / d2) / invGap d1 d2

/-- Highest rate any feasible pair can carry. -/
@[expose] def rateHi (d1 d2 lo1 hi2 : Rat) : Rat :=
  (hi2 / d1 - lo1 / d2) / invGap d1 d2

/-- Weight of the near readout in the apparent rate
at a third distance, by linear interpolation in
inverse distance. -/
@[expose] def weightNear (d1 d2 d3 : Rat) : Rat :=
  (1 / d3 - 1 / d2) / invGap d1 d2

/-- Weight of the far readout at a third distance.
The two weights sum to one. -/
@[expose] def weightFar (d1 d2 d3 : Rat) : Rat :=
  (1 / d1 - 1 / d3) / invGap d1 d2

/-- Predicted low end at a third distance between
the two readout distances. -/
@[expose] def predLoBetween
    (d1 d2 d3 lo1 lo2 : Rat) : Rat :=
  weightNear d1 d2 d3 * lo1 + weightFar d1 d2 d3 * lo2

/-- Predicted high end between the distances. -/
@[expose] def predHiBetween
    (d1 d2 d3 hi1 hi2 : Rat) : Rat :=
  weightNear d1 d2 d3 * hi1 + weightFar d1 d2 d3 * hi2

/-- Predicted low end at a third distance beyond
the far readout distance: extrapolation flips the
near weight negative, so the near high end gives
the low prediction. -/
@[expose] def predLoBeyond
    (d1 d2 d3 hi1 lo2 : Rat) : Rat :=
  weightNear d1 d2 d3 * hi1 + weightFar d1 d2 d3 * lo2

/-- Predicted high end beyond the far distance. -/
@[expose] def predHiBeyond
    (d1 d2 d3 lo1 hi2 : Rat) : Rat :=
  weightNear d1 d2 d3 * lo1 + weightFar d1 d2 d3 * hi2

/-! ## Helpers -/

theorem div_le_iff_pos {a b c : Rat} (hb : 0 < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h2 := Rat.mul_le_mul_of_nonneg_right h
      (by grind : (0 : Rat) ≤ b)
    have e : a / b * b = a := by grind
    grind
  · intro h
    by_cases hc : a / b ≤ c
    · exact hc
    · exfalso
      have hlt : c < a / b := by grind
      rw [Rat.lt_div_iff hb] at hlt
      grind

theorem le_div_iff_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h2 := Rat.mul_le_mul_of_nonneg_right h
      (by grind : (0 : Rat) ≤ c)
    have e : b / c * c = b := by grind
    grind
  · intro h
    by_cases hc2 : a ≤ b / c
    · exact hc2
    · exfalso
      have hlt : b / c < a := by grind
      rw [Rat.div_lt_iff hc] at hlt
      grind

theorem mul_cancel_right {a b c : Rat}
    (_hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  grind

theorem invGap_pos {d1 d2 : Rat}
    (h1 : 0 < d1) (h2 : d1 < d2) :
    0 < invGap d1 d2 := by
  unfold invGap
  have e : (1 : Rat) / d1 - 1 / d2
      = (d2 - d1) / (d1 * d2) := by grind
  rw [e]
  exact div_pos_of_pos_of_pos (by grind)
    (Rat.mul_pos h1 (by grind))

theorem apparent_diff_invGap {H d1 d2 u : Rat}
    (_h1 : d1 ≠ 0) (_h2 : d2 ≠ 0) :
    apparent H d1 u - apparent H d2 u
      = u * invGap d1 d2 := by
  rw [apparent_eq _h1, apparent_eq _h2]
  unfold invGap
  grind

theorem rate_identity {H d1 d2 u : Rat}
    (_h1 : d1 ≠ 0) (_h2 : d2 ≠ 0) :
    apparent H d2 u / d1 - apparent H d1 u / d2
      = H * invGap d1 d2 := by
  rw [apparent_eq _h1, apparent_eq _h2]
  unfold invGap
  grind

theorem recoveredRate_eq {d1 d2 a1 a2 : Rat}
    (_h1 : d1 ≠ 0) (_h2 : d2 ≠ 0)
    (_hg : invGap d1 d2 ≠ 0) :
    recoveredRate d1 d2 a1 a2
      = (a2 / d1 - a1 / d2) / invGap d1 d2 := by
  unfold recoveredRate recoveredOffset invGap at *
  grind

theorem div_le_div_same {a b d : Rat}
    (hd : 0 < d) (h : a ≤ b) : a / d ≤ b / d := by
  rw [div_le_iff_pos hd]
  have e : b / d * d = b := by grind
  grind

/-- The feasible set is convex: a convex combination
of two feasible pairs is feasible, because the
apparent rate is linear in rate and offset. -/
theorem feasible_convex
    {d1 d2 lo1 hi1 lo2 hi2 H1 u1 H2 u2 t : Rat}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf1 : feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H1 u1)
    (hf2 : feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H2 u2) :
    feasibleReadout d1 d2 lo1 hi1 lo2 hi2
      ((1 - t) * H1 + t * H2) ((1 - t) * u1 + t * u2) := by
  obtain ⟨ha1, hb1, hc1, hd1'⟩ := hf1
  obtain ⟨ha2, hb2, hc2, hd2'⟩ := hf2
  have happ : ∀ d : Rat, d ≠ 0 →
      apparent ((1 - t) * H1 + t * H2) d
          ((1 - t) * u1 + t * u2)
        = (1 - t) * apparent H1 d u1
          + t * apparent H2 d u2 := by
    intro d hd
    rw [apparent_eq hd, apparent_eq hd, apparent_eq hd]
    grind
  have h1t : (0 : Rat) ≤ 1 - t := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [happ d1 hd1]
    have x1 := Rat.mul_le_mul_of_nonneg_left ha1 h1t
    have x2 := Rat.mul_le_mul_of_nonneg_left ha2 ht0
    grind
  · rw [happ d1 hd1]
    have x1 := Rat.mul_le_mul_of_nonneg_left hb1 h1t
    have x2 := Rat.mul_le_mul_of_nonneg_left hb2 ht0
    grind
  · rw [happ d2 hd2]
    have x1 := Rat.mul_le_mul_of_nonneg_left hc1 h1t
    have x2 := Rat.mul_le_mul_of_nonneg_left hc2 ht0
    grind
  · rw [happ d2 hd2]
    have x1 := Rat.mul_le_mul_of_nonneg_left hd1' h1t
    have x2 := Rat.mul_le_mul_of_nonneg_left hd2' ht0
    grind

/-- Every value between the apparent rates of two
feasible pairs at a third distance is attained by
a feasible pair. -/
theorem attain_between_apparent
    {d1 d2 d3 lo1 hi1 lo2 hi2 H1 u1 H2 u2 a : Rat}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
    (hf1 : feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H1 u1)
    (hf2 : feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H2 u2)
    (ha1 : apparent H1 d3 u1 ≤ a)
    (ha2 : a ≤ apparent H2 d3 u2) :
    ∃ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
        ∧ apparent H d3 u = a := by
  by_cases heq : apparent H1 d3 u1 = apparent H2 d3 u2
  · exact ⟨H1, u1, hf1, by grind⟩
  · have hpos : 0 < apparent H2 d3 u2
        - apparent H1 d3 u1 := by grind
    obtain ⟨t, ht⟩ : ∃ t : Rat, t = (a - apparent H1 d3 u1)
      / (apparent H2 d3 u2 - apparent H1 d3 u1) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact div_nonneg_of_nonneg_of_pos (by grind) hpos
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_iff_pos hpos]
      grind
    refine ⟨(1 - t) * H1 + t * H2,
      (1 - t) * u1 + t * u2,
      feasible_convex hd1 hd2 ht0 ht1 hf1 hf2, ?_⟩
    have happ : apparent ((1 - t) * H1 + t * H2) d3
          ((1 - t) * u1 + t * u2)
        = (1 - t) * apparent H1 d3 u1
          + t * apparent H2 d3 u2 := by
      rw [apparent_eq hd3, apparent_eq hd3, apparent_eq hd3]
      grind
    rw [happ]
    have htmul : t * (apparent H2 d3 u2
        - apparent H1 d3 u1)
        = a - apparent H1 d3 u1 := by
      rw [ht]
      grind
    clear hf1 hf2 hd1 hd2 hd3 ht ht0 ht1 hpos heq
    grind

/-! ## Corners and bounds -/

theorem feasible_corner_lo
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2) :
    feasibleReadout d1 d2 lo1 hi1 lo2 hi2
        (rateHi d1 d2 lo1 hi2) (offsetLo d1 d2 lo1 hi2)
      ∧ apparent (rateHi d1 d2 lo1 hi2) d1
          (offsetLo d1 d2 lo1 hi2) = lo1
      ∧ apparent (rateHi d1 d2 lo1 hi2) d2
          (offsetLo d1 d2 lo1 hi2) = hi2 := by
  have hg : invGap d1 d2 ≠ 0 :=
    by have := invGap_pos hd1 hd12; grind
  have hrate : rateHi d1 d2 lo1 hi2
      = recoveredRate d1 d2 lo1 hi2 := by
    rw [recoveredRate_eq (by grind) (by grind) hg]
    rfl
  have hoff : offsetLo d1 d2 lo1 hi2
      = recoveredOffset d1 d2 lo1 hi2 := rfl
  rw [hrate, hoff]
  have hrec := apparent_recovered (d1 := d1) (d2 := d2)
    (a1 := lo1) (a2 := hi2) (by grind) (by grind)
    (by grind)
  exact ⟨⟨by grind, by grind, by grind, by grind⟩,
    hrec.1, hrec.2⟩

theorem feasible_corner_hi
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2) :
    feasibleReadout d1 d2 lo1 hi1 lo2 hi2
        (rateLo d1 d2 hi1 lo2) (offsetHi d1 d2 hi1 lo2)
      ∧ apparent (rateLo d1 d2 hi1 lo2) d1
          (offsetHi d1 d2 hi1 lo2) = hi1
      ∧ apparent (rateLo d1 d2 hi1 lo2) d2
          (offsetHi d1 d2 hi1 lo2) = lo2 := by
  have hg : invGap d1 d2 ≠ 0 :=
    by have := invGap_pos hd1 hd12; grind
  have hrate : rateLo d1 d2 hi1 lo2
      = recoveredRate d1 d2 hi1 lo2 := by
    rw [recoveredRate_eq (by grind) (by grind) hg]
    rfl
  have hoff : offsetHi d1 d2 hi1 lo2
      = recoveredOffset d1 d2 hi1 lo2 := rfl
  rw [hrate, hoff]
  have hrec := apparent_recovered (d1 := d1) (d2 := d2)
    (a1 := hi1) (a2 := lo2) (by grind) (by grind)
    (by grind)
  exact ⟨⟨by grind, by grind, by grind, by grind⟩,
    hrec.1, hrec.2⟩

theorem bounds_of_feasible
    {d1 d2 lo1 hi1 lo2 hi2 H u : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hf : feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u) :
    offsetLo d1 d2 lo1 hi2 ≤ u
      ∧ u ≤ offsetHi d1 d2 hi1 lo2
      ∧ rateLo d1 d2 hi1 lo2 ≤ H
      ∧ H ≤ rateHi d1 d2 lo1 hi2 := by
  obtain ⟨ha1, hb1, hc2, hd2'⟩ := hf
  have hg := invGap_pos hd1 hd12
  have hdiff := apparent_diff_invGap (H := H) (u := u)
    (d1 := d1) (d2 := d2) (by grind) (by grind)
  have hrate := rate_identity (H := H) (u := u)
    (d1 := d1) (d2 := d2) (by grind) (by grind)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold offsetLo
    rw [div_le_iff_pos hg]
    grind
  · unfold offsetHi
    rw [le_div_iff_pos hg]
    grind
  · unfold rateLo
    rw [div_le_iff_pos hg]
    have x1 := div_le_div_same hd1 hc2
    have x2 := div_le_div_same (by grind : 0 < d2) hb1
    grind
  · unfold rateHi
    rw [le_div_iff_pos hg]
    have x1 := div_le_div_same hd1 hd2'
    have x2 := div_le_div_same (by grind : 0 < d2) ha1
    grind

theorem offset_width
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (_hg : invGap d1 d2 ≠ 0) :
    offsetHi d1 d2 hi1 lo2 - offsetLo d1 d2 lo1 hi2
      = ((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2 := by
  unfold offsetHi offsetLo
  grind

theorem rate_width
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (_hg : invGap d1 d2 ≠ 0) :
    rateHi d1 d2 lo1 hi2 - rateLo d1 d2 hi1 lo2
      = ((hi2 - lo2) / d1 + (hi1 - lo1) / d2)
        / invGap d1 d2 := by
  unfold rateHi rateLo
  grind

/-- Attaining the high offset endpoint forces both
readouts to their corners and the rate to its low
endpoint: the projections are not independent. -/
theorem corner_hi_forced
    {d1 d2 lo1 hi1 lo2 hi2 H u : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hf : feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u)
    (hu : u = offsetHi d1 d2 hi1 lo2) :
    apparent H d1 u = hi1 ∧ apparent H d2 u = lo2
      ∧ H = rateLo d1 d2 hi1 lo2 := by
  obtain ⟨ha1, hb1, hc2, hd2'⟩ := hf
  have hg := invGap_pos hd1 hd12
  have hdiff := apparent_diff_invGap (H := H) (u := u)
    (d1 := d1) (d2 := d2) (by grind) (by grind)
  have hrate := rate_identity (H := H) (u := u)
    (d1 := d1) (d2 := d2) (by grind) (by grind)
  have humul : u * invGap d1 d2 = hi1 - lo2 := by
    rw [hu]
    unfold offsetHi
    grind
  have hsum : apparent H d1 u - apparent H d2 u
      = hi1 - lo2 := by rw [hdiff]; exact humul
  have ha_eq : apparent H d1 u = hi1 := by
    clear hu hd1 hd12 hrate hdiff humul hg
    grind
  have hb_eq : apparent H d2 u = lo2 := by
    clear hu hd1 hd12 hrate hdiff humul hg
    grind
  have hHmul : H * invGap d1 d2
      = rateLo d1 d2 hi1 lo2 * invGap d1 d2 := by
    unfold rateLo
    have e : (lo2 / d1 - hi1 / d2) / invGap d1 d2
        * invGap d1 d2 = lo2 / d1 - hi1 / d2 := by grind
    rw [e]
    rw [ha_eq, hb_eq] at hrate
    exact hrate.symm
  have hH : H = rateLo d1 d2 hi1 lo2 :=
    mul_cancel_right (by grind) hHmul
  exact ⟨ha_eq, hb_eq, hH⟩

theorem corner_lo_forced
    {d1 d2 lo1 hi1 lo2 hi2 H u : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hf : feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u)
    (hu : u = offsetLo d1 d2 lo1 hi2) :
    apparent H d1 u = lo1 ∧ apparent H d2 u = hi2
      ∧ H = rateHi d1 d2 lo1 hi2 := by
  obtain ⟨ha1, hb1, hc2, hd2'⟩ := hf
  have hg := invGap_pos hd1 hd12
  have hdiff := apparent_diff_invGap (H := H) (u := u)
    (d1 := d1) (d2 := d2) (by grind) (by grind)
  have hrate := rate_identity (H := H) (u := u)
    (d1 := d1) (d2 := d2) (by grind) (by grind)
  have humul : u * invGap d1 d2 = lo1 - hi2 := by
    rw [hu]
    unfold offsetLo
    grind
  have hsum : apparent H d1 u - apparent H d2 u
      = lo1 - hi2 := by rw [hdiff]; exact humul
  have ha_eq : apparent H d1 u = lo1 := by
    clear hu hd1 hd12 hrate hdiff humul hg
    grind
  have hb_eq : apparent H d2 u = hi2 := by
    clear hu hd1 hd12 hrate hdiff humul hg
    grind
  have hHmul : H * invGap d1 d2
      = rateHi d1 d2 lo1 hi2 * invGap d1 d2 := by
    unfold rateHi
    have e : (hi2 / d1 - lo1 / d2) / invGap d1 d2
        * invGap d1 d2 = hi2 / d1 - lo1 / d2 := by grind
    rw [e]
    rw [ha_eq, hb_eq] at hrate
    exact hrate.symm
  have hH : H = rateHi d1 d2 lo1 hi2 :=
    mul_cancel_right (by grind) hHmul
  exact ⟨ha_eq, hb_eq, hH⟩

/-! ## Main: sharp interval bounds -/

/-- Main: interval readouts at two positive distances
force the offset and the rate into explicit intervals.
Both endpoints of each are attained at readout
corners, every intermediate offset and every
intermediate rate is attained by a feasible pair, the
widths are exact, and attaining an offset endpoint
forces the opposite rate endpoint. The bounds are
sharp, and the projections are not independent. -/
theorem interval_bounds_sharp
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2) :
    (∀ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
      offsetLo d1 d2 lo1 hi2 ≤ u
        ∧ u ≤ offsetHi d1 d2 hi1 lo2
        ∧ rateLo d1 d2 hi1 lo2 ≤ H
        ∧ H ≤ rateHi d1 d2 lo1 hi2)
      ∧ (∃ H : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H
            (offsetLo d1 d2 lo1 hi2)
          ∧ H = rateHi d1 d2 lo1 hi2)
      ∧ (∃ H : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H
            (offsetHi d1 d2 hi1 lo2)
          ∧ H = rateLo d1 d2 hi1 lo2)
      ∧ (∀ u : Rat, offsetLo d1 d2 lo1 hi2 ≤ u →
        u ≤ offsetHi d1 d2 hi1 lo2 →
        ∃ H : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u)
      ∧ (∀ H : Rat, rateLo d1 d2 hi1 lo2 ≤ H →
        H ≤ rateHi d1 d2 lo1 hi2 →
        ∃ u : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u)
      ∧ offsetHi d1 d2 hi1 lo2 - offsetLo d1 d2 lo1 hi2
        = ((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2
      ∧ rateHi d1 d2 lo1 hi2 - rateLo d1 d2 hi1 lo2
        = ((hi2 - lo2) / d1 + (hi1 - lo1) / d2)
          / invGap d1 d2
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        u = offsetHi d1 d2 hi1 lo2 →
        apparent H d1 u = hi1 ∧ apparent H d2 u = lo2
          ∧ H = rateLo d1 d2 hi1 lo2)
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        u = offsetLo d1 d2 lo1 hi2 →
        apparent H d1 u = lo1 ∧ apparent H d2 u = hi2
          ∧ H = rateHi d1 d2 lo1 hi2) := by
  have hg : invGap d1 d2 ≠ 0 :=
    by have := invGap_pos hd1 hd12; grind
  have hcornerLo := feasible_corner_lo hd1 hd12 hw1 hw2
  have hcornerHi := feasible_corner_hi hd1 hd12 hw1 hw2
  refine ⟨fun H u hf => bounds_of_feasible hd1 hd12 hf,
    ⟨rateHi d1 d2 lo1 hi2, hcornerLo.1, rfl⟩,
    ⟨rateLo d1 d2 hi1 lo2, hcornerHi.1, rfl⟩,
    ?_, ?_, offset_width hg, rate_width hg,
    fun H u hf hu => corner_hi_forced hd1 hd12 hf hu,
    fun H u hf hu => corner_lo_forced hd1 hd12 hf hu⟩
  · intro u hu1 hu2
    by_cases heq : offsetLo d1 d2 lo1 hi2
        = offsetHi d1 d2 hi1 lo2
    · exact ⟨rateHi d1 d2 lo1 hi2, by
        have : u = offsetLo d1 d2 lo1 hi2 := by grind
        rw [this]
        exact hcornerLo.1⟩
    · have hwidth : 0 < offsetHi d1 d2 hi1 lo2
          - offsetLo d1 d2 lo1 hi2 := by
        have hb := bounds_of_feasible hd1 hd12
          hcornerLo.1
        grind
      obtain ⟨t, ht⟩ : ∃ t : Rat, t
          = (u - offsetLo d1 d2 lo1 hi2)
            / (offsetHi d1 d2 hi1 lo2
              - offsetLo d1 d2 lo1 hi2) := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := by
        rw [ht]
        exact div_nonneg_of_nonneg_of_pos (by grind)
          hwidth
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_iff_pos hwidth]
        grind
      have hfeas := feasible_convex (by grind : d1 ≠ 0)
        (by grind : d2 ≠ 0) ht0 ht1 hcornerLo.1
        hcornerHi.1
      have hu_eq : (1 - t) * offsetLo d1 d2 lo1 hi2
          + t * offsetHi d1 d2 hi1 lo2 = u := by
        have htmul : t * (offsetHi d1 d2 hi1 lo2
            - offsetLo d1 d2 lo1 hi2)
            = u - offsetLo d1 d2 lo1 hi2 := by
          rw [ht]
          grind
        clear hfeas ht ht0 ht1 hwidth heq
        grind
      rw [hu_eq] at hfeas
      exact ⟨_, hfeas⟩
  · intro H hH1 hH2
    by_cases heq : rateLo d1 d2 hi1 lo2
        = rateHi d1 d2 lo1 hi2
    · exact ⟨offsetHi d1 d2 hi1 lo2, by
        have : H = rateLo d1 d2 hi1 lo2 := by grind
        rw [this]
        exact hcornerHi.1⟩
    · have hwidth : 0 < rateHi d1 d2 lo1 hi2
          - rateLo d1 d2 hi1 lo2 := by
        have hb := bounds_of_feasible hd1 hd12
          hcornerHi.1
        grind
      obtain ⟨t, ht⟩ : ∃ t : Rat, t
          = (H - rateLo d1 d2 hi1 lo2)
            / (rateHi d1 d2 lo1 hi2
              - rateLo d1 d2 hi1 lo2) := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := by
        rw [ht]
        exact div_nonneg_of_nonneg_of_pos (by grind)
          hwidth
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_iff_pos hwidth]
        grind
      have hfeas := feasible_convex (by grind : d1 ≠ 0)
        (by grind : d2 ≠ 0) ht0 ht1 hcornerHi.1
        hcornerLo.1
      have hH_eq : (1 - t) * rateLo d1 d2 hi1 lo2
          + t * rateHi d1 d2 lo1 hi2 = H := by
        have htmul : t * (rateHi d1 d2 lo1 hi2
            - rateLo d1 d2 hi1 lo2)
            = H - rateLo d1 d2 hi1 lo2 := by
          rw [ht]
          grind
        clear hfeas ht ht0 ht1 hwidth heq
        grind
      rw [hH_eq] at hfeas
      exact ⟨_, hfeas⟩

/-! ## Main: sign determination -/

theorem offsetLo_pos_iff
    {d1 d2 lo1 hi2 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2) :
    0 < offsetLo d1 d2 lo1 hi2 ↔ hi2 < lo1 := by
  have hg := invGap_pos hd1 hd12
  constructor
  · intro h
    unfold offsetLo at h
    have h2 := Rat.mul_pos h hg
    have e : (lo1 - hi2) / invGap d1 d2 * invGap d1 d2
        = lo1 - hi2 := by grind
    grind
  · intro h
    unfold offsetLo
    exact div_pos_of_pos_of_pos (by grind) hg

theorem offsetHi_neg_iff
    {d1 d2 hi1 lo2 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2) :
    offsetHi d1 d2 hi1 lo2 < 0 ↔ hi1 < lo2 := by
  have hg := invGap_pos hd1 hd12
  constructor
  · intro h
    by_cases hc : hi1 < lo2
    · exact hc
    · exfalso
      unfold offsetHi at h
      have hnn : 0 ≤ (hi1 - lo2) / invGap d1 d2 :=
        div_nonneg_of_nonneg_of_pos (by grind) hg
      grind
  · intro h
    unfold offsetHi
    have hpos : 0 < (lo2 - hi1) / invGap d1 d2 :=
      div_pos_of_pos_of_pos (by grind) hg
    have e : (hi1 - lo2) / invGap d1 d2
        = - ((lo2 - hi1) / invGap d1 d2) := by grind
    grind

theorem zero_offset_feasible_iff
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2) :
    (∃ H : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H 0)
      ↔ lo1 ≤ hi2 ∧ lo2 ≤ hi1 := by
  constructor
  · rintro ⟨H, ha1, hb1, hc2, hd2'⟩
    rw [apparent_zero_offset H d1 hd1] at ha1 hb1
    rw [apparent_zero_offset H d2 hd2] at hc2 hd2'
    grind
  · rintro ⟨h1, h2⟩
    by_cases hc : lo1 ≤ lo2
    · refine ⟨lo2, ?_, ?_, ?_, ?_⟩ <;>
        rw [apparent_zero_offset _ _ (by grind)] <;>
        grind
    · refine ⟨lo1, ?_, ?_, ?_, ?_⟩ <;>
        rw [apparent_zero_offset _ _ (by grind)] <;>
        grind

/-- Main: with interval readouts, the offset sign is
forced positive exactly when the near interval lies
strictly above the far interval, forced negative
exactly when it lies strictly below, and zero offset
is feasible exactly when the intervals overlap. Sign
decisiveness is interval disjointness, nothing else. -/
theorem interval_sign_determination
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2) :
    ((∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        0 < u)
      ↔ hi2 < lo1)
      ∧ ((∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        u < 0)
      ↔ hi1 < lo2)
      ∧ ((∃ H : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H 0)
      ↔ lo1 ≤ hi2 ∧ lo2 ≤ hi1)
      ∧ (0 < offsetLo d1 d2 lo1 hi2 ↔ hi2 < lo1)
      ∧ (offsetHi d1 d2 hi1 lo2 < 0 ↔ hi1 < lo2) := by
  have hzero := zero_offset_feasible_iff
    (d1 := d1) (d2 := d2) (lo1 := lo1) (hi1 := hi1)
    (lo2 := lo2) (hi2 := hi2) (by grind) (by grind)
    hw1 hw2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hzero,
    offsetLo_pos_iff hd1 hd12,
    offsetHi_neg_iff hd1 hd12⟩
  · intro h
    by_cases hc : hi2 < lo1
    · exact hc
    · exfalso
      by_cases hc2 : lo2 ≤ hi1
      · obtain ⟨H, hf⟩ := hzero.mpr ⟨by grind, hc2⟩
        have := h H 0 hf
        grind
      · have hneg : offsetHi d1 d2 hi1 lo2 < 0 :=
          (offsetHi_neg_iff hd1 hd12).mpr (by grind)
        have hpos := h _ _
          (feasible_corner_hi hd1 hd12 hw1 hw2).1
        grind
  · intro h H u hf
    have hb := bounds_of_feasible hd1 hd12 hf
    have hpos : 0 < offsetLo d1 d2 lo1 hi2 :=
      (offsetLo_pos_iff hd1 hd12).mpr h
    grind
  · intro h
    by_cases hc : hi1 < lo2
    · exact hc
    · exfalso
      by_cases hc2 : lo1 ≤ hi2
      · obtain ⟨H, hf⟩ := hzero.mpr ⟨hc2, by grind⟩
        have := h H 0 hf
        grind
      · have hpos : 0 < offsetLo d1 d2 lo1 hi2 :=
          (offsetLo_pos_iff hd1 hd12).mpr (by grind)
        have hneg := h _ _
          (feasible_corner_lo hd1 hd12 hw1 hw2).1
        grind
  · intro h H u hf
    have hb := bounds_of_feasible hd1 hd12 hf
    have hneg : offsetHi d1 d2 hi1 lo2 < 0 :=
      (offsetHi_neg_iff hd1 hd12).mpr h
    grind

/-! ## Third distance: weights and prediction -/

theorem weight_sum {d1 d2 d3 : Rat}
    (_hg : invGap d1 d2 ≠ 0) :
    weightNear d1 d2 d3 + weightFar d1 d2 d3 = 1 := by
  have hg' : (1 : Rat) / d1 - 1 / d2 ≠ 0 := _hg
  unfold weightNear weightFar invGap
  grind

theorem apparent_weighted {H d1 d2 d3 u : Rat}
    (_h1 : d1 ≠ 0) (_h2 : d2 ≠ 0) (_h3 : d3 ≠ 0)
    (_hg : invGap d1 d2 ≠ 0) :
    apparent H d3 u
      = weightNear d1 d2 d3 * apparent H d1 u
        + weightFar d1 d2 d3 * apparent H d2 u := by
  have hg' : (1 : Rat) / d1 - 1 / d2 ≠ 0 := _hg
  rw [apparent_eq _h3, apparent_eq _h1, apparent_eq _h2]
  unfold weightNear weightFar invGap
  grind

theorem third_feasible_iff
    {d1 d2 d3 lo1 hi1 lo2 hi2 lo3 hi3 predLo predHi
      : Rat}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
    (hlo : ∃ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
        ∧ apparent H d3 u = predLo)
    (hhi : ∃ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
        ∧ apparent H d3 u = predHi)
    (hbounds : ∀ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
      predLo ≤ apparent H d3 u
        ∧ apparent H d3 u ≤ predHi)
    (hw3 : lo3 ≤ hi3) :
    (∃ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
        ∧ lo3 ≤ apparent H d3 u
        ∧ apparent H d3 u ≤ hi3)
      ↔ predLo ≤ hi3 ∧ lo3 ≤ predHi := by
  constructor
  · rintro ⟨H, u, hf, ha, hb⟩
    have hbd := hbounds H u hf
    grind
  · rintro ⟨h1, h2⟩
    obtain ⟨H1, u1, hf1, happ1⟩ := hlo
    obtain ⟨H2, u2, hf2, happ2⟩ := hhi
    by_cases hc : predLo ≤ lo3
    · obtain ⟨H, u, hf, happ⟩ :=
        attain_between_apparent (a := lo3) hd1 hd2 hd3 hf1 hf2
          (by rw [happ1]; exact hc)
          (by rw [happ2]; exact h2)
      exact ⟨H, u, hf, by rw [happ]; grind,
        by rw [happ]; exact hw3⟩
    · obtain ⟨H, u, hf, happ⟩ :=
        attain_between_apparent (a := predLo) hd1 hd2 hd3
          hf1 hf2
          (by rw [happ1]; grind)
          (by rw [happ2]; grind)
      refine ⟨H, u, hf, by rw [happ]; grind,
        by rw [happ]; exact h1⟩

/-- Main: a third readout between the two distances
is predicted inside a convex combination of the two
readout intervals. Weights are positive and sum to
one, prediction width is the same convex combination
of readout widths and never exceeds any common width
bound, and a third interval is feasible exactly when
it overlaps the predicted interval. Disjointness
falsifies the candidate with errors included. -/
theorem interval_third_distance_between
    {d1 d2 d3 lo1 hi1 lo2 hi2 lo3 hi3 : Rat}
    (hd1 : 0 < d1) (hd13 : d1 < d3) (hd32 : d3 < d2)
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2)
    (hw3 : lo3 ≤ hi3) :
    0 < weightNear d1 d2 d3
      ∧ 0 < weightFar d1 d2 d3
      ∧ weightNear d1 d2 d3 + weightFar d1 d2 d3 = 1
      ∧ weightNear d1 d2 d3 < 1
      ∧ weightFar d1 d2 d3 < 1
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        predLoBetween d1 d2 d3 lo1 lo2
            ≤ apparent H d3 u
          ∧ apparent H d3 u
            ≤ predHiBetween d1 d2 d3 hi1 hi2)
      ∧ predHiBetween d1 d2 d3 hi1 hi2
          - predLoBetween d1 d2 d3 lo1 lo2
        = weightNear d1 d2 d3 * (hi1 - lo1)
          + weightFar d1 d2 d3 * (hi2 - lo2)
      ∧ (∀ W : Rat, hi1 - lo1 ≤ W → hi2 - lo2 ≤ W →
        predHiBetween d1 d2 d3 hi1 hi2
            - predLoBetween d1 d2 d3 lo1 lo2 ≤ W)
      ∧ ((∃ H u : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
            ∧ lo3 ≤ apparent H d3 u
            ∧ apparent H d3 u ≤ hi3)
        ↔ predLoBetween d1 d2 d3 lo1 lo2 ≤ hi3
          ∧ lo3 ≤ predHiBetween d1 d2 d3 hi1 hi2) := by
  have hd12 : d1 < d2 := by grind
  have hg : invGap d1 d2 ≠ 0 :=
    by have := invGap_pos hd1 hd12; grind
  have hwN : 0 < weightNear d1 d2 d3 := by
    unfold weightNear
    exact div_pos_of_pos_of_pos
      (invGap_pos (by grind : 0 < d3) hd32)
      (invGap_pos hd1 hd12)
  have hwF : 0 < weightFar d1 d2 d3 := by
    unfold weightFar
    exact div_pos_of_pos_of_pos
      (invGap_pos hd1 hd13) (invGap_pos hd1 hd12)
  have hsum := weight_sum (d1 := d1) (d2 := d2)
    (d3 := d3) hg
  have hbounds : ∀ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
      predLoBetween d1 d2 d3 lo1 lo2 ≤ apparent H d3 u
        ∧ apparent H d3 u
          ≤ predHiBetween d1 d2 d3 hi1 hi2 := by
    intro H u hf
    obtain ⟨ha1, hb1, hc2, hd2'⟩ := hf
    rw [apparent_weighted (by grind) (by grind)
      (by grind) hg]
    unfold predLoBetween predHiBetween
    constructor
    · have x1 := Rat.mul_le_mul_of_nonneg_left ha1
        (by grind : (0 : Rat) ≤ weightNear d1 d2 d3)
      have x2 := Rat.mul_le_mul_of_nonneg_left hc2
        (by grind : (0 : Rat) ≤ weightFar d1 d2 d3)
      grind
    · have x1 := Rat.mul_le_mul_of_nonneg_left hb1
        (by grind : (0 : Rat) ≤ weightNear d1 d2 d3)
      have x2 := Rat.mul_le_mul_of_nonneg_left hd2'
        (by grind : (0 : Rat) ≤ weightFar d1 d2 d3)
      grind
  have hwidth : predHiBetween d1 d2 d3 hi1 hi2
        - predLoBetween d1 d2 d3 lo1 lo2
      = weightNear d1 d2 d3 * (hi1 - lo1)
        + weightFar d1 d2 d3 * (hi2 - lo2) := by
    unfold predHiBetween predLoBetween
    grind
  refine ⟨hwN, hwF, hsum, by grind, by grind, hbounds,
    hwidth, ?_, ?_⟩
  · intro W hW1 hW2
    rw [hwidth]
    have x1 := Rat.mul_le_mul_of_nonneg_left hW1
      (by grind : (0 : Rat) ≤ weightNear d1 d2 d3)
    have x2 := Rat.mul_le_mul_of_nonneg_left hW2
      (by grind : (0 : Rat) ≤ weightFar d1 d2 d3)
    have e : weightNear d1 d2 d3 * W
        + weightFar d1 d2 d3 * W = W := by
      have e2 : weightNear d1 d2 d3 * W
          + weightFar d1 d2 d3 * W
          = (weightNear d1 d2 d3
            + weightFar d1 d2 d3) * W := by grind
      rw [e2, hsum]
      grind
    grind
  · apply third_feasible_iff (by grind) (by grind)
      (by grind) _ _ hbounds hw3
    · refine ⟨recoveredRate d1 d2 lo1 lo2,
        recoveredOffset d1 d2 lo1 lo2, ?_, ?_⟩
      · have hrec := apparent_recovered (d1 := d1)
          (d2 := d2) (a1 := lo1) (a2 := lo2)
          (by grind) (by grind) (by grind)
        exact ⟨by grind, by grind, by grind, by grind⟩
      · have hrec := apparent_recovered (d1 := d1)
          (d2 := d2) (a1 := lo1) (a2 := lo2)
          (by grind) (by grind) (by grind)
        rw [apparent_weighted (by grind) (by grind)
          (by grind) hg, hrec.1, hrec.2]
        rfl
    · refine ⟨recoveredRate d1 d2 hi1 hi2,
        recoveredOffset d1 d2 hi1 hi2, ?_, ?_⟩
      · have hrec := apparent_recovered (d1 := d1)
          (d2 := d2) (a1 := hi1) (a2 := hi2)
          (by grind) (by grind) (by grind)
        exact ⟨by grind, by grind, by grind, by grind⟩
      · have hrec := apparent_recovered (d1 := d1)
          (d2 := d2) (a1 := hi1) (a2 := hi2)
          (by grind) (by grind) (by grind)
        rw [apparent_weighted (by grind) (by grind)
          (by grind) hg, hrec.1, hrec.2]
        rfl

/-- Main: a third readout beyond the far distance is
predicted inside an extrapolated interval. The near
weight is negative and the far weight exceeds one,
prediction width is the amplified combination of
readout widths and strictly exceeds the far readout
width whenever either readout has positive width,
and a third interval is feasible exactly when it
overlaps the predicted interval. -/
theorem interval_third_distance_beyond
    {d1 d2 d3 lo1 hi1 lo2 hi2 lo3 hi3 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2) (hd23 : d2 < d3)
    (hw1 : lo1 ≤ hi1) (hw2 : lo2 ≤ hi2)
    (hw3 : lo3 ≤ hi3) :
    weightNear d1 d2 d3 < 0
      ∧ 1 < weightFar d1 d2 d3
      ∧ weightNear d1 d2 d3 + weightFar d1 d2 d3 = 1
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        predLoBeyond d1 d2 d3 hi1 lo2
            ≤ apparent H d3 u
          ∧ apparent H d3 u
            ≤ predHiBeyond d1 d2 d3 lo1 hi2)
      ∧ predHiBeyond d1 d2 d3 lo1 hi2
          - predLoBeyond d1 d2 d3 hi1 lo2
        = (- weightNear d1 d2 d3) * (hi1 - lo1)
          + weightFar d1 d2 d3 * (hi2 - lo2)
      ∧ (0 < (hi1 - lo1) + (hi2 - lo2) →
        hi2 - lo2
          < predHiBeyond d1 d2 d3 lo1 hi2
            - predLoBeyond d1 d2 d3 hi1 lo2)
      ∧ ((∃ H u : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
            ∧ lo3 ≤ apparent H d3 u
            ∧ apparent H d3 u ≤ hi3)
        ↔ predLoBeyond d1 d2 d3 hi1 lo2 ≤ hi3
          ∧ lo3 ≤ predHiBeyond d1 d2 d3 lo1 hi2) := by
  have hg : invGap d1 d2 ≠ 0 :=
    by have := invGap_pos hd1 hd12; grind
  have hwN : weightNear d1 d2 d3 < 0 := by
    have hpos : 0 < invGap d2 d3 / invGap d1 d2 :=
      div_pos_of_pos_of_pos
        (invGap_pos (by grind : 0 < d2) hd23)
        (invGap_pos hd1 hd12)
    have e : weightNear d1 d2 d3
        = - (invGap d2 d3 / invGap d1 d2) := by
      unfold weightNear invGap
      grind
    grind
  have hsum := weight_sum (d1 := d1) (d2 := d2)
    (d3 := d3) hg
  have hbounds : ∀ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
      predLoBeyond d1 d2 d3 hi1 lo2 ≤ apparent H d3 u
        ∧ apparent H d3 u
          ≤ predHiBeyond d1 d2 d3 lo1 hi2 := by
    intro H u hf
    obtain ⟨ha1, hb1, hc2, hd2'⟩ := hf
    rw [apparent_weighted (by grind) (by grind)
      (by grind) hg]
    unfold predLoBeyond predHiBeyond
    constructor
    · have x1 := Rat.mul_le_mul_of_nonneg_left hb1
        (show (0 : Rat) ≤ - weightNear d1 d2 d3
          by grind)
      have x2 := Rat.mul_le_mul_of_nonneg_left hc2
        (show (0 : Rat) ≤ weightFar d1 d2 d3 by grind)
      grind
    · have x1 := Rat.mul_le_mul_of_nonneg_left ha1
        (show (0 : Rat) ≤ - weightNear d1 d2 d3
          by grind)
      have x2 := Rat.mul_le_mul_of_nonneg_left hd2'
        (show (0 : Rat) ≤ weightFar d1 d2 d3 by grind)
      grind
  have hwidth : predHiBeyond d1 d2 d3 lo1 hi2
        - predLoBeyond d1 d2 d3 hi1 lo2
      = (- weightNear d1 d2 d3) * (hi1 - lo1)
        + weightFar d1 d2 d3 * (hi2 - lo2) := by
    unfold predHiBeyond predLoBeyond
    grind
  refine ⟨hwN, by grind, hsum, hbounds, hwidth, ?_, ?_⟩
  · intro htot
    have hdiff : (predHiBeyond d1 d2 d3 lo1 hi2
          - predLoBeyond d1 d2 d3 hi1 lo2)
        - (hi2 - lo2)
        = (- weightNear d1 d2 d3)
          * ((hi1 - lo1) + (hi2 - lo2)) := by
      rw [hwidth]
      grind
    have hpos := Rat.mul_pos
      (show (0 : Rat) < - weightNear d1 d2 d3 by grind)
      htot
    grind
  · apply third_feasible_iff (by grind) (by grind)
      (by grind) _ _ hbounds hw3
    · have hcorner := feasible_corner_hi hd1 hd12 hw1 hw2
      refine ⟨rateLo d1 d2 hi1 lo2,
        offsetHi d1 d2 hi1 lo2, hcorner.1, ?_⟩
      rw [apparent_weighted (by grind) (by grind)
        (by grind) hg, hcorner.2.1, hcorner.2.2]
      rfl
    · have hcorner := feasible_corner_lo hd1 hd12 hw1 hw2
      refine ⟨rateHi d1 d2 lo1 hi2,
        offsetLo d1 d2 lo1 hi2, hcorner.1, ?_⟩
      rw [apparent_weighted (by grind) (by grind)
        (by grind) hg, hcorner.2.1, hcorner.2.2]
      rfl

/-! ## Main: separation and uncertainty -/

theorem div_lt_div_of_pos_of_lt
    {W a b : Rat} (hW : 0 < W) (ha : 0 < a)
    (hab : a < b) : W / b < W / a := by
  rw [Rat.div_lt_iff (by grind : 0 < b)]
  have e : W / a * b = W * (b / a) := by grind
  rw [e]
  have hgt : (1 : Rat) < b / a := by
    rw [Rat.lt_div_iff ha]
    grind
  have h2 := (Rat.mul_lt_mul_left hW).mpr hgt
  grind

/-- Main: offset uncertainty is governed by distance
separation. Moving the second readout farther out
strictly shrinks the offset interval, the midpoint
distance amplifies it by the exact factor
`1 + d1 / d2`, and as the second distance approaches
the first the uncertainty exceeds every declared
bound: close readouts cannot identify the offset. -/
theorem interval_separation_uncertainty
    {d1 d2 lo1 hi1 lo2 hi2 : Rat}
    (hd1 : 0 < d1) (hd12 : d1 < d2)
    (hw : 0 < (hi1 - lo1) + (hi2 - lo2)) :
    (∀ d2' : Rat, d2 < d2' →
      ((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2'
        < ((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2)
      ∧ ((hi1 - lo1) + (hi2 - lo2))
          / invGap d1 ((d1 + d2) / 2)
        = (1 + d1 / d2)
          * (((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2)
      ∧ 1 < 1 + d1 / d2 ∧ 1 + d1 / d2 < 2
      ∧ (∀ B : Rat, ∃ d2' : Rat, d1 < d2'
        ∧ B < ((hi1 - lo1) + (hi2 - lo2))
          / invGap d1 d2') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d2' hd2'
    apply div_lt_div_of_pos_of_lt hw
      (invGap_pos hd1 hd12)
    have hgap := invGap_pos (by grind : 0 < d2) hd2'
    unfold invGap at *
    grind
  · unfold invGap
    have e1 : d1 ≠ 0 := by grind
    have e2 : d2 ≠ 0 := by grind
    have e3 : d2 - d1 ≠ 0 := by grind
    have e4 : (d1 + d2) / 2 ≠ 0 := by grind
    have e5 : d1 + d2 ≠ 0 := by grind
    grind
  · have hpos : 0 < d1 / d2 :=
      div_pos_of_pos_of_pos hd1 (by grind)
    grind
  · have hlt : d1 / d2 < 1 := by
      rw [Rat.div_lt_iff (by grind : 0 < d2)]
      grind
    grind
  · intro B
    obtain ⟨eps, heps⟩ : ∃ eps : Rat, eps
        = ((hi1 - lo1) + (hi2 - lo2)) * d1 * d1
          / (absR B + 1) := ⟨_, rfl⟩
    have heps_pos : 0 < eps := by
      rw [heps]
      apply div_pos_of_pos_of_pos _ _
      · exact Rat.mul_pos (Rat.mul_pos hw hd1) hd1
      · have := absR_nonneg B
        grind
    refine ⟨d1 + eps, by grind, ?_⟩
    have hwidth_eq : ((hi1 - lo1) + (hi2 - lo2))
          / invGap d1 (d1 + eps)
        = absR B + 1
          + ((hi1 - lo1) + (hi2 - lo2)) * d1 := by
      unfold invGap
      rw [heps]
      have e1 : d1 ≠ 0 := by grind
      have e2 : (hi1 - lo1) + (hi2 - lo2) ≠ 0 := by grind
      have e3 : absR B + 1 ≠ 0 := by
        have := absR_nonneg B
        grind
      have e4 : ((hi1 - lo1) + (hi2 - lo2)) * d1 * d1
          / (absR B + 1) ≠ 0 := by grind
      grind
    rw [hwidth_eq]
    have hB := le_absR B
    have hpos := Rat.mul_pos hw hd1
    grind

end
