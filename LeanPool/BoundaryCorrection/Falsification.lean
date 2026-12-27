/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BoundaryCorrection.ReportedRoutes

/-!
# Boundary correction: falsification and capstone

Candidate model only. Claims only what Lean proves.

The source record's rule is strict: a value chosen
because it lands on `190` does not count as a
derivation. This module formalizes why that rule is
necessary and what would kill the candidate.

Anti-fitting: at any nonzero breakup weight, some
coefficient lands exactly on balance, and exactly
one does. So exact balance achieved by choosing the
coefficient is a tautology available for every
readout, including a wrong one; it is evidence for
nothing. The diagnostic exact-balance angle in the
source record is excluded by exactly this theorem's
logic. All evidential weight must sit on the
coefficient `3 / 361` being forced independently,
by the action variation the source record leaves
open. This project proves the arithmetic around that
open step; it does not close it.

Kill criteria, as theorems: a coefficient outside
the exact tolerance interval misses by more than the
tolerance; a wrong-sign coefficient strictly worsens
the signed miss; a zero diagonal excess gives a zero
coefficient and no correction at all; a coefficient
past twice crossing dominates and leaves a worse
miss than none; and the reported boundary value
itself is not exact balance, so any exactness claim
for it is already falsified by the reported decimal.
-/

namespace LeanPool.BoundaryCorrection

public section

/-! ## Anti-fitting -/

/-- Main: fitting is always possible. For every
readout and every nonzero weight there is a
coefficient landing exactly on balance. Hence
landing on balance by choice of coefficient cannot
distinguish a correct model from an incorrect one:
the same move is available to both. -/
theorem fitting_always_possible {s0 w : Rat}
    (hw : w ≠ 0) :
    ∃ c : Rat, corrected s0 w c = balanceTarget := by
  exact ⟨crossingCoeff s0 w, corrected_crossing hw⟩

/-- And the fitting coefficient is unique, so there
is no family of fitted values to average over: one
target, one coefficient, no residual freedom. The
only non-fitted content a coefficient can have is
an independent derivation of its value. -/
theorem fitting_unique {s0 w c : Rat} (hw : w ≠ 0)
    (h : corrected s0 w c = balanceTarget) :
    c = crossingCoeff s0 w :=
  (crossing_unique hw).mp h

/-- Fitting works even starting from the failed
gravity readout: some coefficient balances it too.
Exact balance after coefficient choice therefore
cannot be what separates the boundary route from
the gravity route; the separation is that `3 / 361`
comes from the excess and `xi` routes before the
readout is computed, while a fitted coefficient
comes from the readout. -/
theorem gravity_fittable {w : Rat} (hw : w ≠ 0) :
    ∃ c : Rat,
      corrected gravityReported w c = balanceTarget
      ∧ c = crossingCoeff gravityReported w := by
  exact ⟨crossingCoeff gravityReported w,
    corrected_crossing hw, rfl⟩

/-! ## Exact tolerance interval -/

/-- Main: tolerance interval, exact. At positive
weight, the corrected signed miss lies in
`[-eps, eps]` iff the coefficient lies in
`[(miss s0 - eps) / w, (miss s0 + eps) / w]`, an
interval of width exactly `2 * eps / w`. A future
action-derived coefficient either lands in this
interval or the candidate misses by more than `eps`;
there is no third outcome and no slack in the
criterion. -/
theorem tolerance_interval_iff {s0 w c eps : Rat}
    (hw : 0 < w) :
    (-eps ≤ miss (corrected s0 w c)
        ∧ miss (corrected s0 w c) ≤ eps)
      ↔ (miss s0 - eps) / w ≤ c
        ∧ c ≤ (miss s0 + eps) / w := by
  rw [corrected_miss_eq,
    div_le_iff_of_pos hw, le_div_iff_of_pos hw]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    constructor <;> grind
  · intro h
    obtain ⟨h1, h2⟩ := h
    constructor <;> grind

/-- Width of the tolerance interval is exactly
`2 * eps / w`: halving the tolerated miss halves
the allowed coefficient window, and a larger weight
narrows it. Precision demands on the coefficient
are therefore set by the weight, quantitatively. -/
theorem tolerance_width {s0 w eps : Rat}
    (_hw : w ≠ 0) :
    (miss s0 + eps) / w - (miss s0 - eps) / w
      = 2 * eps / w := by
  unfold miss balanceTarget; grind

/-- Zero tolerance collapses the interval to the
crossing coefficient alone: exact balance is a
single point in coefficient space, which is why a
reported miss of `-0.000786885538` is a miss. -/
theorem tolerance_zero {s0 w c : Rat} (hw : 0 < w) :
    (0 ≤ miss (corrected s0 w c)
        ∧ miss (corrected s0 w c) ≤ 0)
      ↔ c = crossingCoeff s0 w := by
  rw [corrected_miss_eq]
  unfold crossingCoeff miss balanceTarget
  have hw' : w ≠ 0 := by grind
  have hmul : (s0 - 190) / w * w = s0 - 190 := by
    grind
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    have hcw : c * w = s0 - 190 := by grind
    calc c = (c * w) / w := by grind
      _ = (s0 - 190) / w := by rw [hcw]
  · intro h
    rw [h]
    constructor <;> grind

/-! ## Kill criteria -/

/-- Wrong sign kills: above balance at positive
weight, any negative coefficient strictly increases
the signed miss. If an action variation produced a
negative coefficient, the boundary route would be
dead on sign alone, before magnitudes. -/
theorem wrong_sign_worsens {s0 w c : Rat}
    (hw : 0 < w) (hc : c < 0) :
    miss s0 < miss (corrected s0 w c) := by
  rw [corrected_miss_eq]
  have h1 : (0 : Rat) < -c := by grind
  have h2 := Rat.mul_pos h1 hw
  grind

/-- Zero excess kills: if the diagonal sixth-moment
ratio equalled the axis ratio, the coefficient and
the whole correction would vanish, and the readout
would stay at the twist value with its `+0.333170`
reported signed miss. The candidate lives or dies
with the diagonal excess `1 / 2`. -/
theorem zero_excess_kills (s0 w scale denom : Rat) :
    corrected s0 w (coeffOf 0 scale denom) = s0
      ∧ miss (corrected s0 w
          (coeffOf 0 scale denom)) = miss s0 := by
  rw [coeff_zero_excess, corrected_zero_coeff]
  constructor <;> rfl

/-- Dominance kills: past twice crossing the
corrected miss is worse than no correction, in
magnitude and flipped in sign. A derived coefficient
landing there would falsify the route as a repair,
whatever its pedigree. -/
theorem dominance_kills {s0 w c : Rat}
    (hw : 0 < w) (hm : 0 < miss s0)
    (hc : 2 * crossingCoeff s0 w < c) :
    miss (corrected s0 w c) < -miss s0
      ∧ miss (corrected s0 w c) < 0 := by
  have h := (dominance_threshold hw).1.mpr hc
  constructor
  · exact h
  · grind

/-- Outside tolerance kills, contrapositive form:
a coefficient below the tolerance interval leaves a
signed miss above `eps`; above the interval, below
`-eps`. Signed, so the direction of failure is
diagnosed, not just its size. -/
theorem outside_tolerance_kills {s0 w c eps : Rat}
    (hw : 0 < w) :
    (c < (miss s0 - eps) / w
        → eps < miss (corrected s0 w c))
      ∧ ((miss s0 + eps) / w < c
        → miss (corrected s0 w c) < -eps) := by
  rw [corrected_miss_eq]
  constructor
  · intro h
    rw [Rat.lt_div_iff hw] at h; grind
  · intro h
    rw [Rat.div_lt_iff hw] at h; grind

/-- The candidate coefficient against the reported
twist miss: at any weight in the implied bracket
`(40, 41)`, the corrected signed miss lies in
`(-9 / 1000, 0)`, a real enclosure containing the
reported `-0.000786885538` with room to spare on
both sides, and excluding exact balance. If a
recomputed weight fell outside `(40, 41)` while the
reported values stood, the model form
`s0 - c * w` at `c = 3 / 361` would be falsified
for those values. -/
theorem candidate_enclosure {w : Rat}
    (hw1 : 40 < w) (hw2 : w < 41) :
    -9 / 1000
        < miss (corrected twistReported w (3 / 361))
      ∧ miss (corrected twistReported w (3 / 361))
        < 1 / 1000 := by
  rw [corrected_miss_eq]
  unfold miss twistReported balanceTarget
  have m1 := Rat.mul_lt_mul_of_pos_left hw1
    (show (0 : Rat) < 3 / 361 by grind)
  have m2 := Rat.mul_lt_mul_of_pos_left hw2
    (show (0 : Rat) < 3 / 361 by grind)
  constructor <;> grind

/-! ## Capstone -/

/-- Main: capstone. The candidate coefficient is
`3 / 361` by both declared routes with factor
`358 / 361`; the correction term `-c * w` vanishes
iff `c = 0` or `w = 0`, has sign opposite `c * w`,
and crosses balance at exactly one coefficient;
fractions of crossing leave exactly `(1 - t)` of
the signed miss, with dominance past `t = 2`; the
reported routes order as gravity < combined <
boundary < 190 < angle < twist with the boundary
miss under `1 / 1000` in magnitude, more than `6`
times closer than the angle route and more than
`400` times closer than twist, none exact; the two
single corrections nearly add, interaction under
`1 / 1000`, so combining them overshoots; and
fitting a coefficient to balance is always possible,
hence no evidence. Candidate only: the action
variation forcing `3 / 361` before the readout is
computed remains open, `rho_crit`, the SI scale
bridge, `xi`, and `sigma` remain open, and no
derivation from C19 dynamics (Greg D. Partin's
lattice) is claimed. -/
theorem capstone_boundary_correction :
    coeffOf (1 / 2) 6 361 = 3 / 361
      ∧ factor (3 / 361) = 358 / 361
      ∧ (∀ w c : Rat, correctionTerm w c = 0
          ↔ c = 0 ∨ w = 0)
      ∧ (∀ s0 w : Rat, w ≠ 0 →
          ∃ c : Rat,
            corrected s0 w c = balanceTarget)
      ∧ gravityReported < combinedReported
      ∧ combinedReported < boundaryReported
      ∧ boundaryReported < balanceTarget
      ∧ balanceTarget < angleReported
      ∧ angleReported < twistReported
      ∧ -miss boundaryReported < 1 / 1000
      ∧ 6 * (-miss boundaryReported)
        < miss angleReported
      ∧ boundaryReported ≠ balanceTarget
      ∧ 0 < combinedReported - boundaryReported
          - angleReported + twistReported
      ∧ combinedReported - boundaryReported
          - angleReported + twistReported
        < 1 / 1000 := by
  obtain ⟨h1, -, h2, -, -, -, -⟩ := coeff_two_routes
  obtain ⟨o1, o2, o3, o4, o5, -, -, -⟩ :=
    reported_ordering
  obtain ⟨c1, c2, -, -, -⟩ :=
    reported_boundary_closest
  obtain ⟨-, -, n3, -, -, -, -, -, -, -⟩ :=
    no_route_exact
  obtain ⟨i1, i2, -, -⟩ := interaction_small
  exact ⟨h1, h2, correction_vanishes_iff,
    fun s0 w hw => fitting_always_possible hw,
    o1, o2, o3, o4, o5, c1, c2, n3, i1, i2⟩

end

end LeanPool.BoundaryCorrection
