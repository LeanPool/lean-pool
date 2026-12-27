/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BoundaryCorrection.Characterization

/-!
# Boundary correction: vanishing, crossing, dominance

Candidate model only. Claims only what Lean proves.

Three regimes decide everything the source test cares
about. Below the crossing coefficient the corrected
readout keeps the sign of its original signed miss;
at the crossing it balances exactly; above it the
sign flips, and past twice the crossing the flipped
miss is larger than the miss one started with: the
correction then dominates the quantity it was meant
to repair. This module proves that trichotomy in
exact form, twice: once in the coefficient itself,
and once in the dimensionless fraction
`t = c / crossingCoeff`, where the corrected signed
miss is exactly `(1 - t)` times the original.

The fraction form is the honest way to state the
reported boundary result. A corrected miss of
`-0.000786885538` against an original twist miss of
`+0.333170` (reported values, `ReportedRoutes`) is a
fraction slightly above `1`: the correction slightly
overshoots. Overshoot is not balance, and this
module keeps the two apart by theorem.

Also here: breakup-only versus global rescaling. The
source record applies the factor to breakup bonds
only. A global rescaling would move the readout by
`c * s0` instead of `c * w`; the two agree iff
`c = 0` or `w = s0`, and when `0 < w < s0` and
`c > 0` the global version overcorrects by exactly
`c * (s0 - w)`. Confusing the two is a quantifiable
error, not a modelling taste.
-/

namespace LeanPool.BoundaryCorrection

public section

/-! ## The crossing coefficient -/

/-- At the crossing coefficient the corrected readout
balances exactly, for nonzero weight. This is an
identity, not a derivation of the coefficient. -/
theorem corrected_crossing {s0 w : Rat} (hw : w ≠ 0) :
    corrected s0 w (crossingCoeff s0 w) = balanceTarget := by
  unfold corrected crossingCoeff; grind

theorem miss_crossing {s0 w : Rat} (hw : w ≠ 0) :
    miss (corrected s0 w (crossingCoeff s0 w)) = 0 := by
  rw [corrected_crossing hw]
  unfold miss; grind

/-- Main: crossing is unique. Exactly one coefficient
balances a given readout at a given nonzero weight.
Uniqueness cuts both ways: it makes the coefficient
identifiable from a balanced value, and it makes
fitting trivially possible, which is why a balanced
value obtained by choosing the coefficient proves
nothing. See `Falsification`. -/
theorem crossing_unique {s0 w c : Rat} (hw : w ≠ 0) :
    corrected s0 w c = balanceTarget
      ↔ c = crossingCoeff s0 w := by
  constructor
  · intro h
    unfold corrected crossingCoeff balanceTarget at *
    grind
  · intro h
    rw [h]
    exact corrected_crossing hw

/-- Sign of the crossing coefficient: with positive
weight it has the sign of the original signed miss.
Above balance, balance needs a positive coefficient;
below balance, a negative one. The reported twist
route is above balance, so its crossing coefficient
is positive, matching the candidate's sign. -/
theorem crossing_sign {s0 w : Rat} (hw : 0 < w) :
    (0 < crossingCoeff s0 w ↔ 0 < miss s0)
      ∧ (crossingCoeff s0 w < 0 ↔ miss s0 < 0)
      ∧ (crossingCoeff s0 w = 0 ↔ miss s0 = 0) := by
  unfold crossingCoeff miss
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      rw [Rat.lt_div_iff hw] at h; grind
    · intro h
      rw [Rat.lt_div_iff hw]; grind
  · constructor
    · intro h
      rw [Rat.div_lt_iff hw] at h; grind
    · intro h
      rw [Rat.div_lt_iff hw]; grind
  · constructor
    · intro h; grind
    · intro h; grind

/-! ## Below, at, and above crossing -/

/-- Positive weight, readout above balance: a
coefficient below crossing leaves a positive signed
miss; above crossing flips it negative. The sign of
the corrected miss is a strict comparison of the
coefficient against crossing, nothing else. -/
theorem miss_sign_vs_crossing {s0 w c : Rat}
    (hw : 0 < w) :
    (0 < miss (corrected s0 w c)
        ↔ c < crossingCoeff s0 w)
      ∧ (miss (corrected s0 w c) < 0
        ↔ crossingCoeff s0 w < c)
      ∧ (miss (corrected s0 w c) = 0
        ↔ c = crossingCoeff s0 w) := by
  rw [corrected_miss_eq]
  unfold crossingCoeff miss balanceTarget
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      rw [Rat.lt_div_iff hw]; grind
    · intro h
      rw [Rat.lt_div_iff hw] at h; grind
  · constructor
    · intro h
      rw [Rat.div_lt_iff hw]; grind
    · intro h
      rw [Rat.div_lt_iff hw] at h; grind
  · constructor
    · intro h; grind
    · intro h; grind

/-- Overshoot quantified: past crossing by `d`, the
corrected signed miss is exactly `-d * w`. The
reported boundary miss being small and negative is,
in this language, a small positive excess of the
candidate coefficient over crossing, scaled by the
weight. -/
theorem overshoot_miss {s0 w d : Rat} (hw : w ≠ 0) :
    miss (corrected s0 w (crossingCoeff s0 w + d))
      = -d * w := by
  rw [corrected_miss_eq]
  unfold crossingCoeff miss balanceTarget
  grind

theorem undershoot_miss {s0 w d : Rat} (hw : w ≠ 0) :
    miss (corrected s0 w (crossingCoeff s0 w - d))
      = d * w := by
  rw [corrected_miss_eq]
  unfold crossingCoeff miss balanceTarget
  grind

/-! ## The fraction form: `(1 - t)` times the miss -/

/-- Main: applying a fraction `t` of the crossing
coefficient leaves exactly `(1 - t)` of the original
signed miss. `t = 0` is no correction, `t = 1` is
balance, `t = 2` is an equal and opposite miss. -/
theorem fractional_miss {s0 w t : Rat} (hw : w ≠ 0) :
    miss (corrected s0 w
        (t * crossingCoeff s0 w))
      = (1 - t) * miss s0 := by
  rw [corrected_miss_eq]
  unfold crossingCoeff miss balanceTarget
  grind

/-- Main: the fractional regimes. For a readout above
balance: fraction in `[0, 1)` keeps a nonnegative
miss no larger than the original; fraction `1`
balances; fraction in `(1, 2)` flips the sign but
shrinks the magnitude; fraction `2` flips at equal
magnitude; fraction above `2` dominates, leaving a
flipped miss larger than the original. The boundary
between helping and harming is exactly `t = 2`, and
the boundary between undershoot and overshoot is
exactly `t = 1`. -/
theorem fractional_regimes {s0 w t : Rat}
    (hw : w ≠ 0) (hm : 0 < miss s0) :
    (0 ≤ t → t < 1 →
        0 < miss (corrected s0 w
          (t * crossingCoeff s0 w))
        ∧ miss (corrected s0 w
            (t * crossingCoeff s0 w)) ≤ miss s0)
      ∧ (t = 1 →
          miss (corrected s0 w
            (t * crossingCoeff s0 w)) = 0)
      ∧ (1 < t → t < 2 →
          miss (corrected s0 w
              (t * crossingCoeff s0 w)) < 0
          ∧ -miss s0 < miss (corrected s0 w
              (t * crossingCoeff s0 w)))
      ∧ (t = 2 →
          miss (corrected s0 w
            (t * crossingCoeff s0 w)) = -miss s0)
      ∧ (2 < t →
          miss (corrected s0 w
              (t * crossingCoeff s0 w)) < -miss s0) := by
  have h := fractional_miss (s0 := s0) (w := w)
    (t := t) hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ht0 ht1
    rw [h]
    have h1 : (0 : Rat) < 1 - t := by grind
    have h2 := Rat.mul_pos h1 hm
    constructor
    · grind
    · have h3 : (1 - t) * miss s0 ≤ 1 * miss s0 :=
        Rat.mul_le_mul_of_nonneg_right
          (by grind) (by grind)
      grind
  · intro ht
    rw [h, ht]; grind
  · intro ht1 ht2
    rw [h]
    have h1 : (1 : Rat) - t < 0 := by grind
    have h2 : (0 : Rat) < -(1 - t) := by grind
    have h3 := Rat.mul_pos h2 hm
    have h4 : (1 - t) * miss s0 > -1 * miss s0 := by
      have m := Rat.mul_lt_mul_of_pos_right
        (show (-1 : Rat) < 1 - t by grind) hm
      grind
    constructor <;> grind
  · intro ht
    rw [h, ht]; grind
  · intro ht
    rw [h]
    have m := Rat.mul_lt_mul_of_pos_right
      (show (1 : Rat) - t < -1 by grind) hm
    grind

/-- A negative fraction moves the readout away from
balance: wrong-sign coefficient, strictly worse
signed miss than no correction at all. -/
theorem fractional_negative_worse {s0 w t : Rat}
    (hw : w ≠ 0) (hm : 0 < miss s0) (ht : t < 0) :
    miss s0 < miss (corrected s0 w
      (t * crossingCoeff s0 w)) := by
  rw [fractional_miss hw]
  have m := Rat.mul_lt_mul_of_pos_right
    (show (1 : Rat) < 1 - t by grind) hm
  grind

/-! ## Dominance in the coefficient itself -/

/-- Main: dominance threshold. Above balance with
positive weight, the flipped corrected miss exceeds
the original miss in magnitude iff the coefficient
exceeds twice the crossing coefficient. At exactly
twice, magnitudes are equal. A correction that
dominates has stopped being a correction. -/
theorem dominance_threshold {s0 w c : Rat}
    (hw : 0 < w) :
    (miss (corrected s0 w c) < -miss s0
        ↔ 2 * crossingCoeff s0 w < c)
      ∧ (miss (corrected s0 w c) = -miss s0
        ↔ c = 2 * crossingCoeff s0 w) := by
  rw [corrected_miss_eq]
  unfold crossingCoeff miss balanceTarget
  have hnorm : 2 * ((s0 - 190) / w)
      = (2 * (s0 - 190)) / w := by grind
  rw [hnorm]
  constructor
  · constructor
    · intro h
      rw [Rat.div_lt_iff hw]; grind
    · intro h
      rw [Rat.div_lt_iff hw] at h; grind
  · constructor
    · intro h; grind
    · intro h; grind

/-- Improvement window: the corrected miss is
strictly smaller in magnitude than the original,
two-sided, iff the coefficient lies strictly between
`0` and twice crossing (positive weight, above
balance). Outside that window the correction is
useless or harmful, however principled its origin. -/
theorem improvement_window {s0 w c : Rat}
    (hw : 0 < w) :
    (-miss s0 < miss (corrected s0 w c)
        ∧ miss (corrected s0 w c) < miss s0)
      ↔ 0 < c ∧ c < 2 * crossingCoeff s0 w := by
  rw [corrected_miss_eq]
  unfold crossingCoeff miss balanceTarget
  have hnorm : 2 * ((s0 - 190) / w)
      = (2 * (s0 - 190)) / w := by grind
  rw [hnorm]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    constructor
    · have : 0 < c * w := by grind
      by_cases hc : 0 < c
      · exact hc
      · have hc' : c ≤ 0 := by grind
        have := mul_nonpos_of_nonpos_of_nonneg hc'
          (by grind : (0 : Rat) ≤ w)
        grind
    · rw [Rat.lt_div_iff hw]; grind
  · intro h
    obtain ⟨hc, hc2⟩ := h
    rw [Rat.lt_div_iff hw] at hc2
    have hp : 0 < c * w := Rat.mul_pos hc hw
    constructor <;> grind

/-! ## Breakup-only versus global rescaling -/

/-- Main: breakup-only and global corrections differ
by exactly `c * (s0 - w)`. They agree iff `c = 0` or
`w = s0`. Since the breakup weight is a part of the
readout, not the whole, the two are different
corrections, and reporting one while computing the
other is an error of exactly this size. -/
theorem breakup_vs_global (s0 w c : Rat) :
    corrected s0 w c - globalCorrected s0 c
      = c * (s0 - w)
      ∧ (corrected s0 w c = globalCorrected s0 c
        ↔ c = 0 ∨ w = s0) := by
  unfold corrected globalCorrected
  constructor
  · grind
  · constructor
    · intro h
      have h' : c * (s0 - w) = 0 := by grind
      cases Rat.mul_eq_zero.mp h' with
      | inl hc => left; exact hc
      | inr hd => right; grind
    · intro h
      cases h with
      | inl hc => rw [hc]; grind
      | inr hw => rw [hw]; grind

/-- When `0 < w < s0` and `c > 0`, the global
rescaling overcorrects: it lands strictly below the
breakup-only value, by `c * (s0 - w)`. With readout
near `190` and a breakup weight far below that, a
global application of factor `358 / 361` would move
the readout by about `1.58`, not the reported
`0.334`; the reported value is therefore not a
global rescaling, and cannot be checked as one. -/
theorem global_overcorrects {s0 w c : Rat}
    (hw : w < s0) (hc : 0 < c) :
    globalCorrected s0 c < corrected s0 w c
      ∧ corrected s0 w c - globalCorrected s0 c
        = c * (s0 - w) := by
  obtain ⟨hdiff, -⟩ := breakup_vs_global s0 w c
  have hp : 0 < c * (s0 - w) :=
    Rat.mul_pos hc (by grind)
  constructor <;> grind

/-! ## Coefficient intervals from excess intervals -/

/-- If the diagonal excess is only known within
`[elo, ehi]`, the coefficient lies in the scaled
interval, exactly: positive scale and denominator
preserve the enclosure with no added width. -/
theorem coeff_mem_of_excess_mem
    {excess scale denom elo ehi : Rat}
    (hs : 0 < scale) (hd : 0 < denom)
    (h1 : elo ≤ excess) (h2 : excess ≤ ehi) :
    coeffOf elo scale denom
        ≤ coeffOf excess scale denom
      ∧ coeffOf excess scale denom
        ≤ coeffOf ehi scale denom := by
  unfold coeffOf
  have m1 := Rat.mul_le_mul_of_nonneg_right h1
    (by grind : (0 : Rat) ≤ scale)
  have m2 := Rat.mul_le_mul_of_nonneg_right h2
    (by grind : (0 : Rat) ≤ scale)
  exact ⟨div_le_div_of_le hd m1,
    div_le_div_of_le hd m2⟩

/-- Factor enclosure from a coefficient enclosure:
the factor interval is the coefficient interval
reflected, endpoints swapped, width preserved. -/
theorem factor_interval_of_coeff_interval
    {c clo chi : Rat} (h1 : clo ≤ c) (h2 : c ≤ chi) :
    factor chi ≤ factor c ∧ factor c ≤ factor clo
      ∧ factor clo - factor chi = chi - clo := by
  unfold factor
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## Crossing brackets from input brackets

If the signed miss and the weight are only bracketed,
the crossing coefficient is bracketed by the corner
quotients, a real enclosure: the endpoints are
attained at corner inputs. Uncertainty in the inputs
and uncertainty in the required coefficient are the
same uncertainty, divided through. -/

theorem crossing_mem_of_brackets
    {s0 w mlo mhi wlo whi : Rat}
    (hm1 : mlo ≤ miss s0) (hm2 : miss s0 ≤ mhi)
    (hw1 : wlo ≤ w) (hw2 : w ≤ whi)
    (hwlo : 0 < wlo) (hmlo : 0 ≤ mlo) :
    mlo / whi ≤ crossingCoeff s0 w
      ∧ crossingCoeff s0 w ≤ mhi / wlo := by
  unfold crossingCoeff balanceTarget
  unfold miss balanceTarget at hm1 hm2
  have hw : 0 < w := by grind
  have hwhi : 0 < whi := by grind
  constructor
  · rw [div_le_div_cross hwhi hw]
    have a1 := Rat.mul_le_mul_of_nonneg_right hm1
      (by grind : (0 : Rat) ≤ w)
    have a2 := Rat.mul_le_mul_of_nonneg_left hw2
      (by grind : (0 : Rat) ≤ s0 - 190)
    grind
  · rw [div_le_div_cross hw hwlo]
    have a1 := Rat.mul_le_mul_of_nonneg_right hm2
      (by grind : (0 : Rat) ≤ w)
    have a2 := Rat.mul_le_mul_of_nonneg_left hw1
      (by grind : (0 : Rat) ≤ s0 - 190)
    have a3 : mhi * wlo ≤ mhi * w :=
      Rat.mul_le_mul_of_nonneg_left hw1 (by grind)
    grind

/-- Candidate against crossing, bracket form: if the
crossing coefficient is bracketed above the candidate
`3 / 361`, the candidate undershoots; if bracketed
below it, the candidate overshoots. The reported
boundary value overshoots slightly, so its implied
crossing sits slightly below `3 / 361` at the implied
weight; a future derived coefficient must be compared
against crossing, not against zero. -/
theorem candidate_vs_crossing {s0 w : Rat}
    (hw : 0 < w) :
    (3 / 361 < crossingCoeff s0 w
        → 0 < miss (corrected s0 w (3 / 361)))
      ∧ (crossingCoeff s0 w < 3 / 361
        → miss (corrected s0 w (3 / 361)) < 0) := by
  obtain ⟨hpos, hneg, -⟩ := miss_sign_vs_crossing hw
  constructor
  · intro h; exact hpos.mpr h
  · intro h; exact hneg.mpr h


end

end LeanPool.BoundaryCorrection
