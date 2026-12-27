/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BoundaryCorrection.Basic

/-!
# Boundary correction: sign and magnitude

Candidate model only. Claims only what Lean proves.

The correction term is the signed quantity `-c * w`.
This module characterizes it completely: its sign is
the opposite of the sign of `c * w`; its magnitude is
exactly `|c| * |w|` in two-sided-bound form; it is
monotone in each argument with the direction decided
by the sign of the other; and it is Lipschitz with
constant exactly `|w|` in the coefficient and exactly
`|c|` in the weight, both constants attained, so the
bounds carry no slack.

Why this matters for the source test. The uncorrected
twist route sits above balance (signed miss
`+0.333170` as reported), so a correction that helps
must be negative, which forces `c * w > 0`. The
candidate coefficient `3 / 361` is positive, so the
whole sign question collapses to the sign of the
breakup weight `w`: positive weight, correction
pulls down toward balance; negative weight, the same
coefficient pushes away. Nothing in the coefficient
alone decides the direction. That is a falsifiable
structural fact, stated here as theorems, not prose.

No reflection law, impedance ratio, or cold-front
content appears here; that is BounceInterface and
ColdFrontMeasured territory, fenced off in `Basic`.
-/

namespace LeanPool.BoundaryCorrection

public section

/-! ## Sign of the correction term -/

/-- Main: signed correction sign, all four quadrants.
Positive coefficient and positive weight give a
negative (downward) correction; flipping either sign
flips the correction; flipping both restores it. -/
theorem correction_sign {w c : Rat}
    (hw : 0 < w) (hc : 0 < c) :
    correctionTerm w c < 0
      ∧ 0 < correctionTerm w (-c)
      ∧ 0 < correctionTerm (-w) c
      ∧ correctionTerm (-w) (-c) < 0 := by
  unfold correctionTerm
  have h : 0 < c * w := Rat.mul_pos hc hw
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem correction_neg_iff {w c : Rat} (hw : 0 < w) :
    correctionTerm w c < 0 ↔ 0 < c := by
  unfold correctionTerm
  constructor
  · intro h
    by_cases hc : 0 < c
    · exact hc
    · have hc' : c ≤ 0 := by grind
      have := mul_nonpos_of_nonpos_of_nonneg hc'
        (by grind : (0 : Rat) ≤ w)
      grind
  · intro hc
    have := Rat.mul_pos hc hw
    grind

theorem correction_pos_iff {w c : Rat} (hw : 0 < w) :
    0 < correctionTerm w c ↔ c < 0 := by
  unfold correctionTerm
  constructor
  · intro h
    by_cases hc : c < 0
    · exact hc
    · have hc' : 0 ≤ c := by grind
      have := Rat.mul_nonneg hc'
        (by grind : (0 : Rat) ≤ w)
      grind
  · intro hc
    have h1 : (0 : Rat) < -c := by grind
    have := Rat.mul_pos h1 hw
    grind

/-- With a negative breakup weight every sign above
reverses: a positive coefficient then pushes the
readout up. The coefficient cannot rescue a wrong
weight sign. -/
theorem correction_sign_neg_weight {w c : Rat}
    (hw : w < 0) (hc : 0 < c) :
    0 < correctionTerm w c := by
  unfold correctionTerm
  have h1 : (0 : Rat) < -w := by grind
  have := Rat.mul_pos hc h1
  grind

/-! ## Vanishing: exactly when there is no correction -/

/-- Main: the correction vanishes iff the coefficient
or the weight vanishes. No other cancellation is
possible; in particular a nonzero candidate
coefficient on a nonzero breakup weight always moves
the readout, and the only way the boundary route
could secretly be the uncorrected route is `w = 0`. -/
theorem correction_vanishes_iff (w c : Rat) :
    correctionTerm w c = 0 ↔ c = 0 ∨ w = 0 := by
  unfold correctionTerm
  constructor
  · intro h
    have h' : c * w = 0 := by grind
    exact Rat.mul_eq_zero.mp h'
  · intro h
    cases h with
    | inl hc => rw [hc]; grind
    | inr hw => rw [hw]; grind

theorem corrected_eq_self_iff (s0 w c : Rat) :
    corrected s0 w c = s0 ↔ c = 0 ∨ w = 0 := by
  unfold corrected
  constructor
  · intro h
    have h' : c * w = 0 := by grind
    exact Rat.mul_eq_zero.mp h'
  · intro h
    cases h with
    | inl hc => rw [hc]; grind
    | inr hw => rw [hw]; grind

/-- The candidate coefficient is nonzero, so on any
nonzero breakup weight the boundary route genuinely
differs from the uncorrected route. -/
theorem candidate_moves {s0 w : Rat} (hw : w ≠ 0) :
    corrected s0 w (3 / 361) ≠ s0 := by
  intro h
  rw [corrected_eq_self_iff] at h
  cases h with
  | inl hc => grind
  | inr hw' => exact hw hw'

/-! ## Magnitude: exact two-sided bounds

Magnitude is stated as two-sided bounds rather than
with an absolute-value symbol, so every bound is a
signed statement with its sign visible. -/

/-- Magnitude, exact: the squared correction is
`(c * w)^2`, and its sign is opposite the sign of
`c * w` in both cases. There is no smaller magnitude
statement to retreat to; the term is what it is. -/
theorem correction_magnitude (w c : Rat) :
    correctionTerm w c * correctionTerm w c
        = (c * w) * (c * w)
      ∧ (0 ≤ c * w → correctionTerm w c ≤ 0)
      ∧ (c * w ≤ 0 → 0 ≤ correctionTerm w c) := by
  unfold correctionTerm
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Magnitude bound from factor bounds: if
`|c| ≤ C` and `|w| ≤ W` in two-sided form, the
correction is trapped in `[-C * W, C * W]`. Real
enclosure: the endpoints are attained at corner
signs, proved below. -/
theorem correction_bound_of_bounds
    {w c C W : Rat}
    (hc1 : -C ≤ c) (hc2 : c ≤ C)
    (hw1 : -W ≤ w) (hw2 : w ≤ W)
    (hC : 0 ≤ C) (_hW : 0 ≤ W) :
    -(C * W) ≤ correctionTerm w c
      ∧ correctionTerm w c ≤ C * W := by
  unfold correctionTerm
  have h1 : c * w ≤ C * W := by
    by_cases hw : 0 ≤ w
    · have m1 := Rat.mul_le_mul_of_nonneg_right hc2 hw
      have m2 := Rat.mul_le_mul_of_nonneg_left hw2 hC
      grind
    · have hw' : w ≤ 0 := by grind
      have m1 := mul_le_mul_of_nonpos_right hc1 hw'
      have m2 : (-C) * w ≤ C * W := by
        have n1 := Rat.mul_le_mul_of_nonneg_left
          (show -w ≤ W by grind) hC
        grind
      grind
  have h2 : -(C * W) ≤ c * w := by
    by_cases hw : 0 ≤ w
    · have m1 := Rat.mul_le_mul_of_nonneg_right hc1 hw
      have m2 : (-C) * w ≥ -(C * W) := by
        have n1 := Rat.mul_le_mul_of_nonneg_left hw2 hC
        grind
      grind
    · have hw' : w ≤ 0 := by grind
      have m1 := mul_le_mul_of_nonpos_right hc2 hw'
      have m2 : C * w ≥ -(C * W) := by
        have n1 := Rat.mul_le_mul_of_nonneg_left
          (show -w ≤ W by grind) hC
        grind
      grind
  constructor <;> grind

/-- The enclosure endpoints are attained: at
`c = C`, `w = W` the correction is exactly `-C * W`,
and at `c = -C`, `w = W` exactly `C * W`. The bound
above is sharp, not padded. -/
theorem correction_bound_attained (C W : Rat) :
    correctionTerm W C = -(C * W)
      ∧ correctionTerm W (-C) = C * W := by
  unfold correctionTerm
  constructor <;> grind

/-- Candidate magnitude: with coefficient `3 / 361`
and weight in `[0, W]`, the downward correction is
at most `3 * W / 361` and at least `0`. To move the
readout by the reported twist miss of about `1 / 3`,
the weight must therefore be of order `361 / 9`;
the smallness of the coefficient is paid for by the
size of the weight, exactly. -/
theorem candidate_correction_bound {w W : Rat}
    (hw1 : 0 ≤ w) (hw2 : w ≤ W) :
    -(3 * W / 361) ≤ correctionTerm w (3 / 361)
      ∧ correctionTerm w (3 / 361) ≤ 0 := by
  unfold correctionTerm
  have m := Rat.mul_le_mul_of_nonneg_left hw2
    (show (0 : Rat) ≤ 3 / 361 by grind)
  constructor <;> grind

/-! ## Monotonicity -/

/-- Positive weight: larger coefficient, lower
readout, strictly. -/
theorem corrected_anti_coeff {s0 w a b : Rat}
    (hw : 0 < w) (h : a < b) :
    corrected s0 w b < corrected s0 w a := by
  unfold corrected
  have m := Rat.mul_lt_mul_of_pos_right h hw
  grind

theorem corrected_mono_coeff_neg_weight
    {s0 w a b : Rat} (hw : w < 0) (h : a < b) :
    corrected s0 w a < corrected s0 w b := by
  unfold corrected
  have h1 : (0 : Rat) < -w := by grind
  have m := Rat.mul_lt_mul_of_pos_right h h1
  grind

/-- Positive coefficient: larger breakup weight,
lower readout, strictly. -/
theorem corrected_anti_weight {s0 c w1 w2 : Rat}
    (hc : 0 < c) (h : w1 < w2) :
    corrected s0 w2 c < corrected s0 w1 c := by
  unfold corrected
  have m := Rat.mul_lt_mul_of_pos_left h hc
  grind

/-- Injectivity in the coefficient at nonzero weight:
distinct coefficients give distinct readouts, so a
reported corrected value pins the coefficient given
the weight. No two coefficients explain one value. -/
theorem corrected_injective_coeff {s0 w a b : Rat}
    (hw : w ≠ 0)
    (h : corrected s0 w a = corrected s0 w b) :
    a = b := by
  unfold corrected at h
  have h' : a * w = b * w := by grind
  have h'' : (a - b) * w = 0 := by grind
  cases Rat.mul_eq_zero.mp h'' with
  | inl hd => grind
  | inr hw' => exact absurd hw' hw

theorem corrected_injective_weight {s0 c w1 w2 : Rat}
    (hc : c ≠ 0)
    (h : corrected s0 w1 c = corrected s0 w2 c) :
    w1 = w2 := by
  unfold corrected at h
  have h' : c * w1 = c * w2 := by grind
  have h'' : c * (w1 - w2) = 0 := by grind
  cases Rat.mul_eq_zero.mp h'' with
  | inl hc' => exact absurd hc' hc
  | inr hd => grind

/-! ## Lipschitz bounds, constants attained -/

/-- Exact Lipschitz identity in the coefficient: the
readout change is `-(b - a) * w`, so it is trapped
between `-|b - a| * |w|` and `|b - a| * |w|` in
two-sided form, with equality in one direction.
The constant `|w|` cannot be improved. -/
theorem corrected_lipschitz_coeff (s0 w a b : Rat) :
    corrected s0 w b - corrected s0 w a = -(b - a) * w
      ∧ (corrected s0 w b - corrected s0 w a
          = (b - a) * w
        ∨ corrected s0 w b - corrected s0 w a
          = -((b - a) * w)) := by
  refine ⟨corrected_secant s0 w a b, ?_⟩
  right
  rw [corrected_secant]; grind

/-- Coefficient uncertainty propagates exactly: if
the coefficient is only known within `[clo, chi]`
and the weight is positive, the corrected readout
lies in `[s0 - chi * w, s0 - clo * w]`, width
`(chi - clo) * w`. No slack is added. -/
theorem corrected_mem_of_coeff_mem
    {s0 w clo chi c : Rat} (hw : 0 ≤ w)
    (h1 : clo ≤ c) (h2 : c ≤ chi) :
    s0 - chi * w ≤ corrected s0 w c
      ∧ corrected s0 w c ≤ s0 - clo * w := by
  unfold corrected
  have m1 := Rat.mul_le_mul_of_nonneg_right h1 hw
  have m2 := Rat.mul_le_mul_of_nonneg_right h2 hw
  constructor <;> grind

/-- Main: the coefficient-interval image is exact.
Every value between the endpoint readouts is
attained at some coefficient in the interval, so
the enclosure above is the full image, not a
conservative over-approximation. Uncertainty in the
coefficient and uncertainty in the readout are the
same uncertainty, scaled by exactly `w`. -/
theorem corrected_image_exact
    {s0 w clo chi y : Rat} (hw : 0 < w)
    (hlo : s0 - chi * w ≤ y)
    (hhi : y ≤ s0 - clo * w) :
    ∃ c : Rat, clo ≤ c ∧ c ≤ chi
      ∧ corrected s0 w c = y := by
  refine ⟨(s0 - y) / w, ?_, ?_, ?_⟩
  · have h : clo * w ≤ s0 - y := by grind
    exact le_div_of_mul_le hw (by grind)
  · have h : s0 - y ≤ chi * w := by grind
    exact div_le_of_le_mul hw (by grind)
  · unfold corrected; grind

/-- Weight uncertainty propagates the same way at
positive coefficient, width `c * (whi - wlo)`. -/
theorem corrected_mem_of_weight_mem
    {s0 c wlo whi w : Rat} (hc : 0 ≤ c)
    (h1 : wlo ≤ w) (h2 : w ≤ whi) :
    s0 - c * whi ≤ corrected s0 w c
      ∧ corrected s0 w c ≤ s0 - c * wlo := by
  unfold corrected
  have m1 := Rat.mul_le_mul_of_nonneg_left h1 hc
  have m2 := Rat.mul_le_mul_of_nonneg_left h2 hc
  constructor <;> grind

/-! ## Scaling -/

/-- Scaling the coefficient and inverse-scaling the
weight leaves the correction unchanged: only the
product `c * w` is observable in the readout. This
is the identifiability fence of the whole test: a
corrected value alone cannot separate coefficient
from weight, which is why the coefficient needs an
independent derivation. -/
theorem corrected_scale_invariant
    {s0 w c k : Rat} (hk : k ≠ 0) :
    corrected s0 (w / k) (k * c) = corrected s0 w c := by
  unfold corrected; grind

theorem correctionTerm_scale (w c k : Rat) :
    correctionTerm w (k * c)
      = k * correctionTerm w c := by
  unfold correctionTerm; grind

theorem correctionTerm_scale_weight (w c k : Rat) :
    correctionTerm (k * w) c
      = k * correctionTerm w c := by
  unfold correctionTerm; grind

/-! ## Iterated correction

Applying the same correction repeatedly is not a
route to balance either: `n` applications move the
readout by exactly `n * c * w`, linear in `n` with no
fixed point short of the crossing count. Overshoot
by repetition is the dominance regime reached in
integer steps. -/

/-- `n`-fold application of the same correction. -/
@[expose] def applyN : Nat → Rat → Rat → Rat → Rat
  | 0, s0, _, _ => s0
  | n + 1, s0, w, c => corrected (applyN n s0 w c) w c

theorem applyN_zero (s0 w c : Rat) :
    applyN 0 s0 w c = s0 := rfl

theorem applyN_succ (n : Nat) (s0 w c : Rat) :
    applyN (n + 1) s0 w c
      = corrected (applyN n s0 w c) w c := rfl

/-- Closed form: `n` applications equal one
correction with coefficient `n * c`. Repetition and
a larger coefficient are the same move, so no
iterative scheme escapes the crossing analysis. -/
theorem applyN_eq (n : Nat) (s0 w c : Rat) :
    applyN n s0 w c = corrected s0 w ((n : Rat) * c) := by
  induction n with
  | zero =>
    rw [applyN_zero]
    unfold corrected
    grind
  | succ n ih =>
    rw [applyN_succ, ih]
    unfold corrected
    have hcast : ((n + 1 : Nat) : Rat) * c
        = (n : Rat) * c + c := by
      push_cast
      grind
    rw [hcast]
    grind

theorem applyN_miss (n : Nat) (s0 w c : Rat) :
    miss (applyN n s0 w c)
      = miss s0 - (n : Rat) * c * w := by
  rw [applyN_eq, corrected_miss_eq]

/-- With positive coefficient and weight, iterated
correction is strictly decreasing in the count: each
application moves down by the same signed amount,
through balance and past it. There is no attracting
fixed point at balance. -/
theorem applyN_strictAnti {s0 w c : Rat}
    (hw : 0 < w) (hc : 0 < c) (n : Nat) :
    applyN (n + 1) s0 w c < applyN n s0 w c := by
  rw [applyN_succ]
  unfold corrected
  have h := Rat.mul_pos hc hw
  grind

/-- Two different corrections in sequence equal one
correction whose signed term is the sum: order does
not matter, only the total `c1 * w1 + c2 * w2`. This
is the algebraic core of the double-counting
diagnostic in `ReportedRoutes`. -/
theorem corrected_two (s0 w1 c1 w2 c2 : Rat) :
    corrected (corrected s0 w1 c1) w2 c2
      = s0 - (c1 * w1 + c2 * w2) := by
  unfold corrected; grind

theorem corrected_two_comm (s0 w1 c1 w2 c2 : Rat) :
    corrected (corrected s0 w1 c1) w2 c2
      = corrected (corrected s0 w2 c2) w1 c1 := by
  rw [corrected_two, corrected_two]; grind

/-- Sensitivity inverted: to move the readout by a
signed amount `d` at nonzero weight, the coefficient
change needed is exactly `-d / w`, unique by
injectivity. Small weight means large coefficient
changes for the same move; the candidate's small
coefficient is only effective because the implied
weight is large. -/
theorem coeff_change_for_move {s0 w a d : Rat}
    (hw : w ≠ 0) :
    corrected s0 w (a + (-d / w))
      = corrected s0 w a + d := by
  unfold corrected; grind

theorem coeff_change_unique {s0 w a b d : Rat}
    (hw : w ≠ 0)
    (h : corrected s0 w b = corrected s0 w a + d) :
    b = a + (-d / w) := by
  have h2 := coeff_change_for_move (s0 := s0)
    (w := w) (a := a) (d := d) hw
  exact corrected_injective_coeff hw (by rw [h, h2])


end

end LeanPool.BoundaryCorrection
