/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonProtocol.Basic

/-!
# When the protocol can and cannot decide

An uncertainty statement is an interval.  Against a
pre-registered threshold it has exactly three verdicts:
decided above, decided below, or straddling, and straddling
is exactly the inconclusive case.  This module proves the
trichotomy, characterizes inconclusiveness by the distance
from the interval center to the threshold versus the radius,
and proves the two boundary facts that govern any future
run: an interval centered exactly on the threshold never
decides at any positive radius, while an interval centered
off the threshold decides once the radius drops below the
distance.  Precision buys decision exactly when the truth is
not on the boundary.

The same separation logic governs comparing two hypotheses or
two methods by intervals: a threshold separates two intervals
if and only if they are disjoint with a gap, and overlapping
intervals cannot be separated by any threshold rule.  The
declared residual interval `38 ± 63` straddles zero, which is
the interval form of "under one sigma, not a detection".
-/

namespace LeanPool.MuonProtocol

public section

/-! ## The verdict trichotomy -/

/-- Exactly one verdict holds for any nonempty interval
against any threshold: decided above, decided below, or
straddling.  There is no fourth outcome and no overlap
between verdicts, so a protocol report of "inconclusive" is
a definite state, not a missing analysis. -/
theorem verdict_trichotomy {lo hi t : Rat} (h : lo ≤ hi) :
    (DecidesAbove lo hi t ∧ ¬ DecidesBelow lo hi t
        ∧ ¬ Straddles lo hi t)
      ∨ (DecidesBelow lo hi t ∧ ¬ DecidesAbove lo hi t
        ∧ ¬ Straddles lo hi t)
      ∨ (Straddles lo hi t ∧ ¬ DecidesAbove lo hi t
        ∧ ¬ DecidesBelow lo hi t) := by
  unfold DecidesAbove DecidesBelow Straddles
  by_cases h1 : t < lo
  · left; grind
  · by_cases h2 : hi < t
    · right; left; grind
    · right; right; grind

/-- Inconclusive is exactly straddling: the protocol fails to
decide if and only if the interval contains the threshold. -/
theorem inconclusive_iff_straddles {lo hi t : Rat}
    (_h : lo ≤ hi) :
    (¬ DecidesAbove lo hi t ∧ ¬ DecidesBelow lo hi t)
      ↔ Straddles lo hi t := by
  unfold DecidesAbove DecidesBelow Straddles
  constructor <;> intro hh <;> grind

/-- A straddling interval genuinely allows both verdicts:
there are allowed values passing and allowed values failing
(unless the interval is the single threshold point, where the
value passes by the `≤` convention but with zero margin). -/
theorem straddles_allows_both {lo hi t : Rat}
    (hs : Straddles lo hi t) (hlo : lo < t) (_hhi : t < hi) :
    (∃ x, InInterval lo hi x ∧ passes t x)
      ∧ (∃ x, InInterval lo hi x ∧ ¬ passes t x) := by
  unfold Straddles InInterval passes at *
  constructor
  · exact ⟨hi, ⟨by grind, by grind⟩, by grind⟩
  · exact ⟨lo, ⟨by grind, by grind⟩, by grind⟩

/-- Margin form: deciding above with margin `m` is the same
as the whole interval clearing the threshold by `m`.  A
reported margin is therefore a statement about the nearest
interval endpoint, nothing else. -/
theorem decidesAbove_margin_iff {lo hi t m : Rat} :
    t + m < lo ↔ DecidesAbove lo hi (t + m) := by
  unfold DecidesAbove; grind

/-! ## Center, radius, and the decision boundary -/

/-- In center-radius form, the protocol decides if and only
if the radius is below the distance from center to threshold.
This is the complete precision requirement for a decision:
no other feature of the interval matters. -/
theorem decides_iff_radius_lt_distance {c r t : Rat}
    (hr : 0 ≤ r) :
    (DecidesAbove (c - r) (c + r) t
        ∨ DecidesBelow (c - r) (c + r) t)
      ↔ r < absRat (c - t) := by
  unfold DecidesAbove DecidesBelow absRat
  split <;> constructor <;> intro h
  · rcases h with h | h <;> grind
  · by_cases hc : t < c
    · left; grind
    · right; grind
  · rcases h with h | h <;> grind
  · by_cases hc : t < c
    · left; grind
    · right; grind

/-- Inconclusive in center-radius form: radius at least the
distance to threshold.  At equality the interval endpoint
touches the threshold and the verdict is still inconclusive,
so the precision requirement is strict. -/
theorem straddles_iff_distance_le_radius {c r t : Rat}
    (_hr : 0 ≤ r) :
    Straddles (c - r) (c + r) t ↔ absRat (c - t) ≤ r := by
  unfold Straddles
  rw [absRat_le_iff]
  constructor <;> intro h <;> grind

/-- Centered on the threshold, never decides: if the central
value equals the threshold, every positive radius straddles.
More data of the same kind cannot fix a boundary truth; the
protocol must move the threshold or accept inconclusive. -/
theorem centered_on_threshold_never_decides {t r : Rat}
    (hr : 0 < r) :
    Straddles (t - r) (t + r) t
      ∧ ¬ DecidesAbove (t - r) (t + r) t
      ∧ ¬ DecidesBelow (t - r) (t + r) t := by
  unfold Straddles DecidesAbove DecidesBelow
  grind

/-- Centered off the threshold, shrinking decides: once the
radius is below the distance, the verdict is decided, and
the side is the side of the center.  Together with the
previous theorem this is the exact dichotomy for whether
improved precision can ever settle the question. -/
theorem shrinking_decides_off_threshold {c t r : Rat}
    (_hct : c ≠ t) (hr : r < absRat (c - t)) (_hr0 : 0 ≤ r) :
    (t < c → DecidesAbove (c - r) (c + r) t)
      ∧ (c < t → DecidesBelow (c - r) (c + r) t) := by
  unfold DecidesAbove DecidesBelow absRat at *
  split at hr <;> constructor <;> intro h <;> grind

/-- The required radius is attainable as a strict bound:
for any off-threshold center there are radii that decide and
radii that do not, with the boundary at exactly the distance.
A precision target must therefore be stated as a strict
inequality against the distance, not an equality. -/
theorem decision_radius_boundary_sharp {c t : Rat}
    (hct : c ≠ t) :
    (∃ r, 0 < r ∧ Straddles (c - r) (c + r) t)
      ∧ (∃ r, 0 < r ∧ (DecidesAbove (c - r) (c + r) t
          ∨ DecidesBelow (c - r) (c + r) t)) := by
  have hd : 0 < absRat (c - t) := by
    apply absRat_pos_of_ne
    intro h; apply hct; grind
  constructor
  · refine ⟨absRat (c - t), hd, ?_⟩
    rw [straddles_iff_distance_le_radius (by grind)]
    grind
  · refine ⟨absRat (c - t) / 2, by grind, ?_⟩
    rw [decides_iff_radius_lt_distance (by grind)]
    grind

/-- Shrinking an interval preserves a decided verdict:
nested intervals cannot undecide.  A later, tighter analysis
that reverses a decided verdict has moved the center, not
merely shrunk the radius, and the protocol should say so. -/
theorem nested_interval_preserves_decision
    {lo hi lo' hi' t : Rat}
    (hlo : lo ≤ lo') (_hhi : hi' ≤ hi)
    (hd : DecidesAbove lo hi t) : DecidesAbove lo' hi' t := by
  unfold DecidesAbove at *; grind

theorem nested_interval_preserves_decision_below
    {lo hi lo' hi' t : Rat}
    (_hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (hd : DecidesBelow lo hi t) : DecidesBelow lo' hi' t := by
  unfold DecidesBelow at *; grind

/-- Widening can undecide: any decided interval, widened
enough, straddles.  Conservative error inflation therefore
has a definite cost, measured by the margin it consumes. -/
theorem widening_can_undecide {lo hi t : Rat}
    (h : lo ≤ hi) (hd : DecidesAbove lo hi t) :
    ∃ lo', lo' < lo ∧ Straddles lo' hi t := by
  unfold DecidesAbove Straddles at *
  exact ⟨t, by grind, by grind, by grind⟩

/-! ## Separating two intervals -/

/-- A threshold separates two intervals, one entirely below
and one entirely above, if and only if there is a strict gap
between them.  Separation is a property of the intervals, not
of analyst ingenuity in choosing the threshold. -/
theorem threshold_separates_iff_gap {aLo aHi bLo bHi : Rat} :
    (∃ t, DecidesBelow aLo aHi t ∧ DecidesAbove bLo bHi t)
      ↔ aHi < bLo := by
  unfold DecidesBelow DecidesAbove
  constructor
  · rintro ⟨t, h1, h2⟩; grind
  · intro h
    exact ⟨(aHi + bLo) / 2, by grind, by grind⟩

/-- Overlapping intervals cannot be separated by any
threshold rule: if the intervals share a value, every
threshold puts that value on one side for both.  When the
lattice and dispersive intervals overlap, no threshold
decision between the methods is possible at that precision,
whatever rule is registered. -/
theorem overlapping_intervals_no_separation
    {aLo aHi bLo bHi : Rat}
    (h : ∃ x, InInterval aLo aHi x ∧ InInterval bLo bHi x) :
    ¬ ∃ t, DecidesBelow aLo aHi t ∧ DecidesAbove bLo bHi t := by
  intro hsep
  rw [threshold_separates_iff_gap] at hsep
  rcases h with ⟨x, ha, hb⟩
  unfold InInterval at ha hb
  grind

/-- The gap, when it exists, is the total margin budget: any
separating threshold leaves margins on the two sides summing
to less than the gap, and thresholds approaching the gap
endpoints approach the full gap.  Margin claims for both
sides at once are bounded by the gap. -/
theorem separation_margins_bounded_by_gap
    {aHi bLo t : Rat} (_h1 : aHi < t) (_h2 : t < bLo) :
    (t - aHi) + (bLo - t) = bLo - aHi := by grind

/-- Touching intervals do not separate: equality of endpoints
is overlap at a point, and the strict gap condition fails.
Precision targets stated with equality do not decide. -/
theorem touching_intervals_no_separation {aLo aHi bHi : Rat} :
    ¬ ∃ t, DecidesBelow aLo aHi t ∧ DecidesAbove aHi bHi t := by
  rw [threshold_separates_iff_gap]
  grind

/-! ## The declared residual interval -/

/-- The declared residual interval `38 ± 63` straddles zero:
the interval form of under-one-sigma.  Against a
pre-registered threshold of zero the current declared inputs
are inconclusive, and this theorem is the whole content of
that statement. -/
theorem declared_residual_straddles_zero :
    Straddles (residual - residualErr) (residual + residualErr) 0
      ∧ ¬ DecidesAbove (residual - residualErr)
          (residual + residualErr) 0
      ∧ ¬ DecidesBelow (residual - residualErr)
          (residual + residualErr) 0 := by
  unfold Straddles DecidesAbove DecidesBelow residual residualErr
  grind

/-- How much precision would decide the declared residual
against zero, if the center stayed at 38: any radius below
38 decides above, any radius at or above 38 straddles.  The
current radius 63 must shrink by more than 25, a factor
below 38/63 of its current size. -/
theorem declared_residual_decision_radius {r : Rat}
    (_hr : 0 ≤ r) :
    (DecidesAbove (residual - r) (residual + r) 0 ↔ r < 38)
      ∧ (Straddles (residual - r) (residual + r) 0 ↔ 38 ≤ r) := by
  unfold DecidesAbove Straddles residual
  constructor <;> constructor <;> intro h <;> grind

/-- Against a three-sigma-style threshold stated in absolute
units the same logic applies with the threshold moved: the
declared interval decides above threshold `t` exactly when
`t < -25`, the interval's lower endpoint.  No positive
threshold is decided by the declared inputs. -/
theorem declared_interval_decides_above_iff {t : Rat} :
    DecidesAbove (residual - residualErr)
        (residual + residualErr) t ↔ t < -25 := by
  unfold DecidesAbove residual residualErr
  grind

theorem declared_interval_no_positive_threshold {t : Rat}
    (ht : 0 ≤ t) :
    ¬ DecidesAbove (residual - residualErr)
        (residual + residualErr) t := by
  rw [declared_interval_decides_above_iff]
  grind

end

end LeanPool.MuonProtocol
