/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BoundaryCorrection.Regimes

/-!
# Boundary correction: the reported routes

Candidate model only. Claims only what Lean proves.

The five reported readout values from Joseph Bolle,
"Boundary Correction Test for the Superfluid Bubble
Density Balance", Zenodo DOI 10.5281/zenodo.24760586
(CC BY 4.0 background; this Lean source is
Apache-2.0), enter here as exact rationals equal to
the reported decimals:

* gravity profile alone: `152.144241`;
* bond-ratio twist `arctan 2`: `190.333170`;
* boundary correction, factor `358 / 361` on breakup
  bonds only: `189.999213114462`;
* angle route `tan k = 75 / 38`: `190.0049361735`;
* angle route plus boundary correction combined:
  `189.6717812819`.

Fence: these are reported values, taken as declared
inputs. This project does not recompute the C19
lattice sums behind them, does not formalize
`arctan`, and does not claim the values are correct
outputs of the lattice model. What is proved is the
exact arithmetic of the reported values: their signed
misses, their ordering, how much closer the boundary
route is than the others, the near-additivity of the
two corrections (the double-counting diagnostic),
and the conditional weight and fraction the boundary
value would imply. If a recomputation changes a
reported decimal, the theorems here are about the
old decimal and must be restated; nothing here
launders a reported number into a derived one.

Signed amplitudes: every miss below is signed.
Positive is above balance, negative below.
-/

namespace LeanPool.BoundaryCorrection

public section

/-- Reported gravity-only readout `152.144241`.
Declared reported input, not recomputed here. -/
@[expose] def gravityReported : Rat :=
  152144241 / 1000000

/-- Reported bond-ratio twist readout `190.333170`.
Declared reported input. -/
@[expose] def twistReported : Rat :=
  190333170 / 1000000

/-- Reported boundary-correction readout
`189.999213114462`. Declared reported input. -/
@[expose] def boundaryReported : Rat :=
  189999213114462 / 1000000000000

/-- Reported angle-route readout `190.0049361735`.
Declared reported input. -/
@[expose] def angleReported : Rat :=
  1900049361735 / 10000000000

/-- Reported combined readout `189.6717812819`:
angle route with the boundary correction also
applied. Declared reported input. -/
@[expose] def combinedReported : Rat :=
  1896717812819 / 10000000000

/-! ## Signed misses of the reported routes -/

theorem gravity_miss :
    miss gravityReported = -37855759 / 1000000
      ∧ miss gravityReported < -37 := by
  unfold miss gravityReported balanceTarget
  constructor <;> grind

theorem twist_miss :
    miss twistReported = 33317 / 100000
      ∧ 333 / 1000 < miss twistReported
      ∧ miss twistReported < 334 / 1000 := by
  unfold miss twistReported balanceTarget
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem boundary_miss :
    miss boundaryReported
        = -786885538 / 1000000000000
      ∧ -1 / 1000 < miss boundaryReported
      ∧ miss boundaryReported < 0 := by
  unfold miss boundaryReported balanceTarget
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem angle_miss :
    miss angleReported = 49361735 / 10000000000
      ∧ 0 < miss angleReported
      ∧ miss angleReported < 5 / 1000 := by
  unfold miss angleReported balanceTarget
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem combined_miss :
    miss combinedReported
        = -3282187181 / 10000000000
      ∧ miss combinedReported < -328 / 1000
      ∧ -329 / 1000 < miss combinedReported := by
  unfold miss combinedReported balanceTarget
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## Ordering and closeness -/

/-- Main: reported ordering. Gravity alone is far
below balance; the combined route overshoots below;
the boundary route is below balance but within
`1 / 1000`; the angle route is above within
`5 / 1000`; the twist route is above by about
`1 / 3`. In one line:
gravity < combined < boundary < 190 < angle < twist,
with the stated enclosures. -/
theorem reported_ordering :
    gravityReported < combinedReported
      ∧ combinedReported < boundaryReported
      ∧ boundaryReported < balanceTarget
      ∧ balanceTarget < angleReported
      ∧ angleReported < twistReported
      ∧ balanceTarget - boundaryReported < 1 / 1000
      ∧ angleReported - balanceTarget < 5 / 1000
      ∧ 333 / 1000 < twistReported - balanceTarget := by
  unfold gravityReported combinedReported
    boundaryReported angleReported twistReported
    balanceTarget
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Main: the boundary route is the closest reported
route by a wide exact factor. Its signed miss
magnitude is under `1 / 1000`; the angle miss is more
than `6` times larger, the twist miss more than
`400` times larger, and the gravity miss more than
`40000` times larger. Closeness is a fact about the
reported decimals; whether it is evidence for the
coefficient depends on the coefficient's independent
derivation, which is the open step. -/
theorem reported_boundary_closest :
    -miss boundaryReported < 1 / 1000
      ∧ 6 * (-miss boundaryReported)
        < miss angleReported
      ∧ 400 * (-miss boundaryReported)
        < miss twistReported
      ∧ 40000 * (-miss boundaryReported)
        < -miss gravityReported
      ∧ 400 * (-miss boundaryReported)
        < -miss combinedReported := by
  unfold miss gravityReported twistReported
    boundaryReported angleReported combinedReported
    balanceTarget
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Main: no reported route is exact. Every reported
value differs from balance, with the signs as
stated: gravity, boundary, and combined below;
twist and angle above. A claim of exact balance
from any of these decimals is false as stated; the
honest claim is closeness within the enclosures
above. -/
theorem no_route_exact :
    gravityReported ≠ balanceTarget
      ∧ twistReported ≠ balanceTarget
      ∧ boundaryReported ≠ balanceTarget
      ∧ angleReported ≠ balanceTarget
      ∧ combinedReported ≠ balanceTarget
      ∧ miss gravityReported < 0
      ∧ 0 < miss twistReported
      ∧ miss boundaryReported < 0
      ∧ 0 < miss angleReported
      ∧ miss combinedReported < 0 := by
  unfold miss gravityReported twistReported
    boundaryReported angleReported combinedReported
    balanceTarget
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    grind

/-! ## The two corrections and double counting -/

/-- Each single correction moves the twist readout
down by about `1 / 3`: boundary delta and angle
delta both lie in `(-334 / 1000, -333 / 1000)` up to
the stated bounds, signed. The two routes are
nearly the same size move, which is what makes the
double-counting question sharp. -/
theorem single_correction_deltas :
    -334 / 1000 < boundaryReported - twistReported
      ∧ boundaryReported - twistReported < -333 / 1000
      ∧ -329 / 1000 < angleReported - twistReported
      ∧ angleReported - twistReported < -328 / 1000 := by
  unfold boundaryReported twistReported angleReported
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Main: near-additivity, the double-counting
diagnostic. The combined move differs from the sum
of the two single moves by an interaction term in
`(0, 1 / 1000)`: the corrections add almost exactly,
so applying both counts nearly the same downward
move twice and overshoots to a signed miss below
`-328 / 1000`. This is exact arithmetic of the
reported decimals. It supports, but does not prove,
the source record's suggestion that the angle shift
and the boundary correction are one boundary effect
counted two ways; identifying them needs the missing
action variation, not this arithmetic. -/
theorem interaction_small :
    0 < combinedReported - boundaryReported
        - angleReported + twistReported
      ∧ combinedReported - boundaryReported
          - angleReported + twistReported < 1 / 1000
      ∧ combinedReported - twistReported
        = (boundaryReported - twistReported)
          + (angleReported - twistReported)
          + (combinedReported - boundaryReported
            - angleReported + twistReported)
      ∧ miss combinedReported < -328 / 1000 := by
  unfold miss combinedReported boundaryReported
    angleReported twistReported balanceTarget
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Applying the second correction to either single
route makes the signed miss strictly worse in
magnitude than the boundary route alone: the
combined magnitude exceeds `400` times the boundary
magnitude, proved in `reported_boundary_closest`,
and here the combined value is farther from balance
than the twist value it started from is above it,
up to the stated comparison. -/
theorem combined_overshoots :
    combinedReported < balanceTarget
      ∧ balanceTarget - combinedReported
        > 328 / 1000
      ∧ boundaryReported - combinedReported
        > 327 / 1000 := by
  unfold combinedReported boundaryReported
    balanceTarget
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## What the boundary value would imply

Conditional statements. If the boundary readout is
the twist readout corrected at coefficient `3 / 361`
with breakup weight `w`, then `w` is pinned to a
narrow bracket and the applied fraction of crossing
is pinned just above `1`. These are consequences of
the reported decimals under the model, not
measurements of `w`. -/

theorem implied_weight_bracket {w : Rat}
    (h : corrected twistReported w (3 / 361)
      = boundaryReported) :
    40 < w ∧ w < 41 := by
  unfold corrected twistReported boundaryReported at h
  constructor <;> grind

/-- The implied fraction of the crossing coefficient
is between `1` and `1003 / 1000`: a slight overshoot,
consistent with the small negative signed miss, and
far inside the improvement window `(0, 2)` of
`Regimes`. The correction helps by the exact
criterion there; it does not balance. -/
theorem implied_fraction_bracket :
    1 < (twistReported - boundaryReported)
        / (twistReported - balanceTarget)
      ∧ (twistReported - boundaryReported)
          / (twistReported - balanceTarget)
        < 1003 / 1000 := by
  unfold twistReported boundaryReported balanceTarget
  constructor
  · rw [Rat.lt_div_iff (by grind)]; grind
  · rw [Rat.div_lt_iff (by grind)]; grind

/-- Gravity alone cannot be repaired by the candidate
coefficient at any weight in the implied bracket:
correcting the gravity readout at `3 / 361` with
`0 ≤ w ≤ 41` stays below `153`, nowhere near
balance. The twist is load-bearing; the boundary
correction is a small final adjustment, not the
mechanism that reaches the balance neighbourhood. -/
theorem gravity_not_repaired {w : Rat}
    (hw1 : 0 ≤ w) (hw2 : w ≤ 41) :
    corrected gravityReported w (3 / 361) < 153
      ∧ corrected gravityReported w (3 / 361)
        ≤ gravityReported := by
  unfold corrected gravityReported
  have m := Rat.mul_le_mul_of_nonneg_left hw2
    (show (0 : Rat) ≤ 3 / 361 by grind)
  have m2 := Rat.mul_nonneg
    (show (0 : Rat) ≤ 3 / 361 by grind) hw1
  constructor <;> grind

/-- Conversely, at the implied weight bracket the
candidate coefficient moves the twist readout by
between `332 / 1000` and `342 / 1000`, bracketing
the reported boundary move. A consistency enclosure,
not a recomputation. -/
theorem candidate_move_bracket {w : Rat}
    (hw1 : 40 < w) (hw2 : w < 41) :
    332 / 1000
        < twistReported
          - corrected twistReported w (3 / 361)
      ∧ twistReported
          - corrected twistReported w (3 / 361)
        < 342 / 1000 := by
  unfold corrected twistReported
  have m1 := Rat.mul_lt_mul_of_pos_left hw1
    (show (0 : Rat) < 3 / 361 by grind)
  have m2 := Rat.mul_lt_mul_of_pos_left hw2
    (show (0 : Rat) < 3 / 361 by grind)
  constructor <;> grind

end

end LeanPool.BoundaryCorrection
