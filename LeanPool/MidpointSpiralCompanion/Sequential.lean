/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MidpointSpiralCompanion.Contraction
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A moving midpoint window and its conserved center

Each stroke shifts the four-point window and appends the midpoint of its first edge.
Four strokes form one original sweep. The centroid drift determines a conserved weighted
center, and the variance bound gives geometric decay of squared distances to that center.
-/

namespace LeanPool.MidpointSpiralCompanion

public section

/-- Shift the window by one stroke of the four-vertex constant-half recurrence. -/
@[expose] def nextMidpointWindow (q : Quad) : Quad :=
  ⟨q.b, q.c, q.d, midPt q.a q.b⟩

/-- The active window after a specified number of strokes. -/
@[expose] def midpointWindow (q : Quad) : Nat → Quad
  | 0 => q
  | n + 1 => nextMidpointWindow (midpointWindow q n)

/-- The coordinate midpoint is Mathlib's affine midpoint over the rationals. -/
theorem midPt_eq_affine_midpoint (p q : Pt) : midPt p q =
    (letI : Invertible (2 : Rat) := invertibleOfNonzero two_ne_zero
     midpoint Rat p q) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  apply pt_ext <;> simp [midPt, div_eq_mul_inv] <;> ring

/-- The leading vertices satisfy the midpoint recurrence with a four-stroke lag. -/
theorem midpointWindow_recurrence (q : Quad) (n : Nat) :
    (midpointWindow q (n + 4)).a =
      midPt (midpointWindow q n).a (midpointWindow q (n + 1)).a := rfl

/-- The sweep notation observes the same moving window every four strokes. -/
theorem midpointWindow_sweeps (q : Quad) (n : Nat) :
    midpointWindow q (4 * n) = iterSeq n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iterSeq_succ]
    change seqStep (midpointWindow q (4 * n)) = seqStep (iterSeq n q)
    rw [ih]

/-- The conserved center has vertex weights `(1, 2, 2, 2) / 7`. -/
@[expose] def sweepCenter (q : Quad) : Pt :=
  scalePt (1 / 7) (subPt (scalePt 8 (centroid q)) q.a)

/-- The exact centroid drift is cancelled by the changing first vertex. -/
theorem sweepCenter_seqStep (q : Quad) : sweepCenter (seqStep q) = sweepCenter q := by
  unfold sweepCenter
  change scalePt (1 / 7) (subPt (scalePt 8 (centroid (seqStep q))) (midPt q.a q.b)) =
    scalePt (1 / 7) (subPt (scalePt 8 (centroid q)) q.a)
  rw [(centroid_seq_drift q).1]
  apply pt_ext <;> simp only [scalePt, subPt, addPt, midPt] <;> ring

/-- The same center is conserved at every sweep. -/
theorem sweepCenter_iterSeq (q : Quad) (n : Nat) :
    sweepCenter (iterSeq n q) = sweepCenter q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterSeq_succ, sweepCenter_seqStep, ih]

/-- Sum of the four squared distances to a specified point. -/
@[expose] def errorAbout (q : Quad) (center : Pt) : Rat :=
  distSq q.a center + distSq q.b center + distSq q.c center + distSq q.d center

private theorem errorAbout_eq (q : Quad) (center : Pt) :
    errorAbout q center = variance q + 4 * distSq (centroid q) center := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [errorAbout, variance, centroid, distSq, normSq, subPt]
  ring

private theorem centroid_sweepCenter_error (q : Quad) :
    distSq (centroid q) (sweepCenter q) = normSq (subPt q.a (centroid q)) / 49 := by
  simp only [distSq, sweepCenter, scalePt, subPt, normSq]
  ring

/-- The sum of squared vertex errors about the conserved center decays geometrically. -/
theorem sweepCenter_error_bound (q : Quad) (n : Nat) :
    pow2 n * errorAbout (iterSeq n q) (sweepCenter q) ≤ (53 / 49) * variance q := by
  let current := iterSeq n q
  have hp := pow2_pos n
  have hvertex := normSq_a_centroid_le current
  have hvariance := variance_iterSeq_bound q n
  change pow2 n * variance current ≤ variance q at hvariance
  change pow2 n * errorAbout current (sweepCenter q) ≤ (53 / 49) * variance q
  have hinvariant : sweepCenter current = sweepCenter q := sweepCenter_iterSeq q n
  rw [← hinvariant, errorAbout_eq, centroid_sweepCenter_error]
  calc
    _ ≤ pow2 n * (variance current + 4 * (variance current / 49)) := by
      exact Rat.mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = (53 / 49) * (pow2 n * variance current) := by ring
    _ ≤ (53 / 49) * variance q := Rat.mul_le_mul_of_nonneg_left hvariance (by norm_num)

/-- The two nonadjacent edges of the area-sign-flip seed cross at interior parameters. -/
theorem flipQuad_interior_crossing :
    0 < (4 / 7 : Rat) ∧ (4 / 7 : Rat) < 1 ∧ 0 < (3 / 7 : Rat) ∧ (3 / 7 : Rat) < 1 ∧
      addPt (scalePt (1 - 4 / 7) flipQuad.b) (scalePt (4 / 7) flipQuad.c) =
        addPt (scalePt (1 - 3 / 7) flipQuad.d) (scalePt (3 / 7) flipQuad.a) := by
  norm_num [flipQuad, addPt, scalePt]

end

end LeanPool.MidpointSpiralCompanion
