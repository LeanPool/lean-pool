/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MidpointSpiralCompanion.Basic

/-!
# Evolution: what the steps do over time

Companion to Fierthraix's original proposal (LeanPool
issue #1556; Fierthraix/midpoint-spirals), credited as
original proposer; nothing copied, its theorems not
reproved or claimed.  Joe Bolle and Kai, Apache-2.0.
Simultaneous step: centroid fixed, area halved,
parallelogram image.  Sequential sweep: exact centroid
drift.  Iteration statements by induction on step count;
fixed points exactly the constant quadrilaterals;
triangle and segment evolutions included.
-/

namespace LeanPool.MidpointSpiralCompanion

public section

/-! ## One simultaneous step -/

/-- The simultaneous step preserves the vertex sum. -/
theorem quadSum_simStep (q : Quad) :
    quadSum (simStep q) = quadSum q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [simStep, quadSum, midPt] <;> grind

/-- The simultaneous step fixes the centroid. -/
theorem centroid_simStep (q : Quad) :
    centroid (simStep q) = centroid q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [simStep, centroid, midPt] <;> grind

/-- The simultaneous step exactly halves signed area. -/
theorem signedArea_simStep (q : Quad) :
    2 * signedArea (simStep q) = signedArea q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  simp only [simStep, signedArea, crossPt, midPt]
  grind

/-- Varignon: simultaneous image is a parallelogram. -/
theorem simStep_parallelogram (q : Quad) :
    addPt (simStep q).a (simStep q).c
      = addPt (simStep q).b (simStep q).d := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [simStep, addPt, midPt] <;> grind

/-- The alternating sum of a simultaneous image vanishes, the same
parallelogram fact in slack form. -/
theorem altPt_simStep (q : Quad) :
    altPt (simStep q) = (0, 0) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [simStep, altPt, midPt] <;> grind

/-- First edge of the simultaneous image is half the first diagonal
displacement -/
theorem simStep_edge_a (q : Quad) :
    subPt (simStep q).b (simStep q).a
      = scalePt (1 / 2) (subPt q.c q.a) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [simStep, subPt, scalePt, midPt] <;> grind

/-- Second edge of the simultaneous image is half the second
diagonal displacement. -/
theorem simStep_edge_b (q : Quad) :
    subPt (simStep q).c (simStep q).b
      = scalePt (1 / 2) (subPt q.d q.b) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [simStep, subPt, scalePt, midPt] <;> grind

/-- Opposite edges of the simultaneous image are exact negatives,
the parallelogram in edge form. -/
theorem simStep_edge_opposite (q : Quad) :
    subPt (simStep q).d (simStep q).c
      = negPt (subPt (simStep q).b (simStep q).a) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [simStep, subPt, negPt, midPt] <;> grind

/-- Orientation of consecutive simultaneous edges is half the signed
area -/
theorem crossPt_simStep_edges (q : Quad) :
    crossPt (subPt (simStep q).b (simStep q).a)
        (subPt (simStep q).c (simStep q).b)
      = signedArea q / 2 := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  simp only [simStep, subPt, crossPt, midPt, signedArea]
  grind

/-! ## Iterated simultaneous evolution -/

/-- MAIN: centroid invariant through simultaneous evolution. -/
theorem centroid_iterSim (q : Quad) (n : Nat) :
    centroid (iterSim n q) = centroid q := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterSim_succ, centroid_simStep, ih]

/-- Sign helper -/
theorem pos_of_pow2_mul_pos {n : Nat} {x : Rat}
    (h : 0 < pow2 n * x) : 0 < x := by
  have hp := pow2_pos n
  by_cases hx : 0 < x
  · exact hx
  · have hle : 0 ≤ pow2 n * (-x) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

/-- MAIN: signed area at step n with sign preserved exactly. -/
theorem area_iterSim (q : Quad) (n : Nat) :
    pow2 n * signedArea (iterSim n q) = signedArea q
      ∧ (0 < signedArea q
        → 0 < signedArea (iterSim n q))
      ∧ (signedArea q < 0
        → signedArea (iterSim n q) < 0)
      ∧ (signedArea q = 0
        → signedArea (iterSim n q) = 0) := by
  have key : pow2 n * signedArea (iterSim n q)
      = signedArea q := by
    induction n with
    | zero =>
      simp only [pow2, iterSim]
      grind
    | succ k ih =>
      rw [iterSim_succ]
      have hstep := signedArea_simStep (iterSim k q)
      simp only [pow2]
      grind
  refine ⟨key, ?_, ?_, ?_⟩
  · intro h
    apply pos_of_pow2_mul_pos (n := n)
    rw [key]
    exact h
  · intro h
    have hpos : 0 < pow2 n
        * (-signedArea (iterSim n q)) := by
      have : pow2 n * (-signedArea (iterSim n q))
          = -signedArea q := by grind
      rw [this]
      grind
    have := pos_of_pow2_mul_pos hpos
    grind
  · intro h
    have hp := pow2_pos n
    rw [h] at key
    by_cases hx : signedArea (iterSim n q) = 0
    · exact hx
    · have hne : pow2 n * signedArea (iterSim n q) ≠ 0 := by
        intro hzero
        by_cases hsign : 0 < signedArea (iterSim n q)
        · have := Rat.mul_pos hp hsign
          grind
        · have hneg : signedArea (iterSim n q) < 0 := by
            grind
          have hprod : pow2 n * signedArea (iterSim n q)
              < 0 := by
            have := Rat.mul_pos hp
              (show (0 : Rat)
                < -signedArea (iterSim n q) by grind)
            grind
          grind
      grind

/-- Evolutions compose -/
theorem iterSim_add (m n : Nat) (q : Quad) :
    iterSim (n + m) q = iterSim m (iterSim n q) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : n + (k + 1) = (n + k) + 1 := by grind
    rw [h1, iterSim_succ, ih, iterSim_succ]

/-- Sequential evolutions compose the same way. -/
theorem iterSeq_add (m n : Nat) (q : Quad) :
    iterSeq (n + m) q = iterSeq m (iterSeq n q) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h1 : n + (k + 1) = (n + k) + 1 := by grind
    rw [h1, iterSeq_succ, ih, iterSeq_succ]

/-- The simultaneous step commutes with translation -/
theorem simStep_translate (t : Pt) (q : Quad) :
    simStep (translateQuad t q)
      = translateQuad t (simStep q) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  obtain ⟨tx, ty⟩ := t
  apply quad_ext <;> apply pt_ext <;>
    simp only [simStep, translateQuad, addPt, midPt] <;>
    grind

/-- The sequential sweep also commutes with translation; its drift
is a displacement, not a position effect. -/
theorem seqStep_translate (t : Pt) (q : Quad) :
    seqStep (translateQuad t q)
      = translateQuad t (seqStep q) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  obtain ⟨tx, ty⟩ := t
  apply quad_ext <;> apply pt_ext <;>
    simp only [seqStep, translateQuad, addPt, midPt] <;>
    grind

/-- The simultaneous step commutes with scaling about the origin. -/
theorem simStep_scale (s : Rat) (q : Quad) :
    simStep (scaleQuad s q) = scaleQuad s (simStep q) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply quad_ext <;> apply pt_ext <;>
    simp only [simStep, scaleQuad, scalePt, midPt] <;>
    grind

/-- The simultaneous step commutes with quarter turn -/
theorem simStep_rot (q : Quad) :
    simStep (rotQuad q) = rotQuad (simStep q) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply quad_ext <;> apply pt_ext <;>
    simp only [simStep, rotQuad, rotPt, midPt] <;> grind

/-- Signed area is translation invariant. -/
theorem signedArea_translate (t : Pt) (q : Quad) :
    signedArea (translateQuad t q) = signedArea q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  obtain ⟨tx, ty⟩ := t
  simp only [signedArea, translateQuad, addPt, crossPt]
  grind

/-- Signed area scales by the square of the scale factor; in
particular negative scaling preserves orientation. -/
theorem signedArea_scale (s : Rat) (q : Quad) :
    signedArea (scaleQuad s q) = s * s * signedArea q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  simp only [signedArea, scaleQuad, scalePt, crossPt]
  grind

/-! ## One sequential sweep: exact drift -/

/-- The sequential sweep moves the vertex sum by exactly a quarter
of the first edge displacement. -/
theorem quadSum_seqStep (q : Quad) :
    quadSum (seqStep q)
      = addPt (quadSum q)
          (scalePt (1 / 4) (subPt q.b q.a)) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [seqStep, quadSum, addPt, scalePt, subPt,
      midPt] <;> grind

/-- MAIN: sequential centroid drift, exact sixteenth of first edge. -/
theorem centroid_seq_drift (q : Quad) :
    centroid (seqStep q)
        = addPt (centroid q)
            (scalePt (1 / 16) (subPt q.b q.a))
      ∧ normSq (subPt (centroid (seqStep q)) (centroid q))
          = distSq q.b q.a / 256 := by
  constructor
  · obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    apply pt_ext <;>
      simp only [seqStep, centroid, addPt, scalePt, subPt,
        midPt] <;> grind
  · obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    simp only [seqStep, centroid, subPt, normSq, distSq,
      midPt]
    grind

/-- Exact sequential area correction -/
theorem signedArea_seqStep (q : Quad) :
    16 * signedArea (seqStep q)
      = 8 * signedArea q - 2 * crossPt q.a q.b
        + crossPt (subPt q.a q.b) (addPt q.c q.d) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  simp only [seqStep, signedArea, crossPt, subPt, addPt,
    midPt]
  grind

/-- Each single-vertex update moves the vertex sum by half the edge
it reads; the sweep drift is the telescoped sum of the four. -/
theorem quadSum_updA (q : Quad) :
    quadSum (updA q)
      = addPt (quadSum q)
          (scalePt (1 / 2) (subPt q.b q.a)) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  apply pt_ext <;>
    simp only [updA, quadSum, addPt, scalePt, subPt,
      midPt] <;> grind

/-! ## Fixed points -/

/-- A simultaneous fixed point has all vertices equal, read off the
first three vertex equations. -/
theorem eq_of_simStep_fixed {q : Quad}
    (h : simStep q = q) :
    q.a = q.b ∧ q.b = q.c ∧ q.c = q.d := by
  have ha : midPt q.a q.b = q.a := congrArg Quad.a h
  have hb : midPt q.b q.c = q.b := congrArg Quad.b h
  have hc : midPt q.c q.d = q.c := congrArg Quad.c h
  exact ⟨(midPt_eq_left_iff q.a q.b).mp ha,
    (midPt_eq_left_iff q.b q.c).mp hb,
    (midPt_eq_left_iff q.c q.d).mp hc⟩

/-- A sequential fixed point also has all vertices equal, from the
same first three equations. -/
theorem eq_of_seqStep_fixed {q : Quad}
    (h : seqStep q = q) :
    q.a = q.b ∧ q.b = q.c ∧ q.c = q.d := by
  have ha : midPt q.a q.b = q.a := congrArg Quad.a h
  have hb : midPt q.b q.c = q.b := congrArg Quad.b h
  have hc : midPt q.c q.d = q.c := congrArg Quad.c h
  exact ⟨(midPt_eq_left_iff q.a q.b).mp ha,
    (midPt_eq_left_iff q.b q.c).mp hb,
    (midPt_eq_left_iff q.c q.d).mp hc⟩

/-- A constant quadrilateral is fixed by the simultaneous step -/
theorem simStep_constQuad (p : Pt) :
    simStep (constQuad p) = constQuad p := by
  apply quad_ext <;> simp only [simStep, constQuad] <;>
    exact midPt_self p

/-- A constant quadrilateral is fixed by the sequential sweep as
well. -/
theorem seqStep_constQuad (p : Pt) :
    seqStep (constQuad p) = constQuad p := by
  apply quad_ext <;> simp only [seqStep, constQuad] <;>
    rw [midPt_self] <;> exact midPt_self p

/-- MAIN: fixed points of both steps are exactly constant quads. -/
theorem fixed_points_iff (q : Quad) :
    (simStep q = q ↔ q.a = q.b ∧ q.b = q.c ∧ q.c = q.d)
      ∧ (seqStep q = q
        ↔ q.a = q.b ∧ q.b = q.c ∧ q.c = q.d) := by
  constructor
  · constructor
    · intro h
      exact eq_of_simStep_fixed h
    · intro h
      obtain ⟨hab, hbc, hcd⟩ := h
      have had : q.a = q.d := by rw [hab, hbc, hcd]
      apply quad_ext <;> simp only [simStep]
      · rw [← hab]
        exact midPt_self q.a
      · rw [← hbc]
        exact midPt_self q.b
      · rw [← hcd]
        exact midPt_self q.c
      · rw [had]
        exact midPt_self q.d
  · constructor
    · intro h
      exact eq_of_seqStep_fixed h
    · intro h
      obtain ⟨hab, hbc, hcd⟩ := h
      have had : q.a = q.d := by rw [hab, hbc, hcd]
      apply quad_ext <;> simp only [seqStep]
      · rw [← hab]
        exact midPt_self q.a
      · rw [← hbc]
        exact midPt_self q.b
      · rw [← hcd]
        exact midPt_self q.c
      · rw [← hab, midPt_self, had]
        exact midPt_self q.d

/-- Once constant, always constant -/
theorem iterSim_constQuad (p : Pt) (n : Nat) :
    iterSim n (constQuad p) = constQuad p := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterSim_succ, ih, simStep_constQuad]

/-- The sequential evolution of a constant quadrilateral is constant
at every step. -/
theorem iterSeq_constQuad (p : Pt) (n : Nat) :
    iterSeq n (constQuad p) = constQuad p := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterSeq_succ, ih, seqStep_constQuad]

/-! ## Triangle and segment evolution -/

/-- The triangle step fixes the triangle centroid. -/
theorem triCentroid_triStep (t : Tri) :
    triCentroid (triStep t) = triCentroid t := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
  apply pt_ext <;>
    simp only [triStep, triCentroid, midPt] <;> grind

/-- The triangle step quarters signed area exactly. -/
theorem triArea_triStep (t : Tri) :
    4 * triArea (triStep t) = triArea t := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
  simp only [triStep, triArea, crossPt, midPt]
  grind

/-- The triangle step quarters variance exactly, with no slack -/
theorem triVariance_triStep (t : Tri) :
    4 * triVariance (triStep t) = triVariance t := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
  simp only [triStep, triVariance, triCentroid, subPt,
    normSq, midPt]
  grind

/-- Triangle displacement flips and halves -/
theorem triStep_displacement_a (t : Tri) :
    subPt (triStep t).a (triCentroid t)
      = scalePt (-1 / 2)
          (subPt t.c (triCentroid t)) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
  apply pt_ext <;>
    simp only [triStep, triCentroid, subPt, scalePt,
      midPt] <;> grind

/-- MAIN: triangle step exact package: centroid, area, variance, flip. -/
theorem triangle_midpoint_exact (t : Tri) :
    triCentroid (triStep t) = triCentroid t
      ∧ 4 * triArea (triStep t) = triArea t
      ∧ 4 * triVariance (triStep t) = triVariance t
      ∧ subPt (triStep t).a (triCentroid t)
          = scalePt (-1 / 2)
              (subPt t.c (triCentroid t)) :=
  ⟨triCentroid_triStep t, triArea_triStep t,
    triVariance_triStep t, triStep_displacement_a t⟩

/-- Triangle centroid is invariant at every step count. -/
theorem triCentroid_iterTri (t : Tri) (n : Nat) :
    triCentroid (iterTri n t) = triCentroid t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterTri_succ, triCentroid_triStep, ih]

/-- Triangle area at step `n`, in multiplicative form. -/
theorem triArea_iterTri (t : Tri) (n : Nat) :
    pow4 n * triArea (iterTri n t) = triArea t := by
  induction n with
  | zero =>
    simp only [pow4, iterTri]
    grind
  | succ k ih =>
    rw [iterTri_succ]
    have hstep := triArea_triStep (iterTri k t)
    simp only [pow4]
    grind

/-- Triangle variance at step `n`, in multiplicative form -/
theorem triVariance_iterTri (t : Tri) (n : Nat) :
    pow4 n * triVariance (iterTri n t)
      = triVariance t := by
  induction n with
  | zero =>
    simp only [pow4, iterTri]
    grind
  | succ k ih =>
    rw [iterTri_succ]
    have hstep := triVariance_triStep (iterTri k t)
    simp only [pow4]
    grind

/-- The segment step collapses both endpoints to the common
midpoint. -/
theorem segStep_collapse (s : Seg) :
    segStep s = ⟨midPt s.a s.b, midPt s.a s.b⟩ := by
  apply seg_ext
  · rfl
  · simp only [segStep]
    exact midPt_comm s.b s.a

/-- The segment step is idempotent -/
theorem segStep_idem (s : Seg) :
    segStep (segStep s) = segStep s := by
  apply seg_ext <;> simp only [segStep] <;>
    rw [midPt_comm s.b s.a, midPt_comm s.a s.b] <;>
    exact midPt_self _

/-- MAIN: segment collapse attained in one step and persistent. -/
theorem segment_collapse (s : Seg) :
    segStep s = ⟨midPt s.a s.b, midPt s.a s.b⟩
      ∧ segStep (segStep s) = segStep s
      ∧ ∀ n : Nat, iterSeg (n + 1) s = segStep s := by
  refine ⟨segStep_collapse s, segStep_idem s, ?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : k + 1 + 1 = (k + 1) + 1 := rfl
    rw [h1, iterSeg_succ, ih, segStep_idem]

end

end LeanPool.MidpointSpiralCompanion
