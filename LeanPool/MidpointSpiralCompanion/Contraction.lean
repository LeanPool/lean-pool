/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MidpointSpiralCompanion.Evolution

/-!
# Contraction: exact factors, slack, geometric bounds

Companion to Fierthraix's original proposal (LeanPool
issue #1556; Fierthraix/midpoint-spirals), credited as
original proposer; nothing copied, its theorems not
reproved or claimed.  Joe Bolle and Kai, Apache-2.0.
Only proved factors claimed: variance and squared edge
energy at least halve per step of either evolution, with
exact slack; area halves simultaneously, quarters for
triangles; squared diameter bounded geometrically through
variance.  No perimeter factor (needs roots).
-/

namespace LeanPool.MidpointSpiralCompanion

public section

/-- MAIN: simultaneous variance contraction with exact slack. -/
theorem variance_sim_slack (q : Quad) :
    8 * variance (simStep q)
        = 4 * variance q - normSq (altPt q)
      ∧ variance (simStep q) ≤ variance q / 2 := by
  have key : 8 * variance (simStep q)
      = 4 * variance q - normSq (altPt q) := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    simp only [simStep, variance, centroid, subPt, normSq,
      midPt, altPt]
    grind
  refine ⟨key, ?_⟩
  have h := normSq_nonneg (altPt q)
  grind

/-- Simultaneous variance at least halves, corollary form used in
the induction. -/
theorem variance_simStep_le (q : Quad) :
    variance (simStep q) ≤ variance q / 2 :=
  (variance_sim_slack q).2

/-- MAIN: edge energy is half diagonal sum; energy at least halves. -/
theorem edgeEnergy_sim_diag (q : Quad) :
    2 * edgeEnergy (simStep q) = diagSq q
      ∧ edgeEnergy q + diagSq q = 4 * variance q
      ∧ edgeEnergy (simStep q) ≤ edgeEnergy q / 2
      ∧ diagSq q ≤ edgeEnergy q := by
  have h1 : 2 * edgeEnergy (simStep q) = diagSq q := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    simp only [simStep, edgeEnergy, diagSq, distSq, subPt,
      normSq, midPt]
    grind
  have h2 : edgeEnergy q + diagSq q = 4 * variance q := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    simp only [edgeEnergy, diagSq, variance, centroid,
      distSq, subPt, normSq]
    grind
  have h3 : edgeEnergy q - diagSq q
      = normSq (altPt q) := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    simp only [edgeEnergy, diagSq, altPt, distSq, subPt,
      normSq]
    grind
  have hnn := normSq_nonneg (altPt q)
  exact ⟨h1, h2, by grind, by grind⟩

/-- Simultaneous edge energy at least halves. -/
theorem edgeEnergy_simStep_le (q : Quad) :
    edgeEnergy (simStep q) ≤ edgeEnergy q / 2 :=
  (edgeEnergy_sim_diag q).2.2.1

/-- MAIN: sequential variance contraction with exact slack. -/
theorem variance_seq_slack (q : Quad) :
    64 * variance (seqStep q)
        = 32 * variance q
          - (5 * distSq q.a q.b + 6 * distSq q.c q.d
            + 8 * normSq (addPt (subPt q.a q.b)
                (scalePt (1 / 2) (subPt q.c q.d))))
      ∧ variance (seqStep q) ≤ variance q / 2 := by
  have key : 64 * variance (seqStep q)
      = 32 * variance q
        - (5 * distSq q.a q.b + 6 * distSq q.c q.d
          + 8 * normSq (addPt (subPt q.a q.b)
              (scalePt (1 / 2) (subPt q.c q.d)))) := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    simp only [seqStep, variance, centroid, subPt, addPt,
      scalePt, distSq, normSq, midPt]
    grind
  refine ⟨key, ?_⟩
  have h1 := distSq_nonneg q.a q.b
  have h2 := distSq_nonneg q.c q.d
  have h3 := normSq_nonneg (addPt (subPt q.a q.b)
    (scalePt (1 / 2) (subPt q.c q.d)))
  grind

/-- Sequential variance at least halves. -/
theorem variance_seqStep_le (q : Quad) :
    variance (seqStep q) ≤ variance q / 2 :=
  (variance_seq_slack q).2

/-- Sequential edge energy contraction with exact slack -/
theorem edgeEnergy_seq_slack (q : Quad) :
    8 * edgeEnergy (seqStep q)
        = 4 * edgeEnergy q
          - (2 * distSq q.a q.b
            + 3 * normSq (addPt (subPt q.a q.b)
                (subPt q.c q.d))
            + distSq q.c q.d)
      ∧ edgeEnergy (seqStep q) ≤ edgeEnergy q / 2 := by
  have key : 8 * edgeEnergy (seqStep q)
      = 4 * edgeEnergy q
        - (2 * distSq q.a q.b
          + 3 * normSq (addPt (subPt q.a q.b)
              (subPt q.c q.d))
          + distSq q.c q.d) := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
    simp only [seqStep, edgeEnergy, subPt, addPt, distSq,
      normSq, midPt]
    grind
  refine ⟨key, ?_⟩
  have h1 := distSq_nonneg q.a q.b
  have h2 := distSq_nonneg q.c q.d
  have h3 := normSq_nonneg (addPt (subPt q.a q.b)
    (subPt q.c q.d))
  grind

/-- Sequential edge energy at least halves. -/
theorem edgeEnergy_seqStep_le (q : Quad) :
    edgeEnergy (seqStep q) ≤ edgeEnergy q / 2 :=
  (edgeEnergy_seq_slack q).2

/-! ## Geometric bounds by induction on steps -/

/-- Variance bound at simultaneous step `n` -/
theorem variance_iterSim_bound (q : Quad) (n : Nat) :
    pow2 n * variance (iterSim n q) ≤ variance q := by
  induction n with
  | zero =>
    simp only [pow2, iterSim]
    grind
  | succ k ih =>
    rw [iterSim_succ]
    have hstep := variance_simStep_le (iterSim k q)
    have hp := pow2_pos k
    simp only [pow2]
    have hmul : pow2 k * variance (simStep (iterSim k q))
        ≤ pow2 k * (variance (iterSim k q) / 2) :=
      Rat.mul_le_mul_of_nonneg_left hstep (by grind)
    grind

/-- Edge energy bound at simultaneous step `n`. -/
theorem edgeEnergy_iterSim_bound (q : Quad) (n : Nat) :
    pow2 n * edgeEnergy (iterSim n q) ≤ edgeEnergy q := by
  induction n with
  | zero =>
    simp only [pow2, iterSim]
    grind
  | succ k ih =>
    rw [iterSim_succ]
    have hstep := edgeEnergy_simStep_le (iterSim k q)
    have hp := pow2_pos k
    simp only [pow2]
    have hmul : pow2 k * edgeEnergy (simStep (iterSim k q))
        ≤ pow2 k * (edgeEnergy (iterSim k q) / 2) :=
      Rat.mul_le_mul_of_nonneg_left hstep (by grind)
    grind

/-- Variance bound at sequential step `n` -/
theorem variance_iterSeq_bound (q : Quad) (n : Nat) :
    pow2 n * variance (iterSeq n q) ≤ variance q := by
  induction n with
  | zero =>
    simp only [pow2, iterSeq]
    grind
  | succ k ih =>
    rw [iterSeq_succ]
    have hstep := variance_seqStep_le (iterSeq k q)
    have hp := pow2_pos k
    simp only [pow2]
    have hmul : pow2 k * variance (seqStep (iterSeq k q))
        ≤ pow2 k * (variance (iterSeq k q) / 2) :=
      Rat.mul_le_mul_of_nonneg_left hstep (by grind)
    grind

/-- Edge energy bound at sequential step `n`. -/
theorem edgeEnergy_iterSeq_bound (q : Quad) (n : Nat) :
    pow2 n * edgeEnergy (iterSeq n q) ≤ edgeEnergy q := by
  induction n with
  | zero =>
    simp only [pow2, iterSeq]
    grind
  | succ k ih =>
    rw [iterSeq_succ]
    have hstep := edgeEnergy_seqStep_le (iterSeq k q)
    have hp := pow2_pos k
    simp only [pow2]
    have hmul : pow2 k * edgeEnergy (seqStep (iterSeq k q))
        ≤ pow2 k * (edgeEnergy (iterSeq k q) / 2) :=
      Rat.mul_le_mul_of_nonneg_left hstep (by grind)
    grind

/-- Sequential centroid drift at step `n` is geometrically small -/
theorem centroid_drift_iterSeq_bound (q : Quad) (n : Nat) :
    256 * pow2 n
        * normSq (subPt (centroid (iterSeq (n + 1) q))
            (centroid (iterSeq n q)))
      ≤ edgeEnergy q := by
  rw [iterSeq_succ]
  have hdrift := (centroid_seq_drift (iterSeq n q)).2
  have hterm : distSq (iterSeq n q).b (iterSeq n q).a
      ≤ edgeEnergy (iterSeq n q) := by
    unfold edgeEnergy
    have h1 := distSq_nonneg (iterSeq n q).c
      (iterSeq n q).b
    have h2 := distSq_nonneg (iterSeq n q).d
      (iterSeq n q).c
    have h3 := distSq_nonneg (iterSeq n q).a
      (iterSeq n q).d
    grind
  have hbound := edgeEnergy_iterSeq_bound q n
  have hp := pow2_pos n
  have hmul : pow2 n * distSq (iterSeq n q).b
        (iterSeq n q).a
      ≤ pow2 n * edgeEnergy (iterSeq n q) :=
    Rat.mul_le_mul_of_nonneg_left hterm (by grind)
  have heq : 256 * pow2 n
        * normSq (subPt (centroid (seqStep (iterSeq n q)))
            (centroid (iterSeq n q)))
      = pow2 n * distSq (iterSeq n q).b
          (iterSeq n q).a := by
    rw [hdrift]
    grind
  rw [heq]
  grind

/-- Positive variance strictly contracts under the simultaneous
step. -/
theorem variance_simStep_lt {q : Quad}
    (h : 0 < variance q) :
    variance (simStep q) < variance q := by
  have hle := variance_simStep_le q
  grind

/-- Positive variance strictly contracts under the sequential sweep. -/
theorem variance_seqStep_lt {q : Quad}
    (h : 0 < variance q) :
    variance (seqStep q) < variance q := by
  have hle := variance_seqStep_le q
  grind

/-- Absolute signed area at simultaneous step `n`, in multiplicative
form. -/
theorem absArea_iterSim (q : Quad) (n : Nat) :
    pow2 n * absRat (signedArea (iterSim n q))
      = absRat (signedArea q) := by
  have h := (area_iterSim q n).1
  by_cases hsign : 0 ≤ signedArea q
  · have hpos := (area_iterSim q n).2.1
    rw [absRat_of_nonneg hsign]
    by_cases hz : signedArea q = 0
    · have hzero := (area_iterSim q n).2.2.2 hz
      rw [absRat_of_nonneg (by grind : (0 : Rat)
        ≤ signedArea (iterSim n q)), hzero]
      grind
    · have hgt : 0 < signedArea (iterSim n q) :=
        hpos (by grind)
      rw [absRat_of_nonneg (by grind : (0 : Rat)
        ≤ signedArea (iterSim n q))]
      exact h
  · have hneg : signedArea q < 0 := by grind
    have hlt := (area_iterSim q n).2.2.1 hneg
    rw [absRat_of_nonpos (by grind : signedArea q ≤ 0),
      absRat_of_nonpos (by grind :
        signedArea (iterSim n q) ≤ 0)]
    grind

/-! ## Diameter control -/

/-- Squared distance between midpoints is at most the larger squared
distance of the endpoint pairs. -/
theorem distSq_midPt_le (p q r s : Pt) :
    distSq (midPt p q) (midPt r s)
      ≤ max (distSq p r) (distSq q s) := by
  obtain ⟨x1, y1⟩ := p
  obtain ⟨x2, y2⟩ := q
  obtain ⟨x3, y3⟩ := r
  obtain ⟨x4, y4⟩ := s
  simp only [distSq, midPt, subPt, normSq]
  have h1 := sq_nonneg ((x1 - x3) - (x2 - x4))
  have h2 := sq_nonneg ((y1 - y3) - (y2 - y4))
  grind

/-- The simultaneous step does not increase squared diameter. -/
theorem diamSq_simStep_le (q : Quad) :
    diamSq (simStep q) ≤ diamSq q := by
  apply diamSq_le_of_pairs <;> simp only [simStep]
  · have h := distSq_midPt_le q.a q.b q.b q.c
    have h1 := distSq_ab_le_diamSq q
    have h2 := distSq_bc_le_diamSq q
    grind
  · have h := distSq_midPt_le q.a q.b q.c q.d
    have h1 := distSq_ac_le_diamSq q
    have h2 := distSq_bd_le_diamSq q
    grind
  · have h := distSq_midPt_le q.a q.b q.d q.a
    have h1 := distSq_ad_le_diamSq q
    have h2 := distSq_ab_le_diamSq q
    have h3 : distSq q.b q.a = distSq q.a q.b :=
      distSq_comm q.b q.a
    grind
  · have h := distSq_midPt_le q.b q.c q.c q.d
    have h1 := distSq_bc_le_diamSq q
    have h2 := distSq_cd_le_diamSq q
    grind
  · have h := distSq_midPt_le q.b q.c q.d q.a
    have h1 := distSq_bd_le_diamSq q
    have h2 := distSq_ac_le_diamSq q
    have h3 : distSq q.c q.a = distSq q.a q.c :=
      distSq_comm q.c q.a
    grind
  · have h := distSq_midPt_le q.c q.d q.d q.a
    have h1 := distSq_cd_le_diamSq q
    have h2 := distSq_ad_le_diamSq q
    have h3 : distSq q.d q.a = distSq q.a q.d :=
      distSq_comm q.d q.a
    grind

/-- Each vertex's squared distance to the centroid is at most the
variance, first vertex. -/
theorem normSq_a_centroid_le (q : Quad) :
    normSq (subPt q.a (centroid q)) ≤ variance q := by
  unfold variance
  have h1 := normSq_nonneg (subPt q.b (centroid q))
  have h2 := normSq_nonneg (subPt q.c (centroid q))
  have h3 := normSq_nonneg (subPt q.d (centroid q))
  grind

/-- Second vertex squared distance to centroid bound. -/
theorem normSq_b_centroid_le (q : Quad) :
    normSq (subPt q.b (centroid q)) ≤ variance q := by
  unfold variance
  have h1 := normSq_nonneg (subPt q.a (centroid q))
  have h2 := normSq_nonneg (subPt q.c (centroid q))
  have h3 := normSq_nonneg (subPt q.d (centroid q))
  grind

/-- Third vertex squared distance to centroid bound. -/
theorem normSq_c_centroid_le (q : Quad) :
    normSq (subPt q.c (centroid q)) ≤ variance q := by
  unfold variance
  have h1 := normSq_nonneg (subPt q.a (centroid q))
  have h2 := normSq_nonneg (subPt q.b (centroid q))
  have h3 := normSq_nonneg (subPt q.d (centroid q))
  grind

/-- Fourth vertex squared distance to centroid bound. -/
theorem normSq_d_centroid_le (q : Quad) :
    normSq (subPt q.d (centroid q)) ≤ variance q := by
  unfold variance
  have h1 := normSq_nonneg (subPt q.a (centroid q))
  have h2 := normSq_nonneg (subPt q.b (centroid q))
  have h3 := normSq_nonneg (subPt q.c (centroid q))
  grind

/-- Squared diameter is at most twice the variance -/
theorem diamSq_le_two_variance (q : Quad) :
    diamSq q ≤ 2 * variance q := by
  have key : ∀ x y : Pt,
      normSq (subPt x (centroid q))
          + normSq (subPt y (centroid q))
        ≤ variance q
      → distSq x y ≤ 2 * variance q := by
    intro x y hsum
    have hdist : distSq x y
        = normSq (subPt (subPt x (centroid q))
            (subPt y (centroid q))) := by
      obtain ⟨x1, y1⟩ := x
      obtain ⟨x2, y2⟩ := y
      obtain ⟨gx, gy⟩ := centroid q
      simp only [distSq, subPt, normSq]
      grind
    have hle := normSq_sub_le (subPt x (centroid q))
      (subPt y (centroid q))
    grind
  apply diamSq_le_of_pairs <;> apply key <;>
    unfold variance <;>
    have h1 := normSq_nonneg (subPt q.a (centroid q)) <;>
    have h2 := normSq_nonneg (subPt q.b (centroid q)) <;>
    have h3 := normSq_nonneg (subPt q.c (centroid q)) <;>
    have h4 := normSq_nonneg (subPt q.d (centroid q)) <;>
    grind

/-- MAIN: squared diameter geometrically bounded through variance. -/
theorem diameter_iterSim_bound (q : Quad) (n : Nat) :
    pow2 n * diamSq (iterSim n q) ≤ 2 * variance q
      ∧ diamSq (simStep q) ≤ diamSq q := by
  refine ⟨?_, diamSq_simStep_le q⟩
  have hdiam := diamSq_le_two_variance (iterSim n q)
  have hvar := variance_iterSim_bound q n
  have hp := pow2_pos n
  have hmul : pow2 n * diamSq (iterSim n q)
      ≤ pow2 n * (2 * variance (iterSim n q)) :=
    Rat.mul_le_mul_of_nonneg_left hdiam (by grind)
  grind

/-! ## Triangle contraction, exact factors -/

/-- Triangle squared edge energy quarters exactly. -/
theorem triEdgeEnergy_triStep (t : Tri) :
    4 * triEdgeEnergy (triStep t) = triEdgeEnergy t := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
  simp only [triStep, triEdgeEnergy, distSq, subPt, normSq,
    midPt]
  grind

/-- Triangle squared diameter quarters exactly -/
theorem triDiamSq_triStep (t : Tri) :
    4 * triDiamSq (triStep t) = triDiamSq t := by
  have h1 : distSq (triStep t).a (triStep t).b
      = distSq t.c t.a / 4 := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
    simp only [triStep, distSq, subPt, normSq, midPt]
    grind
  have h2 : distSq (triStep t).b (triStep t).c
      = distSq t.a t.b / 4 := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
    simp only [triStep, distSq, subPt, normSq, midPt]
    grind
  have h3 : distSq (triStep t).c (triStep t).a
      = distSq t.b t.c / 4 := by
    obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := t
    simp only [triStep, distSq, subPt, normSq, midPt]
    grind
  unfold triDiamSq
  grind

end

end LeanPool.MidpointSpiralCompanion
