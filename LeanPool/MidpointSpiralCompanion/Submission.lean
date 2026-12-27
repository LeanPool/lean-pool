/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.MidpointSpiralCompanion.Basic
public import LeanPool.MidpointSpiralCompanion.Evolution
public import LeanPool.MidpointSpiralCompanion.Contraction
public import LeanPool.MidpointSpiralCompanion.Attainment
public import LeanPool.MidpointSpiralCompanion.Falsification

/-!
Companion to Fierthraix's original proposal (LeanPool
issue #1556; Fierthraix/midpoint-spirals), credited as
original proposer; its contact-law theorems are not
claimed here.  Authors of this companion: Joe Bolle and
Kai, Apache-2.0.  This file states the companion's
fifteen main results.
-/

challenge_pair

open LeanPool.MidpointSpiralCompanion


theorem centroid_iterSim_challenge :
    ∀ (q : Quad) (n : Nat), centroid (iterSim n q) = centroid q
    := centroid_iterSim

theorem area_iterSim_challenge :
    ∀ (q : Quad) (n : Nat), pow2 n * signedArea (iterSim n q) =
      signedArea q ∧ (0 < signedArea q → 0 < signedArea (iterSim n q)) ∧
      (signedArea q < 0 → signedArea (iterSim n q) < 0) ∧ (signedArea q
      = 0 → signedArea (iterSim n q) = 0)
    := area_iterSim

theorem variance_sim_slack_challenge :
    ∀ (q : Quad), 8 * variance (simStep q) = 4 * variance q - normSq
      (altPt q) ∧ variance (simStep q) ≤ variance q / 2
    := variance_sim_slack

theorem edgeEnergy_sim_diag_challenge :
    ∀ (q : Quad), 2 * edgeEnergy (simStep q) = diagSq q ∧ edgeEnergy q +
      diagSq q = 4 * variance q ∧ edgeEnergy (simStep q) ≤ edgeEnergy q
      / 2 ∧ diagSq q ≤ edgeEnergy q
    := edgeEnergy_sim_diag

theorem diameter_iterSim_bound_challenge :
    ∀ (q : Quad) (n : Nat), pow2 n * diamSq (iterSim n q) ≤ 2 * variance
      q ∧ diamSq (simStep q) ≤ diamSq q
    := diameter_iterSim_bound

theorem centroid_seq_drift_challenge :
    ∀ (q : Quad), centroid (seqStep q) = addPt (centroid q) (scalePt (1
      / 16) (subPt q.b q.a)) ∧ normSq (subPt (centroid (seqStep q))
      (centroid q)) = distSq q.b q.a / 256
    := centroid_seq_drift

theorem variance_seq_slack_challenge :
    ∀ (q : Quad), 64 * variance (seqStep q) = 32 * variance q - (5 *
      distSq q.a q.b + 6 * distSq q.c q.d + 8 * normSq (addPt (subPt q.a
      q.b) (scalePt (1 / 2) (subPt q.c q.d)))) ∧ variance (seqStep q) ≤
      variance q / 2
    := variance_seq_slack

theorem area_seq_signflip_challenge :
    ∀ (q : Quad), 16 * signedArea (seqStep q) = 8 * signedArea q - 2 *
      crossPt q.a q.b + crossPt (subPt q.a q.b) (addPt q.c q.d) ∧
      signedArea flipQuad = 2 ∧ signedArea (seqStep flipQuad) = -1 ∧
      signedArea (simStep flipQuad) = 1
    := area_seq_signflip

theorem fixed_points_iff_challenge :
    ∀ (q : Quad), (simStep q = q ↔ q.a = q.b ∧ q.b = q.c ∧ q.c = q.d) ∧
      (seqStep q = q ↔ q.a = q.b ∧ q.b = q.c ∧ q.c = q.d)
    := fixed_points_iff

theorem attainment_parallelogram_square_challenge :
    ∀ (q : Quad) (_h : altPt q = (0, 0)), variance (simStep q) =
      variance q / 2 ∧ edgeEnergy (simStep q) = edgeEnergy q / 2 ∧
      variance (simStep squareQuad) = 4 ∧ edgeEnergy (simStep
      squareQuad) = 8 ∧ signedArea (simStep squareQuad) = 2 ∧ diamSq
      (simStep squareQuad) = 4
    := attainment_parallelogram_square

theorem triangle_midpoint_exact_challenge :
    ∀ (t : Tri), triCentroid (triStep t) = triCentroid t ∧ 4 * triArea
      (triStep t) = triArea t ∧ 4 * triVariance (triStep t) =
      triVariance t ∧ subPt (triStep t).a (triCentroid t) = scalePt (-1
      / 2) (subPt t.c (triCentroid t))
    := triangle_midpoint_exact

theorem segment_collapse_challenge :
    ∀ (s : Seg), segStep s = ⟨midPt s.a s.b, midPt s.a s.b⟩ ∧ segStep
      (segStep s) = segStep s ∧ ∀ n : Nat, iterSeg (n + 1) s = segStep s
    := segment_collapse

theorem no_escape_centroid_ball_challenge :
    ∀ (q : Quad) (n : Nat), pow2 n * normSq (subPt (iterSim n q).a
      (centroid q)) ≤ variance q ∧ pow2 n * normSq (subPt (iterSim n
      q).b (centroid q)) ≤ variance q ∧ pow2 n * normSq (subPt (iterSim
      n q).c (centroid q)) ≤ variance q ∧ pow2 n * normSq (subPt
      (iterSim n q).d (centroid q)) ≤ variance q ∧ ∀ p : Pt, variance q
      < pow2 n * normSq (subPt p (centroid q)) → p ≠ (iterSim n q).a ∧ p
      ≠ (iterSim n q).b ∧ p ≠ (iterSim n q).c ∧ p ≠ (iterSim n q).d
    := no_escape_centroid_ball

theorem nonidentifiability_order_challenge :
    slantQuad ≠ shiftedSquareQuad ∧ centroid slantQuad = centroid
      shiftedSquareQuad ∧ (∀ n : Nat, centroid (iterSim n slantQuad) =
      centroid (iterSim n shiftedSquareQuad) ∧ signedArea (iterSim n
      slantQuad) = signedArea (iterSim n shiftedSquareQuad)) ∧ centroid
      (seqStep squareQuad) ≠ centroid (simStep squareQuad) ∧ seqStep
      squareQuad ≠ simStep squareQuad
    := nonidentifiability_order

theorem capstone_midpoint_spiral_companion_challenge :
    (∀ (q : Quad) (n : Nat), centroid (iterSim n q) = centroid q) ∧ (∀
      (q : Quad) (n : Nat), pow2 n * signedArea (iterSim n q) =
      signedArea q ∧ (0 < signedArea q → 0 < signedArea (iterSim n q)) ∧
      (signedArea q < 0 → signedArea (iterSim n q) < 0) ∧ (signedArea q
      = 0 → signedArea (iterSim n q) = 0)) ∧ (∀ (q : Quad), 8 * variance
      (simStep q) = 4 * variance q - normSq (altPt q) ∧ variance
      (simStep q) ≤ variance q / 2) ∧ (∀ (q : Quad), 2 * edgeEnergy
      (simStep q) = diagSq q ∧ edgeEnergy q + diagSq q = 4 * variance q
      ∧ edgeEnergy (simStep q) ≤ edgeEnergy q / 2 ∧ diagSq q ≤
      edgeEnergy q) ∧ (∀ (q : Quad) (n : Nat), pow2 n * diamSq (iterSim
      n q) ≤ 2 * variance q ∧ diamSq (simStep q) ≤ diamSq q) ∧ (∀ (q :
      Quad), centroid (seqStep q) = addPt (centroid q) (scalePt (1 / 16)
      (subPt q.b q.a)) ∧ normSq (subPt (centroid (seqStep q)) (centroid
      q)) = distSq q.b q.a / 256) ∧ (∀ (q : Quad), 64 * variance
      (seqStep q) = 32 * variance q - (5 * distSq q.a q.b + 6 * distSq
      q.c q.d + 8 * normSq (addPt (subPt q.a q.b) (scalePt (1 / 2)
      (subPt q.c q.d)))) ∧ variance (seqStep q) ≤ variance q / 2) ∧ (∀
      (q : Quad), 16 * signedArea (seqStep q) = 8 * signedArea q - 2 *
      crossPt q.a q.b + crossPt (subPt q.a q.b) (addPt q.c q.d) ∧
      signedArea flipQuad = 2 ∧ signedArea (seqStep flipQuad) = -1 ∧
      signedArea (simStep flipQuad) = 1) ∧ (∀ (q : Quad), (simStep q = q
      ↔ q.a = q.b ∧ q.b = q.c ∧ q.c = q.d) ∧ (seqStep q = q ↔ q.a = q.b
      ∧ q.b = q.c ∧ q.c = q.d)) ∧ (∀ (q : Quad) (_h : altPt q = (0, 0)),
      variance (simStep q) = variance q / 2 ∧ edgeEnergy (simStep q) =
      edgeEnergy q / 2 ∧ variance (simStep squareQuad) = 4 ∧ edgeEnergy
      (simStep squareQuad) = 8 ∧ signedArea (simStep squareQuad) = 2 ∧
      diamSq (simStep squareQuad) = 4) ∧ (∀ (t : Tri), triCentroid
      (triStep t) = triCentroid t ∧ 4 * triArea (triStep t) = triArea t
      ∧ 4 * triVariance (triStep t) = triVariance t ∧ subPt (triStep
      t).a (triCentroid t) = scalePt (-1 / 2) (subPt t.c (triCentroid
      t))) ∧ (∀ (s : Seg), segStep s = ⟨midPt s.a s.b, midPt s.a s.b⟩ ∧
      segStep (segStep s) = segStep s ∧ ∀ n : Nat, iterSeg (n + 1) s =
      segStep s) ∧ (∀ (q : Quad) (n : Nat), pow2 n * normSq (subPt
      (iterSim n q).a (centroid q)) ≤ variance q ∧ pow2 n * normSq
      (subPt (iterSim n q).b (centroid q)) ≤ variance q ∧ pow2 n *
      normSq (subPt (iterSim n q).c (centroid q)) ≤ variance q ∧ pow2 n
      * normSq (subPt (iterSim n q).d (centroid q)) ≤ variance q ∧ ∀ p :
      Pt, variance q < pow2 n * normSq (subPt p (centroid q)) → p ≠
      (iterSim n q).a ∧ p ≠ (iterSim n q).b ∧ p ≠ (iterSim n q).c ∧ p ≠
      (iterSim n q).d) ∧ (slantQuad ≠ shiftedSquareQuad ∧ centroid
      slantQuad = centroid shiftedSquareQuad ∧ (∀ n : Nat, centroid
      (iterSim n slantQuad) = centroid (iterSim n shiftedSquareQuad) ∧
      signedArea (iterSim n slantQuad) = signedArea (iterSim n
      shiftedSquareQuad)) ∧ centroid (seqStep squareQuad) ≠ centroid
      (simStep squareQuad) ∧ seqStep squareQuad ≠ simStep squareQuad)
    := capstone_midpoint_spiral_companion
