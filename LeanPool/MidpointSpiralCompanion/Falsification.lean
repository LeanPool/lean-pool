/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MidpointSpiralCompanion.Attainment

/-!
# Falsification: what the evolution cannot do

Companion to Fierthraix's original proposal (LeanPool
issue #1556; Fierthraix/midpoint-spirals), credited as
original proposer; nothing copied, its theorems not
reproved or claimed.  Joe Bolle and Kai, Apache-2.0.
No escape from the centroid ball; centroid cannot move
simultaneously; area sign flips only sequentially, by
example; no diameter factor below `100 / 101`;
centroid-plus-area observations do not identify the
start.  Capstone collects the fifteen mains.
-/

namespace LeanPool.MidpointSpiralCompanion

public section

/-- Cancellation helper -/
theorem eq_of_pow2_mul_eq {n : Nat} {x y : Rat}
    (h : pow2 n * x = pow2 n * y) : x = y := by
  have hp := pow2_pos n
  by_cases hxy : x = y
  · exact hxy
  · by_cases hsign : 0 < x - y
    · have hprod := Rat.mul_pos hp hsign
      grind
    · have hneg : x - y < 0 := by grind
      have hprod := Rat.mul_pos hp
        (show (0 : Rat) < -(x - y) by grind)
      grind

/-- Sequential area correction, with a sign flip on the self-crossing seed. -/
theorem area_seq_signflip (q : Quad) :
    16 * signedArea (seqStep q)
        = 8 * signedArea q - 2 * crossPt q.a q.b
          + crossPt (subPt q.a q.b) (addPt q.c q.d)
      ∧ signedArea flipQuad = 2
      ∧ signedArea (seqStep flipQuad) = -1
      ∧ signedArea (simStep flipQuad) = 1 := by
  refine ⟨signedArea_seqStep q, ?_, ?_, ?_⟩ <;>
    simp only [seqStep, simStep, flipQuad, signedArea,
      crossPt, midPt] <;> grind

/-- Vertex bound helper -/
theorem vertex_ball_of_le {q : Quad} {n : Nat} {p : Pt}
    (h : normSq (subPt p (centroid (iterSim n q)))
      ≤ variance (iterSim n q)) :
    pow2 n * normSq (subPt p (centroid q))
      ≤ variance q := by
  rw [centroid_iterSim] at h
  have hvar := variance_iterSim_bound q n
  have hp := pow2_pos n
  have hmul : pow2 n * normSq (subPt p (centroid q))
      ≤ pow2 n * variance (iterSim n q) :=
    Rat.mul_le_mul_of_nonneg_left h (by grind)
  grind

/-- MAIN: no vertex escapes the shrinking centroid ball. -/
theorem no_escape_centroid_ball (q : Quad) (n : Nat) :
    pow2 n * normSq (subPt (iterSim n q).a (centroid q))
        ≤ variance q
      ∧ pow2 n
          * normSq (subPt (iterSim n q).b (centroid q))
        ≤ variance q
      ∧ pow2 n
          * normSq (subPt (iterSim n q).c (centroid q))
        ≤ variance q
      ∧ pow2 n
          * normSq (subPt (iterSim n q).d (centroid q))
        ≤ variance q
      ∧ ∀ p : Pt, variance q
            < pow2 n * normSq (subPt p (centroid q))
          → p ≠ (iterSim n q).a ∧ p ≠ (iterSim n q).b
            ∧ p ≠ (iterSim n q).c
            ∧ p ≠ (iterSim n q).d := by
  have ha := vertex_ball_of_le
    (normSq_a_centroid_le (iterSim n q))
  have hb := vertex_ball_of_le
    (normSq_b_centroid_le (iterSim n q))
  have hc := vertex_ball_of_le
    (normSq_c_centroid_le (iterSim n q))
  have hd := vertex_ball_of_le
    (normSq_d_centroid_le (iterSim n q))
  refine ⟨ha, hb, hc, hd, ?_⟩
  intro p hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hpeq <;>
    rw [hpeq] at hp <;> grind

/-- MAIN: non-identifiability of centroid-plus-area; order matters. -/
theorem nonidentifiability_order :
    slantQuad ≠ shiftedSquareQuad
      ∧ centroid slantQuad = centroid shiftedSquareQuad
      ∧ (∀ n : Nat,
          centroid (iterSim n slantQuad)
            = centroid (iterSim n shiftedSquareQuad)
          ∧ signedArea (iterSim n slantQuad)
            = signedArea (iterSim n shiftedSquareQuad))
      ∧ centroid (seqStep squareQuad)
          ≠ centroid (simStep squareQuad)
      ∧ seqStep squareQuad ≠ simStep squareQuad := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have ha := congrArg Quad.a h
    simp only [slantQuad, shiftedSquareQuad] at ha
    have h1 := congrArg Prod.fst ha
    grind
  · rw [centroid_slantQuad, centroid_shiftedSquareQuad]
  · intro n
    constructor
    · rw [centroid_iterSim, centroid_iterSim,
        centroid_slantQuad, centroid_shiftedSquareQuad]
    · apply eq_of_pow2_mul_eq (n := n)
      rw [(area_iterSim slantQuad n).1,
        (area_iterSim shiftedSquareQuad n).1,
        signedArea_slantQuad, signedArea_shiftedSquareQuad]
  · rw [centroid_seqStep_squareQuad, centroid_simStep,
      centroid_squareQuad]
    intro h
    have h1 := congrArg Prod.fst h
    grind
  · rw [seqStep_squareQuad, simStep_squareQuad]
    intro h
    have hd := congrArg Quad.d h
    have h1 := congrArg Prod.fst hd
    grind

/-- No one-step squared-diameter factor of one half -/
theorem diameter_half_factor_false :
    ¬ diamSq (simStep rectQuad) ≤ diamSq rectQuad / 2 := by
  rw [diamSq_simStep_rectQuad, diamSq_rectQuad]
  grind

/-- No one-step factor below `100 / 101` either, in multiplicative
form. -/
theorem diameter_factor_bound_false {f : Rat}
    (hf : f < 100 / 101) :
    ¬ diamSq (simStep rectQuad)
        ≤ f * diamSq rectQuad := by
  rw [diamSq_simStep_rectQuad, diamSq_rectQuad]
  intro h
  grind

/-- Variance equality fails off parallelograms -/
theorem variance_strict_flipQuad :
    variance (simStep flipQuad) < variance flipQuad / 2 := by
  have hkey := (variance_sim_slack flipQuad).1
  have halt : normSq (altPt flipQuad) = 49 := by
    unfold altPt flipQuad normSq
    grind
  grind

/-- The centroid cannot move -/
theorem centroid_cannot_move {q r : Quad}
    (h : centroid r ≠ centroid q) (n : Nat) :
    r ≠ iterSim n q := by
  intro hr
  apply h
  rw [hr, centroid_iterSim]

/-- Signed area cannot flip under the simultaneous step, explicitly
on the flip quadrilateral. -/
theorem area_sign_sim_flipQuad :
    0 < signedArea flipQuad
      ∧ 0 < signedArea (simStep flipQuad)
      ∧ signedArea (seqStep flipQuad) < 0 := by
  have h := area_seq_signflip flipQuad
  grind

/-- The square is not at rest -/
theorem simStep_squareQuad_ne :
    simStep squareQuad ≠ squareQuad := by
  intro h
  have heq := eq_of_simStep_fixed h
  have h1 := congrArg Prod.fst heq.1
  simp only [squareQuad] at h1
  grind

/-- Sequential drift on the square is nonzero -/
theorem centroid_seq_squareQuad_ne :
    centroid (seqStep squareQuad) ≠ centroid squareQuad := by
  rw [centroid_seqStep_squareQuad, centroid_squareQuad]
  intro h
  have h1 := congrArg Prod.fst h
  grind

/-- Variance is translation invariant, so variance observations do
not identify position. -/
theorem variance_translate (t : Pt) (q : Quad) :
    variance (translateQuad t q) = variance q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  obtain ⟨tx, ty⟩ := t
  simp only [variance, translateQuad, centroid, addPt,
    subPt, normSq]
  grind

/-- MAIN: capstone collecting the fourteen preceding main
results: centroid and area evolution, variance and energy
slack, diameter bound, sequential drift and sign flip,
fixed points, attainment, triangle and segment exactness,
no escape, and non-identifiability. -/
theorem capstone_midpoint_spiral_companion :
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
      (simStep squareQuad) ∧ seqStep squareQuad ≠ simStep squareQuad) :=
  ⟨centroid_iterSim, area_iterSim, variance_sim_slack, edgeEnergy_sim_diag, diameter_iterSim_bound, centroid_seq_drift, variance_seq_slack, area_seq_signflip, fixed_points_iff, attainment_parallelogram_square, triangle_midpoint_exact, segment_collapse, no_escape_centroid_ball, nonidentifiability_order⟩

end

end LeanPool.MidpointSpiralCompanion
