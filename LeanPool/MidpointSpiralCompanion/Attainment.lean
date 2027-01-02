/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MidpointSpiralCompanion.Contraction

/-!
# Attainment: equality cases are reached

Companion to Fierthraix's original proposal (LeanPool
issue #1556; Fierthraix/midpoint-spirals), credited as
original proposer; nothing copied, its theorems not
reproved or claimed.  Joe Bolle and Kai, Apache-2.0.
Parallelograms attain equality in one step; from step one
every simultaneous evolution is in the equality regime;
the square's sequential spiral is computed exactly.
-/

namespace LeanPool.MidpointSpiralCompanion

public section

/-- Parallelograms attain variance equality -/
theorem variance_sim_eq_of_alt_zero {q : Quad}
    (h : altPt q = (0, 0)) :
    variance (simStep q) = variance q / 2 := by
  have hkey := (variance_sim_slack q).1
  rw [h] at hkey
  have hzero : normSq (0, 0) = 0 := by
    unfold normSq
    grind
  rw [hzero] at hkey
  grind

/-- Parallelograms attain edge-energy equality. -/
theorem edgeEnergy_sim_eq_of_alt_zero {q : Quad}
    (h : altPt q = (0, 0)) :
    edgeEnergy (simStep q) = edgeEnergy q / 2 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  simp only [altPt] at h1 h2
  simp only [simStep, edgeEnergy, distSq, subPt, normSq,
    midPt]
  grind

/-- Converse: variance equality forces parallelogram condition. -/
theorem alt_zero_of_variance_sim_eq {q : Quad}
    (h : variance (simStep q) = variance q / 2) :
    altPt q = (0, 0) := by
  have hkey := (variance_sim_slack q).1
  have hzero : normSq (altPt q) = 0 := by grind
  exact (normSq_eq_zero_iff (altPt q)).mp hzero

/-- From the first step on, variance contraction is exact -/
theorem variance_iterSim_succ_exact (q : Quad) (n : Nat) :
    pow2 n * variance (iterSim (n + 1) q)
      = variance (simStep q) := by
  induction n with
  | zero =>
    simp only [pow2, iterSim]
    grind
  | succ k ih =>
    have halt : altPt (iterSim (k + 1) q) = (0, 0) := by
      rw [iterSim_succ]
      exact altPt_simStep _
    have hhalf : variance (iterSim (k + 1 + 1) q)
        = variance (iterSim (k + 1) q) / 2 := by
      rw [iterSim_succ]
      exact variance_sim_eq_of_alt_zero halt
    simp only [pow2]
    grind

/-- From the first step on, edge-energy contraction is exact as
well. -/
theorem edgeEnergy_iterSim_succ_exact (q : Quad)
    (n : Nat) :
    pow2 n * edgeEnergy (iterSim (n + 1) q)
      = edgeEnergy (simStep q) := by
  induction n with
  | zero =>
    simp only [pow2, iterSim]
    grind
  | succ k ih =>
    have halt : altPt (iterSim (k + 1) q) = (0, 0) := by
      rw [iterSim_succ]
      exact altPt_simStep _
    have hhalf : edgeEnergy (iterSim (k + 1 + 1) q)
        = edgeEnergy (iterSim (k + 1) q) / 2 := by
      rw [iterSim_succ]
      exact edgeEnergy_sim_eq_of_alt_zero halt
    simp only [pow2]
    grind

/-- The simultaneous image of the square, explicitly. -/
theorem simStep_squareQuad :
    simStep squareQuad
      = ⟨(1, 0), (2, 1), (1, 2), (0, 1)⟩ := by
  apply quad_ext <;> apply pt_ext <;>
    simp only [simStep, squareQuad, midPt] <;> grind

/-- MAIN: parallelogram and square attainment of equality. -/
theorem attainment_parallelogram_square (q : Quad)
    (h : altPt q = (0, 0)) :
    variance (simStep q) = variance q / 2
      ∧ edgeEnergy (simStep q) = edgeEnergy q / 2
      ∧ variance (simStep squareQuad) = 4
      ∧ edgeEnergy (simStep squareQuad) = 8
      ∧ signedArea (simStep squareQuad) = 2
      ∧ diamSq (simStep squareQuad) = 4 := by
  refine ⟨variance_sim_eq_of_alt_zero h,
    edgeEnergy_sim_eq_of_alt_zero h, ?_, ?_, ?_, ?_⟩
  · rw [simStep_squareQuad]
    unfold variance centroid subPt normSq
    grind
  · rw [simStep_squareQuad]
    unfold edgeEnergy distSq subPt normSq
    grind
  · rw [simStep_squareQuad]
    unfold signedArea crossPt
    grind
  · rw [simStep_squareQuad]
    unfold diamSq distSq subPt normSq
    grind

/-- The sequential sweep of the square, explicitly -/
theorem seqStep_squareQuad :
    seqStep squareQuad
      = ⟨(1, 0), (2, 1), (1, 2), (1 / 2, 1)⟩ := by
  apply quad_ext <;> apply pt_ext <;>
    simp only [seqStep, squareQuad, midPt] <;> grind

/-- Centroid of the swept square has drifted to `(9/8, 1)`, exactly
a sixteenth of the first edge. -/
theorem centroid_seqStep_squareQuad :
    centroid (seqStep squareQuad) = (9 / 8, 1) := by
  rw [seqStep_squareQuad]
  apply pt_ext <;> simp only [centroid] <;> grind

/-- Signed area of the swept square is `3/2`, not the simultaneous
`2` -/
theorem signedArea_seqStep_squareQuad :
    signedArea (seqStep squareQuad) = 3 / 2 := by
  rw [seqStep_squareQuad]
  unfold signedArea crossPt
  grind

/-- Second sequential sweep of the square -/
theorem signedArea_iterSeq_two_squareQuad :
    signedArea (iterSeq 2 squareQuad) = 17 / 32 := by
  simp only [iterSeq, seqStep, squareQuad, signedArea,
    crossPt, midPt]
  grind

/-- Third sequential sweep of the square -/
theorem signedArea_iterSeq_three_squareQuad :
    signedArea (iterSeq 3 squareQuad) = 3 / 16 := by
  simp only [iterSeq, seqStep, squareQuad, signedArea,
    crossPt, midPt]
  grind

/-- Squared diameter of the long rectangle is `101`. -/
theorem diamSq_rectQuad : diamSq rectQuad = 101 := by
  unfold diamSq rectQuad distSq subPt normSq
  grind

/-- Squared diameter after one simultaneous step of the rectangle is
`100` -/
theorem diamSq_simStep_rectQuad :
    diamSq (simStep rectQuad) = 100 := by
  simp only [simStep, rectQuad, diamSq, distSq, subPt,
    normSq, midPt]
  grind

/-- Variance of the rectangle is `101`. -/
theorem variance_rectQuad : variance rectQuad = 101 := by
  unfold variance rectQuad centroid subPt normSq
  grind

/-- Signed area of the rectangle is `10`. -/
theorem signedArea_rectQuad : signedArea rectQuad = 10 := by
  unfold signedArea rectQuad crossPt
  grind

/-- Area of the 3-4-5 triangle is `6`. -/
theorem triArea_tri345 : triArea tri345 = 6 := by
  unfold triArea tri345 crossPt
  grind

/-- Centroid of the 3-4-5 triangle is `(4/3, 1)`. -/
theorem triCentroid_tri345 :
    triCentroid tri345 = (4 / 3, 1) := by
  apply pt_ext <;> simp only [triCentroid, tri345] <;>
    grind

/-- Variance of the 3-4-5 triangle is `50/3`. -/
theorem triVariance_tri345 :
    triVariance tri345 = 50 / 3 := by
  unfold triVariance tri345 triCentroid subPt normSq
  grind

/-- Constant quadrilateral has centroid at its point. -/
theorem centroid_constQuad (p : Pt) :
    centroid (constQuad p) = p := by
  obtain ⟨x, y⟩ := p
  apply pt_ext <;> simp only [centroid, constQuad] <;>
    grind

/-- Constant quadrilateral has zero variance. -/
theorem variance_constQuad (p : Pt) :
    variance (constQuad p) = 0 := by
  rw [show variance (constQuad p)
      = normSq (subPt p (centroid (constQuad p)))
        + normSq (subPt p (centroid (constQuad p)))
        + normSq (subPt p (centroid (constQuad p)))
        + normSq (subPt p (centroid (constQuad p)))
    from rfl, centroid_constQuad]
  unfold subPt normSq
  grind

/-- Constant quadrilateral has zero signed area. -/
theorem signedArea_constQuad (p : Pt) :
    signedArea (constQuad p) = 0 := by
  obtain ⟨x, y⟩ := p
  simp only [signedArea, constQuad, crossPt]
  grind

/-- Centroid of the slanted parallelogram is `(3/2, 1)`. -/
theorem centroid_slantQuad :
    centroid slantQuad = (3 / 2, 1) := by
  apply pt_ext <;> simp only [centroid, slantQuad] <;>
    grind

/-- Centroid of the shifted square is also `(3/2, 1)`. -/
theorem centroid_shiftedSquareQuad :
    centroid shiftedSquareQuad = (3 / 2, 1) := by
  apply pt_ext <;>
    simp only [centroid, shiftedSquareQuad] <;> grind

/-- Signed area of the slanted parallelogram is `4`. -/
theorem signedArea_slantQuad : signedArea slantQuad = 4 := by
  unfold signedArea slantQuad crossPt
  grind

/-- Signed area of the shifted square is also `4`. -/
theorem signedArea_shiftedSquareQuad :
    signedArea shiftedSquareQuad = 4 := by
  unfold signedArea shiftedSquareQuad crossPt
  grind

/-- Variance of the slanted parallelogram is `9`. -/
theorem variance_slantQuad : variance slantQuad = 9 := by
  unfold variance slantQuad centroid subPt normSq
  grind

/-- Variance of the shifted square is `8`, different from the
slanted parallelogram with same centroid and area. -/
theorem variance_shiftedSquareQuad :
    variance shiftedSquareQuad = 8 := by
  unfold variance shiftedSquareQuad centroid subPt normSq
  grind

end

end LeanPool.MidpointSpiralCompanion
