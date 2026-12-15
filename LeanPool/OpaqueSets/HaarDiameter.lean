/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.HaarWidth

/-! Control of the physical section diameter by the two shortest axes. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory

theorem planeBlock_norm_le {m : ℕ} (x : Space (m + 2)) : ‖planeBlock x‖ ≤ ‖x‖ := by
  have h := frameJoin_norm_sq (offsetBlock x) (planeBlock x)
  rw [frameJoin_blocks] at h
  nlinarith [sq_nonneg ‖offsetBlock x‖, norm_nonneg x, norm_nonneg (planeBlock x)]

private noncomputable def shortBlock {m : ℕ} (Q : FrameOrthogonal (m + 2)) (z : Space 2) :
    Space 2 := planeBlock ((haarFrameCoordinates Q).symm (frameJoin 0 z))

private theorem shortBlock_norm_le {m : ℕ} (Q : FrameOrthogonal (m + 2)) (z : Space 2) :
    ‖shortBlock Q z‖ ≤ ‖z‖ := by
  have h := planeBlock_norm_le ((haarFrameCoordinates Q).symm (frameJoin 0 z))
  have hj : ‖frameJoin (0 : Space m) z‖ = ‖z‖ := (planeInclusion m).norm_map z
  simpa only [shortBlock, LinearIsometryEquiv.norm_map, hj] using h

private theorem shortBlock_apply {m : ℕ} (Q : FrameOrthogonal (m + 2)) (z : Space 2) (i : Fin 2) :
    shortBlock Q z i = Q.val (Fin.natAdd m i) (Fin.natAdd m 0) * z 0 +
      Q.val (Fin.natAdd m i) (Fin.natAdd m 1) * z 1 := by
  change (haarFrameCoordinates Q).symm (frameJoin 0 z) (Fin.natAdd m i) = _
  rw [haarFrameCoordinates_symm_apply, Fin.sum_univ_add]
  simp [PiLp.toLp_apply, frameJoin, Fin.sum_univ_two]

private theorem area_le_norm_mul (v w : Space 2) :
    |v 0 * w 1 - v 1 * w 0| ≤ ‖v‖ * ‖w‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  nlinarith only [sq_nonneg (v 0 * w 0 + v 1 * w 1)]

/-- The small singular value of the 2-by-2 block is at least its absolute
determinant, since its large singular value is at most one. The elementary
area proof works for singular blocks as well. -/
theorem haarSliceMinor_mul_norm_le {m : ℕ} (Q : FrameOrthogonal (m + 2)) (z : Space 2) :
    haarSliceMinor m Q * ‖z‖ ≤ ‖planeBlock ((haarFrameCoordinates Q).symm (frameJoin 0 z))‖ := by
  by_cases hzero : z = 0
  · subst z
    simp only [norm_zero, mul_zero, norm_nonneg]
  have hz := norm_pos_iff.mpr hzero
  let w : Space 2 := WithLp.toLp 2 ![-z 1, z 0]
  have hw : ‖w‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, w, add_comm]
  let D := fun i j : Fin 2 => Q.val (Fin.natAdd m i) (Fin.natAdd m j)
  let det := D 0 0 * D 1 1 - D 1 0 * D 0 1
  have hdet : |det| = haarSliceMinor m Q := by rfl
  have harea : shortBlock Q z 0 * shortBlock Q w 1 - shortBlock Q z 1 * shortBlock Q w 0 =
      det * ‖z‖ ^ 2 := by
    simp only [shortBlock_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change _ * (_ * (-z 1) + _ * z 0) - _ * (_ * (-z 1) + _ * z 0) = _
    dsimp [det, D]
    ring
  have h := (area_le_norm_mul (shortBlock Q z) (shortBlock Q w)).trans
    (mul_le_mul_of_nonneg_left (shortBlock_norm_le Q w) (norm_nonneg _))
  rw [harea, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖), hdet, hw, pow_two, ← mul_assoc] at h
  exact (le_of_mul_le_mul_right h hz)

theorem planeBlock_diagonal_norm_le {m : ℕ} (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 < a i)
    (hord : Antitone a) (x : Space (m + 2)) :
    ‖planeBlock x‖ ≤ penultimate a * ‖(baseEquiv a ha).symm x‖ := by
  let v := (baseEquiv a ha).symm x
  have hx : (baseEquiv a ha) v = x := (baseEquiv a ha).apply_symm_apply x
  have hsmall : ‖planeBlock x‖ ≤ penultimate a * ‖planeBlock v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (ha _).le (norm_nonneg _))).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← hx]
    apply Finset.sum_le_sum
    intro i _
    change (a (Fin.natAdd m i) * v (Fin.natAdd m i)) ^ 2 ≤ (penultimate a) ^ 2 * (v
      (Fin.natAdd m i)) ^ 2
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (ha _).le (hord (show (⟨m, by omega⟩ : Fin (m + 2)) ≤ Fin.natAdd m i by
      change m ≤ m + i.val; omega)) 2
  exact hsmall.trans (mul_le_mul_of_nonneg_left (planeBlock_norm_le v) (ha _).le)

/-- The dimension-sharp John enclosure gives the diameter field in every offset,
without any division by a potentially vanishing minor. -/
theorem haarSection_diameter {m : ℕ} {K : Set (Space (m + 2))}
    (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 < a i) (hord : Antitone a)
    (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2))
    (hout : ∀ x ∈ K, ‖(baseEquiv a ha).symm (U (x - c))‖ ≤ (m : ℝ) + 2)
    (Q : FrameOrthogonal (m + 2)) (y : Space m) :
    diam ((haarPlaneChart c U Q y) ⁻¹' K) * haarSliceMinor m Q ≤ 2 * ((m : ℝ) + 2) * penultimate a
      := by
  let δ := haarSliceMinor m Q
  let T := haarPlaneChart c U Q y
  let R := (m : ℝ) + 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ha' : 0 < penultimate a := ha _
  have hpoint (z : Space 2) : U (T z - c) = (haarFrameCoordinates Q).symm (frameJoin y z) := by
    simp [T, haarPlaneChart_apply]
  have hb (z : Space 2) (hz : z ∈ T ⁻¹' K) :
      ‖planeBlock ((haarFrameCoordinates Q).symm (frameJoin y z))‖ ≤ penultimate a * R := by
    rw [← hpoint]
    exact (planeBlock_diagonal_norm_le a ha hord _).trans
      (mul_le_mul_of_nonneg_left (hout (T z) hz) ha'.le)
  have hδ := haarSliceMinor_nonneg m Q
  rcases eq_or_lt_of_le hδ with he | hpos
  · rw [← he, mul_zero]
    positivity
  apply (le_div_iff₀ hpos).mp
  apply diam_le_of_forall_dist_le (by positivity)
  intro z hz w hw
  apply (le_div_iff₀ hpos).mpr
  let V := (haarFrameCoordinates Q).symm
  have hjoin : frameJoin (0 : Space m) (z - w) = frameJoin y z - frameJoin y w := by
    apply eq_sub_of_add_eq
    rw [← frameJoin_add]
    simp
  have hp : planeBlock (V (frameJoin 0 (z - w))) =
      planeBlock (V (frameJoin y z)) - planeBlock (V (frameJoin y w)) := by
    rw [hjoin, map_sub]
    rfl
  rw [dist_eq_norm, mul_comm]
  calc
    haarSliceMinor m Q * ‖z - w‖ ≤ ‖planeBlock (V (frameJoin 0 (z - w)))‖ :=
      haarSliceMinor_mul_norm_le Q _
    _ ≤ ‖planeBlock (V (frameJoin y z))‖ + ‖planeBlock (V (frameJoin y w))‖ := by
      rw [hp]; exact norm_sub_le _ _
    _ ≤ 2 * ((m : ℝ) + 2) * penultimate a := by
      have h1 := hb z hz
      have h2 := hb w hw
      dsimp only [V, R] at *
      linarith

/-- Actual gauges and sections, under the outer enclosure in the same John coordinates. -/
noncomputable def haarSectionGeometryOfEnclosure {m : ℕ} {K : Set (Space (m + 2))}
    (hK : FullBody K) (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 < a i) (hord : Antitone a)
    (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2))
    (hin : {x : Space (m + 2) | ∑ i, ((U (x - c) i) / a i) ^ 2 ≤ 1} ⊆ K)
    (hout : ∀ x ∈ K, ‖(baseEquiv a ha).symm (U (x - c))‖ ≤ (m : ℝ) + 2) :
    HaarSectionGeometry K a where
  chart := haarPlaneChart c U
  gauge := fun Q => (haarGauge Q a ha).gauge
  projected_volume := ae_of_all _ (fun Q => haarGauge_projected_volume Q a ha)
  width := ae_of_all _ (fun Q => ae_of_all _ (fun y => haarSection_width hK a ha hord c U hin Q y))
  diameter := ae_of_all _ (fun Q => ae_of_all _ (fun y _ => haarSection_diameter a ha hord c U
    hout Q y))

end OpaqueSets
