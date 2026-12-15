/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.HaarGauge
public import LeanPool.OpaqueSets.HaarLower

/-! Physical two-plane charts and the inscribed disks at all admissible offsets. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped InnerProductSpace

theorem frameJoin_add {m : ℕ} (y y' : Space m) (z z' : Space 2) :
    frameJoin (y + y') (z + z') = frameJoin y z + frameJoin y' z' := by
  ext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ _).surjective i
  cases j <;> simp [PiLp.toLp_apply, frameJoin]

theorem frameJoin_norm_sq {m : ℕ} (y : Space m) (z : Space 2) :
    ‖frameJoin y z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_add]
  simp [PiLp.toLp_apply, frameJoin]

/-- Include the last two coordinates as a Euclidean plane in the ambient space. -/
noncomputable def planeInclusion (m : ℕ) : Space 2 →ₗᵢ[ℝ] Space (m + 2) where
  toFun := frameJoin 0
  map_add' := fun z w => by simpa using frameJoin_add (0 : Space m) 0 z w
  map_smul' t z := by
    ext i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ _).surjective i
    cases j <;> simp [PiLp.toLp_apply, frameJoin]
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa using frameJoin_norm_sq (0 : Space m) z)

/-- Position the section plane determined by an orthogonal frame and an offset. -/
noncomputable def haarPlaneChart {m : ℕ} (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) (Q : FrameOrthogonal (m + 2))
    (y : Space m) : PlaneChart m :=
  let V := (haarFrameCoordinates Q).symm.trans U.symm
  ((AffineIsometryEquiv.vaddConst ℝ c).toAffineIsometry.comp
    V.toLinearIsometry.toAffineIsometry).comp
    ((AffineIsometryEquiv.vaddConst ℝ (frameJoin y 0)).toAffineIsometry.comp
      (planeInclusion m).toAffineIsometry)

theorem haarPlaneChart_apply {m : ℕ} (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) (Q : FrameOrthogonal (m + 2))
    (y : Space m) (z : Space 2) :
    haarPlaneChart c U Q y z = U.symm ((haarFrameCoordinates Q).symm (frameJoin y z)) + c := by
  change U.symm ((haarFrameCoordinates Q).symm (frameJoin 0 z + frameJoin y 0)) + c = _
  rw [← frameJoin_add, zero_add, add_zero]

/-- The inradius supplies twice its value as a lower bound for every directional width,
including disks whose center differs from the origin of the plane chart. -/
theorem planeWidth_of_closedBall {S : Set (Space 2)} (hS : Bornology.IsBounded S)
    {z : Space 2} {r : ℝ} (hr : 0 ≤ r) (hin : closedBall z r ⊆ S) : 2 * r ≤ planeWidth S := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hS
  unfold planeWidth
  apply le_csInf
  · obtain ⟨u, hu⟩ := exists_norm_eq (Space 2) (zero_le_one' ℝ)
    exact ⟨_, u, hu, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  let A := (fun x : Space 2 => ⟪u, x⟫_ℝ) '' S
  have hd (b : ℝ) (hb : b ∈ A) : |b| ≤ M := by
    obtain ⟨x, hx, rfl⟩ := hb
    simpa [hu] using (abs_real_inner_le_norm u x).trans (by simpa [hu] using hM x hx)
  have hg (t : ℝ) (ht : |t| ≤ r) : ⟪u, z⟫_ℝ + t ∈ A := by
    refine ⟨t • u + z, hin ?_,?_⟩
    · simpa [mem_closedBall, dist_eq_norm, norm_smul, hu, Real.norm_eq_abs] using ht
    · simp [inner_add_right, real_inner_smul_right, hu, add_comm]
  have hl := csInf_le (show BddBelow A from ⟨-M, fun b hb => (abs_le.mp (hd b hb)).1⟩)
    (hg (-r) (by simp [abs_of_nonneg hr]))
  have hh := le_csSup (show BddAbove A from ⟨M, fun b hb => (abs_le.mp (hd b hb)).2⟩)
    (hg r (by simp [abs_of_nonneg hr]))
  change 2 * r ≤ sSup A - sInf A
  linarith

theorem norm_baseEquiv_symm_le {m : ℕ} (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 < a i)
    (hord : Antitone a) (x : Space (m + 2)) :
    ‖(baseEquiv a ha).symm x‖ ≤ (shortest a)⁻¹ * ‖x‖ := by
  let M : NNReal := ⟨(shortest a)⁻¹, inv_nonneg.mpr (ha _).le⟩
  have hbound (i : Fin (m + 2)) : |(a i)⁻¹| ≤ M := by
    rw [abs_of_pos (inv_pos.mpr (ha i))]
    exact inv_anti₀ (ha _) (hord (Fin.le_last i))
  have h := (diagonalMap_lipschitz (fun i => (a i)⁻¹) M hbound).dist_le_mul x 0
  have hz : diagonalMap (fun i => (a i)⁻¹) 0 = 0 := by ext; simp
  change ‖diagonalMap (fun i => (a i)⁻¹) x‖ ≤ (M : ℝ) * ‖x‖
  simpa only [hz, dist_zero_right] using h

/-- A disk in the physical section. Its center comes from the minimum-norm lift
of the offset, and its radius is attained even at a tangent offset. -/
theorem haarSection_disk {m : ℕ} {K : Set (Space (m + 2))} (a : Fin (m + 2) → ℝ)
    (ha : ∀ i, 0 < a i) (hord : Antitone a) (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2))
    (hin : {x : Space (m + 2) | ∑ i, ((U (x - c) i) / a i) ^ 2 ≤ 1} ⊆ K)
    (Q : FrameOrthogonal (m + 2)) (y : Space m) (hy : ‖(haarGauge Q a ha).gauge y‖ ≤ 1) :
    ∃ z, closedBall z (shortest a * Real.sqrt (1-‖(haarGauge Q a ha).gauge y‖ ^ 2)) ⊆
      (haarPlaneChart c U Q y) ⁻¹' K := by
  let G := haarGauge Q a ha
  let F := (baseEquiv a ha).trans (haarFrameCoordinates Q).toLinearEquiv
  let e := G.lift y
  let p := planeBlock (F e)
  let r := Real.sqrt (1-‖G.gauge y‖ ^ 2)
  have hproj (v : Space (m + 2)) : haarOffsetMap Q a v = offsetBlock (F v) :=
    haarOffsetMap_eq Q a ha v
  have hcenter : frameJoin y p = F e := by
    have he : offsetBlock (F e) = y := (hproj e).symm.trans (G.right_inv y)
    simpa only [he] using frameJoin_blocks (F e)
  refine ⟨p,?_⟩
  intro z hz
  let v := F.symm (frameJoin 0 (z - p))
  have hFv : F v = frameJoin 0 (z - p) := F.apply_symm_apply _
  have hv : haarOffsetMap Q a v = 0 := by rw [hproj, hFv, offsetBlock_join]
  have heq : F (e + v) = frameJoin y z := by
    rw [map_add, ← hcenter, hFv, ← frameJoin_add, add_zero]
    congr 1
    abel
  have hs : 0 < shortest a := ha _
  have hw : ‖z - p‖ ≤ shortest a * r := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hvnorm : ‖v‖ ≤ r := by
    have hh := norm_baseEquiv_symm_le a ha hord ((haarFrameCoordinates Q).symm (frameJoin 0
      (z - p)))
    have hj : ‖frameJoin (0 : Space m) (z - p)‖ = ‖z - p‖ := (planeInclusion m).norm_map _
    rw [LinearIsometryEquiv.norm_map, hj] at hh
    have hb := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hs.le)
    rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at hb
    exact hh.trans hb
  have hp := G.pythagoras y v hv
  have hr : 0 ≤ 1-‖G.gauge y‖ ^ 2 := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) hy 2
    linarith only [hle]
  have he' : ‖e + v‖ ^ 2 ≤ 1 := by
    change ‖G.lift y + v‖ ^ 2 ≤ 1
    rw [hp, G.norm_lift]
    have hv2 := pow_le_pow_left₀ (norm_nonneg v) hvnorm 2
    change ‖v‖ ^ 2 ≤ (Real.sqrt (1-‖G.gauge y‖ ^ 2)) ^ 2 at hv2
    rw [Real.sq_sqrt hr] at hv2
    linarith
  have hpoint : haarPlaneChart c U Q y z = U.symm ((baseEquiv a ha) (e + v)) + c := by
    rw [haarPlaneChart_apply, ← heq]
    simp [F]
  apply hin
  rw [hpoint]
  simp only [add_sub_cancel_right, LinearIsometryEquiv.apply_symm_apply, Set.mem_ofPred_eq]
  change ∑ i, (a i * (e + v) i / a i) ^ 2 ≤ 1
  have hcancel (i : Fin (m + 2)) : a i * (e + v) i / a i = (e + v) i := by
    field_simp [(ha i).ne']
  simpa only [hcancel, EuclideanSpace.real_norm_sq_eq] using he'

theorem haarSection_width {m : ℕ} {K : Set (Space (m + 2))} (hK : FullBody K)
    (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 < a i) (hord : Antitone a) (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2))
    (hin : {x : Space (m + 2) | ∑ i, ((U (x - c) i) / a i) ^ 2 ≤ 1} ⊆ K)
    (Q : FrameOrthogonal (m + 2)) (y : Space m) (hy : ‖(haarGauge Q a ha).gauge y‖ ≤ 1) :
    2 * shortest a * Real.sqrt (1-‖(haarGauge Q a ha).gauge y‖ ^ 2) ≤
      planeWidth ((haarPlaneChart c U Q y) ⁻¹' K) := by
  obtain ⟨z, hz⟩ := haarSection_disk a ha hord c U hin Q y hy
  rw [mul_assoc]
  exact planeWidth_of_closedBall
    ((haarPlaneChart c U Q y).isometry.antilipschitzWith.isBounded_preimage hK.1.isBounded)
    (mul_nonneg (ha _).le (Real.sqrt_nonneg _)) hz

end OpaqueSets
