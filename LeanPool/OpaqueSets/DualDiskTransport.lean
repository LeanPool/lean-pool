/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.JohnSpike
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Affine transport of finite sums of projected lengths. Integration over the
dual disk realizes the Euclidean norm, so no angular coordinate chart is needed. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped InnerProductSpace

private noncomputable abbrev disk := closedBall (0 : Space 2) 1

private noncomputable def diskMoment (v : Space 2) : ℝ := ∫ u in disk, |⟪u, v⟫_ℝ|

private theorem diskMoment_pos : 0 < diskMoment (lastUnit 1) := by
  let e := lastUnit 1
  let f := fun u : Space 2 => |⟪u, e⟫_ℝ|
  have hc : Continuous f := (continuous_id.inner continuous_const).abs
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun u => abs_nonneg ⟪u, e⟫_ℝ))
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))).mpr
  let O := Function.support f ∩ ball 0 1
  have hopen : IsOpen O := hc.isOpen_support.inter isOpen_ball
  have hne : O.Nonempty := by
    refine ⟨(1 / 2 : ℝ) • e,?_,?_⟩
    · change |⟪(1 / 2 : ℝ) • e, e⟫_ℝ| ≠ 0
      norm_num [real_inner_smul_left, real_inner_self_eq_norm_sq, e]
    · norm_num [mem_ball, dist_zero_right, norm_smul, e]
  exact (hopen.measure_pos (μ := volume) hne).trans_le (measure_mono
    (inter_subset_inter_right _ ball_subset_closedBall))

private theorem diskMoment_eq (v : Space 2) : diskMoment v = ‖v‖ * diskMoment (lastUnit 1) := by
  by_cases hv : v = 0
  · subst v; simp [diskMoment]
  let w := ‖v‖⁻¹ • v
  have hp := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hp.ne']
  let R := (ℝ ∙ (lastUnit 1 - w))ᗮ.reflection
  have hR : R (lastUnit 1) = w := Submodule.reflection_sub ((norm_lastUnit 1).trans hw.symm)
  have himage : R '' disk = disk := by
    have himage := R.toIsometryEquiv.image_closedBall 0 1
    change R '' disk = closedBall (R 0) 1 at himage
    simpa only [map_zero] using himage
  have hi := R.measurePreserving.setIntegral_image_emb R.toHomeomorph.measurableEmbedding
    (fun x : Space 2 => |⟪x, w⟫_ℝ|) disk
  rw [himage] at hi
  have he : diskMoment w = diskMoment (lastUnit 1) := by
    simpa only [diskMoment, ← hR, R.inner_map_map] using hi
  have hv' : ‖v‖ • w = v := by simp [w, smul_smul, hp.ne']
  calc
    diskMoment v = diskMoment (‖v‖ • w) := congrArg diskMoment hv'.symm
    _ = ‖v‖ * diskMoment w := by
      simp only [diskMoment, real_inner_smul_right, abs_mul, abs_of_nonneg
        (norm_nonneg _), integral_const_mul]
    _ = _ := by rw [he]

/-- The dual action of a linear equivalence on normal vectors. -/
noncomputable def planarAdjoint (A : Space 2 ≃ₗ[ℝ] Space 2) : Space 2 ≃ₗ[ℝ] Space 2 :=
  { A.toLinearMap.adjoint with
    invFun := A.symm.toLinearMap.adjoint
    left_inv := fun x => by
      change (A.symm.toLinearMap.adjoint.comp A.toLinearMap.adjoint) x = x
      rw [← LinearMap.adjoint_comp, show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by
        ext y; simp, LinearMap.adjoint_id]; rfl
    right_inv := fun x => by
      change (A.toLinearMap.adjoint.comp A.symm.toLinearMap.adjoint) x = x
      rw [← LinearMap.adjoint_comp, show A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id by
        ext y; simp, LinearMap.adjoint_id]; rfl }

theorem planarAdjoint_det (A : Space 2 ≃ₗ[ℝ] Space 2) :
    (planarAdjoint A).toLinearMap.det = A.toLinearMap.det := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  change A.toLinearMap.adjoint.det = A.toLinearMap.det
  rw [← LinearMap.det_toMatrix b.toBasis A.toLinearMap.adjoint,
    LinearMap.toMatrix_adjoint b b]
  change (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).transpose.det = _
  rw [Matrix.det_transpose, LinearMap.det_toMatrix]

private theorem disk_change (T : Space 2 ≃ₗ[ℝ] Space 2) (f : Space 2 → ℝ) :
    (∫ x in T '' disk, f x) = |T.toLinearMap.det| * ∫ x in disk, f (T x) := by
  let L := T.toContinuousLinearEquiv.toContinuousLinearMap
  have h := integral_image_eq_integral_abs_det_fderiv_smul (f := T) (s := disk) volume
    isClosed_closedBall.measurableSet (fun x _ => L.hasFDerivAt.hasFDerivWithinAt)
    T.injective.injOn f
  have hL : L.det = T.toLinearMap.det := rfl
  simpa only [hL, smul_eq_mul, integral_const_mul] using h

private theorem disk_score_integral {ι : Type*} [Fintype ι] (a : ι → ℝ) (v : ι → Space 2) :
    (∫ x in disk, ∑ i, a i * |⟪x, v i⟫_ℝ|) = (∑ i, a i * ‖v i‖) * diskMoment (lastUnit 1) := by
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    change (∑ i, a i * diskMoment (v i)) = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [diskMoment_eq (v i)]; ring)
  · intro i _
    exact (continuous_const.mul (continuous_id.inner
      continuous_const).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)

/-- If a signed sum of projected lengths is nonnegative in every direction,
an affine stretch distorts the corresponding signed sum of Euclidean lengths
from below by s³/|det A|. For the least singular value s and greatest singular
value S this is s²/S. -/
theorem dualDisk_signed_length_transport {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (v : ι → Space 2) (A : Space 2 ≃ₗ[ℝ] Space 2) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ x : Space 2, ‖(planarAdjoint A).symm x‖ ≤ s⁻¹ * ‖x‖)
    (hproj : ∀ u : Space 2, 0 ≤ ∑ i, c i * |⟪u, v i⟫_ℝ|) :
    s ^ 3 / |A.toLinearMap.det| * (∑ i, c i * ‖v i‖) ≤ ∑ i, c i * ‖A (v i)‖ := by
  let J := planarAdjoint A
  let D := baseEquiv (fun _ : Fin 2 => s) (fun _ => hs)
  let f := fun u : Space 2 => ∑ i, c i * |⟪u, v i⟫_ℝ|
  have hD (u : Space 2) : D u = s • u := by ext i; rfl
  have hsub : D '' disk ⊆ J '' disk := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨J.symm (D u),?_, J.apply_symm_apply _⟩
    have h : ‖J.symm (D u)‖ ≤ ‖u‖ := (hmin (D u)).trans_eq (by
      rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne',
        one_mul])
    simpa only [mem_closedBall, dist_zero_right] using h.trans (by simpa using hu : ‖u‖ ≤ 1)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hle := setIntegral_mono_set (μ := volume)
    (hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).image
      J.toLinearMap.continuous_of_finiteDimensional))
    (ae_of_all _ hproj) (Filter.Eventually.of_forall (fun x hx => hsub hx))
  change (∫ x in D '' disk, f x) ≤ ∫ x in J '' disk, f x at hle
  rw [disk_change D f, disk_change J f] at hle
  have hd : D.toLinearMap.det = s ^ 2 := by
    change (baseEquiv _ _).toLinearMap.det = _
    rw [det_baseEquiv]; simp
  have hfd (x : Space 2) : f (D x) = s * f x := by
    simp only [f, hD, real_inner_smul_left, abs_mul, abs_of_pos hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfj (x : Space 2) : f (J x) = ∑ i, c i * |⟪x, A (v i)⟫_ℝ| := by
    apply Finset.sum_congr rfl
    intro i _
    change c i * |⟪A.toLinearMap.adjoint x, v i⟫_ℝ| = _
    rw [LinearMap.adjoint_inner_left]
    rfl
  simp_rw [hfd, hfj] at hle
  rw [integral_const_mul, hd, abs_of_nonneg (sq_nonneg _), disk_score_integral c (fun i => A
    (v i))] at hle
  change _ * (_ * (∫ u in disk, ∑ i, c i * |⟪u, v i⟫_ℝ|)) ≤ _ at hle
  rw [disk_score_integral] at hle
  have hJ : J.toLinearMap.det = A.toLinearMap.det := planarAdjoint_det A
  rw [hJ] at hle
  have hdet := abs_pos.mpr A.isUnit_det'.ne_zero
  rw [div_mul_eq_mul_div, div_le_iff₀ hdet]
  apply le_of_mul_le_mul_right (a := diskMoment (lastUnit 1)) _ diskMoment_pos
  nlinarith only [hle]

end OpaqueSets
