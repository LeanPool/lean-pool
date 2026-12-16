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

/-! Determinant maximization on the compact set of inscribed affine disks. -/

@[expose] public section

namespace OpaqueSets

open Set Metric
open scoped Topology InnerProductSpace

/-- The linear part and center of an inscribed disk attaining the largest
absolute determinant. Degenerate linear competitors are allowed in the
compact maximization. -/
private theorem maximal_inscribed_disk {K : Set (Space 2)} (hK : FullBody K) :
    ∃ (A : Space 2 ≃ₗ[ℝ] Space 2) (p : Space 2),
      (fun x => p + A x) '' closedBall 0 1 ⊆ K ∧
      ∀ (T : Space 2 ≃ₗ[ℝ] Space 2) (q : Space 2),
        (fun x => q + T x) '' closedBall 0 1 ⊆ K → |T.toLinearMap.det| ≤ |A.toLinearMap.det| := by
  classical
  let E := Space 2 →L[ℝ] Space 2
  let B := closedBall (0 : Space 2) 1
  let C : Set (Space 2 × E) := {w | ∀ x ∈ B, w.1 + w.2 x ∈ K}
  have hclosed : IsClosed C := by
    have he : C = ⋂ x : B, (fun w : Space 2 × E => w.1 + w.2 x.val) ⁻¹' K := by
      ext w; simp [C]
    rw [he]
    exact isClosed_iInter fun x => hK.1.isClosed.preimage
      (continuous_fst.add (continuous_snd.clm_apply continuous_const))
  have hcompact : IsCompact C := by
    apply (hK.1.prod (isCompact_closedBall (0 : E) (diam K))).of_isClosed_subset hclosed
    intro w hw
    have hp : w.1 ∈ K := by
      simpa using hw 0 (mem_closedBall_self zero_le_one)
    refine ⟨hp,?_⟩
    rw [mem_closedBall, dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm diam_nonneg
    intro x hx
    have hxB : x ∈ B := by simp [B, mem_closedBall, hx]
    have hd := dist_le_diam_of_mem hK.1.isBounded (hw x hxB) hp
    simpa only [dist_eq_norm, add_sub_cancel_left] using hd
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let L : E := r • ContinuousLinearMap.id ℝ (Space 2)
  have hL : (p, L) ∈ C := by
    intro x hx
    apply hball
    have hnx : ‖x‖ ≤ 1 := by simpa only [B, mem_closedBall, dist_zero_right] using hx
    change p + r • x ∈ closedBall p r
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnx hr.le
  have hdetL : 0 < |L.det| := by
    change 0 < |LinearMap.det (r • (LinearMap.id : Space 2 →ₗ[ℝ] Space 2))|
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  let f (w : Space 2 × E) := |w.2.det|
  have hf : Continuous f := ContinuousLinearMap.continuous_det.abs.comp continuous_snd
  obtain ⟨w, hw, hm⟩ := hcompact.exists_isMaxOn ⟨(p, L), hL⟩ hf.continuousOn
  have hmax := isMaxOn_iff.mp hm
  have hd : w.2.toLinearMap.det ≠ 0 := abs_pos.mp (hdetL.trans_le (hmax (p, L) hL))
  let A := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)
  have hcoe : A.toLinearMap = w.2.toLinearMap := LinearMap.coe_equivOfIsUnitDet _
  have he (x : Space 2) : A x = w.2 x := DFunLike.congr_fun hcoe x
  refine ⟨A, w.1,?_,?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change w.1 + A x ∈ K
    rw [he]
    exact hw x hx
  · intro T q hT
    let V := T.toLinearMap.toContinuousLinearMap
    have hq : (q, V) ∈ C := fun x hx => hT ⟨x, hx, rfl⟩
    rw [hcoe]
    exact hmax (q, V) hq

private theorem normalized_disk_enclosure {Q : Set (Space 2)} (hc : Convex ℝ Q)
    (hclosed : IsClosed Q) (hball : closedBall 0 1 ⊆ Q)
    (hmax : ∀ (T : Space 2 ≃ₗ[ℝ] Space 2) (q : Space 2),
      (fun x => q + T x) '' closedBall 0 1 ⊆ Q → |T.toLinearMap.det| ≤ 1) :
    Q ⊆ closedBall 0 2 := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! hlong
  let t := ‖x‖
  have ht : 0 < t := by dsimp [t]; linarith
  let v := t⁻¹ • x
  have hv : ‖v‖ = 1 := by
    change ‖t⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact inv_mul_cancel₀ ht.ne'
  let S := (ℝ ∙ (lastUnit 1 - v))ᗮ
  let R := S.reflection
  have hR : R (lastUnit 1) = v := Submodule.reflection_sub ((norm_lastUnit 1).trans hv.symm)
  have hdet : |R.toLinearMap.det| = 1 := by
    change |S.reflection.toLinearMap.det| = 1
    rw [S.det_reflection, abs_pow]; simp
  let C := R ⁻¹' Q
  have hC : Convex ℝ C := hc.linear_preimage R.toLinearMap
  have hB : closedBall 0 1 ⊆ C := by
    intro z hz
    apply hball
    simpa only [mem_closedBall, dist_zero_right, R.norm_map] using hz
  have hx' : t • lastUnit 1 ∈ C := by
    change R (t • lastUnit 1) ∈ Q
    rw [map_smul, hR, show t • v = x by simp [v, smul_smul, ht.ne']]
    exact hx
  obtain ⟨D, q, hD, hfit⟩ := ellipsoid_of_long_spike hC (hclosed.preimage R.continuous) hB
    (by norm_num; exact hlong) hx'
  have hh := hmax (D.trans R.toLinearEquiv) (R q) (by
    rintro _ ⟨z, hz, rfl⟩
    have h := hfit ⟨z, hz, rfl⟩
    change R (q + D z) ∈ Q at h
    change R q + R (D z) ∈ Q
    simpa only [map_add] using h)
  change |(R.toLinearMap.comp D.toLinearMap).det| ≤ 1 at hh
  rw [LinearMap.det_comp, abs_mul, hdet, one_mul] at hh
  linarith

/-- Every full planar convex body is an affine image of a body between the
unit disk and the concentric disk of radius two. The unit disk maximizes
the determinant among all affine disks contained in the normalized body. -/
theorem planar_affine_normalization {K : Set (Space 2)} (hK : FullBody K) :
    ∃ (e : Space 2 ≃ᵃ[ℝ] Space 2) (Q : Set (Space 2)), K = e '' Q ∧ FullBody Q ∧
      closedBall 0 1 ⊆ Q ∧ Q ⊆ closedBall 0 2 ∧
      ∀ (T : Space 2 ≃ₗ[ℝ] Space 2) (p : Space 2),
        (fun z => p + T z) '' closedBall 0 1 ⊆ Q → |T.toLinearMap.det| ≤ 1 := by
  obtain ⟨A, c, hA, hmax⟩ := maximal_inscribed_disk hK
  let e := A.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c)
  have he (x : Space 2) : e x = c + A x := add_comm _ _
  let Q := e ⁻¹' K
  have hin : closedBall (0 : Space 2) 1 ⊆ Q := by
    intro x hx
    change e x ∈ K
    rw [he]; exact hA ⟨x, hx, rfl⟩
  have hQ : FullBody Q := by
    refine ⟨?_, hK.2.1.affine_preimage e.toAffineMap,?_⟩
    · have him : Q = e.symm '' K := (e.toEquiv.image_symm_eq_preimage K).symm
      rw [him]
      exact hK.1.image e.symm.continuous_of_finiteDimensional
    · exact ⟨0, mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (closedBall_mem_nhds _ zero_lt_one) hin)⟩
  have hm (T : Space 2 ≃ₗ[ℝ] Space 2) (p : Space 2)
      (hfit : (fun z => p + T z) '' closedBall 0 1 ⊆ Q) : |T.toLinearMap.det| ≤ 1 := by
    have h := hmax (T.trans A) (c + A p) (by
      rintro _ ⟨x, hx, rfl⟩
      have hq := hfit ⟨x, hx, rfl⟩
      change e (p + T x) ∈ K at hq
      change c + A p + A (T x) ∈ K
      simpa only [he, map_add, add_assoc] using hq)
    change |(A.toLinearMap.comp T.toLinearMap).det| ≤ |A.toLinearMap.det| at h
    rw [LinearMap.det_comp, abs_mul] at h
    exact (le_of_mul_le_mul_left (a := |A.toLinearMap.det|) (by simpa only [mul_one] using h)
      (abs_pos.mpr A.isUnit_det'.ne_zero))
  exact ⟨e, Q, (e.surjective.image_preimage K).symm, hQ, hin,
    normalized_disk_enclosure hQ.2.1 hQ.1.isClosed hin hm, hm⟩

end OpaqueSets
