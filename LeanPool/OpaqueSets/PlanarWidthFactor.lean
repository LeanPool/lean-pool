/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.DualDiskTransport
public import LeanPool.OpaqueSets.HaarWidth
public import LeanPool.OpaqueSets.External.Tanaka.Defs

/-! The ratio between the square of the minimum width and the diameter is
controlled by the affine Crofton factor in dimension two. A quarter turn
converts the inverse transpose to a determinant multiple of the original
map, so this needs no choice of singular-vector bases. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric PlanarOpaqueSets
open scoped InnerProductSpace

private noncomputable def turn (v : Space 2) : Space 2 := mkE2 (-(v 1)) (v 0)

private theorem norm_turn (v : Space 2) : ‖turn v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq, norm_sq_eq]
  simp [turn]; ring

private theorem turn_det (A : Space 2 ≃ₗ[ℝ] Space 2) (v z : Space 2) :
    ⟪turn (A v), A z⟫_ℝ = A.toLinearMap.det * ⟪turn v, z⟫_ℝ := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have coord (V : Fin 2 → Space 2) : B.det V = V 0 0 * V 1 1 - V 1 0 * V 0 1 := by
    simp only [B, Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have h := B.det_comp A.toLinearMap ![v, z]
  rw [coord, coord] at h
  change A v 0 * A z 1 - A z 0 * A v 1 = A.toLinearMap.det * (v 0 * z 1 - z 0 * v 1) at h
  rw [inner_eq, inner_eq]
  simp only [turn, mkE2_zero, mkE2_one]
  nlinarith only [h]

private theorem dual_turn (A : Space 2 ≃ₗ[ℝ] Space 2) (v : Space 2) :
    planarAdjoint A (turn (A v)) = A.toLinearMap.det • turn v := by
  apply ext_inner_right ℝ
  intro z
  change ⟪A.toLinearMap.adjoint (turn (A v)), z⟫_ℝ = _
  rw [LinearMap.adjoint_inner_left, real_inner_smul_left]
  exact turn_det A v z

private theorem directional_width_bounds {K : Set (Space 2)} (hb : Bornology.IsBounded K)
    (hn : K.Nonempty) (u : Space 2) (hu : ‖u‖ = 1) {c r : ℝ}
    (h : ∀ x ∈ K, |⟪u, x⟫_ℝ - c| ≤ r) : 0 ≤ planeWidth K ∧ planeWidth K ≤ 2 * r := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp hb
  let I (v : Space 2) := (fun y : Space 2 => ⟪v, y⟫_ℝ) '' K
  have hnn (v : Space 2) (hv : ‖v‖ = 1) : 0 ≤ sSup (I v) - sInf (I v) := by
    have hnorm {b : ℝ} (hb : b ∈ I v) : |b| ≤ N := by
      obtain ⟨y, hy, rfl⟩ := hb
      exact (abs_real_inner_le_norm _ _).trans (by simpa [hv] using hN y hy)
    have hw : ⟪v, x⟫_ℝ ∈ I v := ⟨x, hx, rfl⟩
    exact sub_nonneg.mpr ((csInf_le ⟨-N, fun _ hb => (abs_le.mp (hnorm hb)).1⟩ hw).trans
      (le_csSup ⟨N, fun _ hb => (abs_le.mp (hnorm hb)).2⟩ hw))
  let W := {w : ℝ | ∃ v : Space 2, ‖v‖ = 1 ∧ w = sSup (I v) - sInf (I v)}
  have hW (w : ℝ) (hw : w ∈ W) : 0 ≤ w := by obtain ⟨v, hv, rfl⟩ := hw; exact hnn v hv
  have hmem : sSup (I u) - sInf (I u) ∈ W := ⟨u, hu, rfl⟩
  change 0 ≤ sInf W ∧ sInf W ≤ 2 * r
  refine ⟨le_csInf ⟨_, hmem⟩ hW, (csInf_le ⟨0, hW⟩ hmem).trans ?_⟩
  have hne : (I u).Nonempty := ⟨_, x, hx, rfl⟩
  have hh : sSup (I u) ≤ c + r := csSup_le hne (by
    rintro _ ⟨y, hy, rfl⟩
    linarith [(abs_le.mp (h y hy)).2])
  have hl : c - r ≤ sInf (I u) := le_csInf hne (by
    rintro _ ⟨y, hy, rfl⟩
    linarith [(abs_le.mp (h y hy)).1])
  linarith

/-- For any affine image of a set between the concentric unit and radius-two
disks, the physical width-to-diameter factor is bounded by the exact
two-dimensional Crofton transport factor. -/
theorem planar_width_transport_factor (e : Space 2 ≃ᵃ[ℝ] Space 2) {Q : Set (Space 2)}
    (hin : closedBall (0 : Space 2) 1 ⊆ Q) (hout : Q ⊆ closedBall (0 : Space 2) 2) :
    ∃ s : ℝ, 0 < s ∧ (∀ x, ‖(planarAdjoint e.linear).symm x‖ ≤ s⁻¹ * ‖x‖) ∧
      (planeWidth (e '' Q)) ^ 2 / (8 * diam (e '' Q)) ≤ s ^ 3 / |e.linear.toLinearMap.det| := by
  let A := e.linear
  let K := e '' Q
  have he (z : Space 2) : e z = e 0 + A z := by
    simpa [A, add_comm] using e.map_vadd (0 : Space 2) z
  have hcompact := (isCompact_closedBall (0 : Space 2) 2).image e.continuous_of_finiteDimensional
  have hbounded : Bornology.IsBounded K := hcompact.isBounded.subset (image_mono hout)
  have h0Q := hin (Metric.mem_closedBall_self (zero_le_one' ℝ))
  have h0K : e 0 ∈ K := ⟨0, h0Q, rfl⟩
  let S := sphere (0 : Space 2) 1
  have hN : S.Nonempty := ⟨dirVec 0, by simp [S, norm_dirVec]⟩
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : Space 2) 1).exists_isMaxOn hN
    A.toContinuousLinearEquiv.continuous.norm.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere] using hv
  let M := ‖A v‖
  have hvne : v ≠ 0 := by intro h; simp [h] at hv1
  have hmpos : 0 < M := norm_pos_iff.mpr (fun h => hvne (A.injective (h.trans (map_zero A).symm)))
  have hA (z : Space 2) : ‖A z‖ ≤ M * ‖z‖ := by
    by_cases h : z = 0
    · simp [h]
    have hz := norm_pos_iff.mpr h
    let w := ‖z‖⁻¹ • z
    have hw : ‖w‖ = 1 := by simp [w, norm_smul, hz.ne']
    have hmax : ‖A w‖ ≤ M := isMaxOn_iff.mp hm _ (by simpa [S, Metric.mem_sphere] using hw)
    have heq : ‖z‖ • w = z := by simp [w, smul_smul, hz.ne']
    calc
      ‖A z‖ = ‖‖z‖ • A w‖ := by rw [← map_smul, heq]
      _ = ‖z‖ * ‖A w‖ := by simp [norm_smul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmax hz.le).trans_eq (mul_comm _ _)
  let D := |A.toLinearMap.det|
  have hD : 0 < D := abs_pos.mpr A.isUnit_det'.ne_zero
  let s := D / M
  have hs : 0 < s := div_pos hD hmpos
  have hinv (x : Space 2) : ‖(planarAdjoint A).symm x‖ ≤ s⁻¹ * ‖x‖ := by
    let z := -(turn x)
    have hturn : turn z = x := by ext i; fin_cases i <;> simp [z, turn]
    have hzn : ‖z‖ = ‖x‖ := by simp [z, norm_turn]
    have h := congrArg (planarAdjoint A).symm (dual_turn A z)
    rw [LinearEquiv.symm_apply_apply, hturn, map_smul] at h
    have heq := congrArg norm h
    rw [norm_turn, norm_smul, Real.norm_eq_abs] at heq
    change ‖A z‖ = D * ‖(planarAdjoint A).symm x‖ at heq
    have hb := hA z
    rw [hzn, heq] at hb
    rw [show s⁻¹ * ‖x‖ = M * ‖x‖ / D by dsimp [s]; field_simp [hD.ne', hmpos.ne']]
    exact (le_div_iff₀ hD).mpr ((mul_comm _ _).le.trans hb)
  have hdiam : 2 * M ≤ diam K := by
    have hvQ : v ∈ Q := hin (by simp [mem_closedBall, hv1])
    have hwQ : -v ∈ Q := hin (by simp [mem_closedBall, hv1])
    have h := dist_le_diam_of_mem hbounded (show e v ∈ K from ⟨v, hvQ, rfl⟩)
      (show e (-v) ∈ K from ⟨-v, hwQ, rfl⟩)
    have hd : e v - e (-v) = (2 : ℝ) • A v := by rw [he v, he (-v), map_neg, two_smul]; abel
    simpa [dist_eq_norm, hd, norm_smul, M] using h
  let u := M⁻¹ • turn (A v)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmpos), norm_turn]
    exact inv_mul_cancel₀ hmpos.ne'
  have hwidth := directional_width_bounds hbounded ⟨e 0, h0K⟩ u hu (c := ⟪u, e 0⟫_ℝ) (r := 2 * s)
    (by
    rintro _ ⟨z, hz, rfl⟩
    have hzn : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hout hz
    have hg : ⟪u, e z⟫_ℝ - ⟪u, e 0⟫_ℝ = M⁻¹ * (A.toLinearMap.det * ⟪turn v, z⟫_ℝ) := by
      rw [he z, inner_add_right, add_sub_cancel_left]
      exact (real_inner_smul_left _ _ _).trans (congrArg (M⁻¹ * ·) (turn_det A v z))
    have hj : |⟪turn v, z⟫_ℝ| ≤ 2 := (abs_real_inner_le_norm _ _).trans (by simpa [norm_turn, hv1]
      using hzn)
    rw [hg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
    change M⁻¹ * (D * |⟪turn v, z⟫_ℝ|) ≤ 2 * (D / M)
    calc
      _ ≤ M⁻¹ * (D * 2) := by gcongr
      _ = _ := by ring)
  refine ⟨s, hs, hinv,?_⟩
  change (planeWidth K) ^ 2 / (8 * diam K) ≤ s ^ 3 / D
  have hw2 := pow_le_pow_left₀ hwidth.1 hwidth.2 2
  calc
    _ ≤ (2 * (2 * s)) ^ 2 / (8 * (2 * M)) :=
      div_le_div₀ (sq_nonneg _) hw2 (by positivity) (mul_le_mul_of_nonneg_left hdiam (by norm_num))
    _ = _ := by dsimp only [s]; field_simp [hmpos.ne', hD.ne']; ring

end OpaqueSets
