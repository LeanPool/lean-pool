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
public import LeanPool.OpaqueSets.HaarDiameter
public import LeanPool.OpaqueSets.Reduction

/-! The nonsymmetric John enclosure, its application to the Haar section
geometry, and the sharp lower reduction for these specific physical charts. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

private theorem affine_unitBall_volume {d : ℕ} (W : Space d ≃ₗ[ℝ] Space d) (c : Space d) :
    volume.real ((fun z => c + W z) '' closedBall (0 : Space d) 1) =
      |W.toLinearMap.det| * unitVolume d := by
  have he : (fun z => c + W z) '' closedBall (0 : Space d) 1 =
      (fun z => c + z) '' (W.toLinearMap '' closedBall 0 1) := (Set.image_image ..).symm
  rw [Measure.real, he, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]; rfl

/-- The nonsymmetric John enclosure in the same coordinates that occur in the
maximal-volume hypothesis. A point beyond the dimension factor would give a
strictly larger affine image of the unit ball inside the body. -/
theorem john_enclosure_of_maximality {k : ℕ} {K : Set (Space (k + 1))} (hK : FullBody K)
    (a : Fin (k + 1) → ℝ) (ha : ∀ i, 0 < a i) (c : Space (k + 1))
    (U : Space (k + 1) ≃ₗᵢ[ℝ] Space (k + 1))
    (hin : {x : Space (k + 1) | ∑ i, ((U (x - c) i) / a i) ^ 2 ≤ 1} ⊆ K)
    (hmax : ∀ (T : Space (k + 1) ≃ₗ[ℝ] Space (k + 1)) (p : Space (k + 1)),
      (fun z => p + T z) '' closedBall 0 1 ⊆ K →
      volume ((fun z => p + T z) '' closedBall 0 1) ≤
        volume {x : Space (k + 1) | ∑ i, ((U (x - c) i) / a i) ^ 2 ≤ 1}) :
    ∀ x ∈ K, ‖(baseEquiv a ha).symm (U (x - c))‖ ≤ (k : ℝ) + 1 := by
  intro x hx
  by_contra! ht
  let A := baseEquiv a ha
  let X := A.symm (U (x - c))
  let t := ‖X‖
  have ht' : (k : ℝ) + 1 < t := ht
  have ht0 : 0 < t := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  let v := t⁻¹ • X
  have hv : ‖v‖ = 1 := by
    change ‖t⁻¹ • X‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    exact inv_mul_cancel₀ ht0.ne'
  let R := (ℝ ∙ (lastUnit k - v))ᗮ.reflection
  have hR : R (lastUnit k) = v :=
    Submodule.reflection_sub ((norm_lastUnit k).trans hv.symm)
  let W := R.toLinearEquiv.trans (A.trans U.symm.toLinearEquiv)
  let C := (fun z => c + W z) ⁻¹' K
  let E := {p : Space (k + 1) | ∑ i, ((U (p - c) i) / a i) ^ 2 ≤ 1}
  let B := closedBall (0 : Space (k + 1)) 1
  have hcoords (y : Space (k + 1)) :
      (∑ i, ((U (y - c) i) / a i) ^ 2) = ‖A.symm (U (y - c))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, ((U (y - c) i) / a i) ^ 2) = ∑ i, ((a i)⁻¹ * U (y - c) i) ^ 2
    simp only [div_eq_inv_mul]
  have hrad (z : Space (k + 1)) : ‖A.symm (U ((c + W z) - c))‖ = ‖z‖ := by
    simp [W]
  have hiff (z : Space (k + 1)) : c + W z ∈ E ↔ z ∈ B := by
    change ((∑ i, ((U ((c + W z) - c) i) / a i) ^ 2) ≤ 1) ↔ z ∈ closedBall 0 1
    rw [hcoords, hrad, mem_closedBall, dist_zero_right]
    simpa only [one_pow] using sq_le_sq₀ (norm_nonneg z) (zero_le_one' ℝ)
  have hE : E = (fun z => c + W z) '' B := by
    ext y
    constructor
    · intro hy
      let z := W.symm (y - c)
      have hz : c + W z = y := by dsimp [z]; rw [W.apply_symm_apply]; abel
      exact ⟨z, (hiff z).mp (by rwa [hz]), hz⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hiff z).mpr hz
  have hclosed : IsClosed C := hK.1.isClosed.preimage
    (continuous_const.add W.toLinearMap.continuous_of_finiteDimensional)
  have hconv : Convex ℝ C := (hK.2.1.translate_preimage_right c).linear_preimage W.toLinearMap
  have hball : B ⊆ C := fun z hz => hin ((hiff z).mpr hz)
  have htip : t • lastUnit k ∈ C := by
    change c + W (t • lastUnit k) ∈ K
    change c + U.symm (A (R (t • lastUnit k))) ∈ K
    rw [map_smul, hR, show t • v = X by simp [v, smul_smul, ht0.ne']]
    change c + U.symm (A (A.symm (U (x - c)))) ∈ K
    rw [A.apply_symm_apply, U.symm_apply_apply, show c + (x - c) = x by abel]
    exact hx
  obtain ⟨D, p, hd, hD⟩ := ellipsoid_of_long_spike hconv hclosed hball ht' htip
  have hfit : (fun z => (c + W p) + (D.trans W) z) '' B ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hD ⟨z, hz, rfl⟩
    change c + W (p + D z) ∈ K at h
    change c + W p + W (D z) ∈ K
    simpa only [map_add, add_assoc] using h
  have hvol := hmax (D.trans W) (c + W p) hfit
  change volume ((fun z => (c + W p) + (D.trans W) z) '' B) ≤ volume E at hvol
  have hfin : volume E ≠ ∞ :=
    ((lt_of_le_of_lt (measure_mono hin) hK.1.measure_lt_top) : volume E < ∞).ne
  have hreal := ENNReal.toReal_mono hfin hvol
  change volume.real ((fun z => (c + W p) + (D.trans W) z) '' B) ≤ volume.real E at hreal
  rw [hE, affine_unitBall_volume, affine_unitBall_volume] at hreal
  change |(W.toLinearMap.comp D.toLinearMap).det| * unitVolume (k + 1) ≤ _ at hreal
  rw [LinearMap.det_comp, abs_mul] at hreal
  have hpos := mul_pos (abs_pos.mpr W.isUnit_det'.ne_zero) (unitVolume_pos (k + 1))
  have hstrict := mul_lt_mul_of_pos_right hd hpos
  nlinarith only [hstrict, hreal]

/-- All geometric inputs for the lower slicing estimate follow from the defining
maximality of the given ellipsoid. The actual charts use its center and axes. -/
theorem exists_haar_geometry_of_johnAxes {m : ℕ} {K : Set (Space (m + 2))}
    {a : Fin (m + 2) → ℝ} (hK : FullBody K) (hJ : JohnAxes K a) :
    ∃ (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2))
      (G : HaarSectionGeometry K a), G.chart = haarPlaneChart c U := by
  obtain ⟨hord, ha, c, U, hin, hmax⟩ := hJ
  have hout (x : Space (m + 2)) (hx : x ∈ K) :
      ‖(baseEquiv a ha).symm (U (x - c))‖ ≤ (m : ℝ) + 2 := by
    convert john_enclosure_of_maximality (k := m + 1) hK a ha c U hin hmax x hx using 1;
      push_cast; ring
  exact ⟨c, U, haarSectionGeometryOfEnclosure hK a ha hord c U hin hout, rfl⟩

/-- The sharp lower estimate is reduced to the planar theorem and coarea in
orthogonal frame charts, with no body-dependent section estimates left as
hypotheses. -/
theorem sharpLower_of_haarPlaneCoarea (hplane : PlanarWidthEstimate (1 / 10 ^ 700))
    (hco : ∀ (m : ℕ) (K B : Set (Space (m + 2))) (c : Space (m + 2))
      (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)), FullBody K → Rectifiable (m + 1) B →
        BlocksLines K B → hmeasure (m + 1) B ≠ ∞ →
          Nonempty (FixedBodyCoarea (orthogonalHaar (m + 2)) (haarPlaneChart c U) K B)) :
    SharpLowerClaim := by
  apply sharpLower_of_haar_geometry_and_coarea hplane
  intro m K a hK hJ
  obtain ⟨c, U, G, hchart⟩ := exists_haar_geometry_of_johnAxes hK hJ
  refine ⟨G,?_⟩
  intro B hr hb hf
  rw [hchart]
  exact hco m K B c U hK hr hb hf

end OpaqueSets
