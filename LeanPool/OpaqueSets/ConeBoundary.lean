/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConeCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Boundary points and base volume for the stretched solid cone. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

theorem compact_unitSolidCone (k : ℕ) : IsCompact (unitSolidCone (Space k)) := by
  have hc : IsClosed (unitSolidCone (Space k)) :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.norm.add continuous_snd) continuous_const)
  apply (isCompact_closedBall (0 : Space k × ℝ) 2).of_isClosed_subset hc
  rintro ⟨x, z⟩ ⟨hz, hxz⟩
  change dist (x, z) 0 ≤ 2
  rw [dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_of_nonneg hz]
  constructor <;> linarith [norm_nonneg x]

theorem full_stretchedCone {k : ℕ} (T : (Space k × ℝ) ≃ₗ[ℝ] Space (k + 1)) :
    FullBody (T '' unitSolidCone (Space k)) := by
  let e := T.toContinuousLinearEquiv.toHomeomorph
  refine ⟨(compact_unitSolidCone k).image e.continuous, ?_, ?_⟩
  · refine Convex.linear_image ?_ (T : (Space k × ℝ) →ₗ[ℝ] Space (k + 1))
    rintro x ⟨hx₀, hx⟩ y ⟨hy₀, hy⟩ a b ha hb hab
    change 0 ≤ a * x.2 + b * y.2 ∧ ‖a • x.1 + b • y.1‖ + (a * x.2 + b * y.2) ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀), ?_⟩
    have ht := norm_add_le (a • x.1) (b • y.1)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at ht
    nlinarith only [ht, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hab]
  · let U := {p : Space k × ℝ | 0 < p.2 ∧ ‖p.1‖ + p.2 < 1}
    have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.norm.add continuous_snd) continuous_const)
    have hsub : U ⊆ unitSolidCone (Space k) := fun _ hp => ⟨hp.1.le, hp.2.le⟩
    have hi : e '' U ⊆ interior (T '' unitSolidCone (Space k)) :=
      interior_maximal (Set.image_mono hsub) (e.isOpenMap U hU)
    exact ⟨_, hi ⟨(0, (1 / 2 : ℝ)), by norm_num [U], rfl⟩⟩

/-- Both sides of the boundary, including base-plane and apex contacts. -/
theorem unitCone_boundary_points {k : ℕ} {x : Space k} {z : ℝ}
    (hz : 0 ≤ z) (hx : ‖x‖ + z ≤ 1) (h : z = 0 ∨ ‖x‖ + z = 1) :
    (x, z) ∈ frontier (unitSolidCone (Space k)) := by
  refine ⟨subset_closure ⟨hz, hx⟩, ?_⟩
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
  have step (v : ℝ) (hv : |v| < ε) : (x, z + v) ∈ unitSolidCone (Space k) := by
    apply interior_subset (hball ?_)
    change max (dist x x) (dist (z + v) z) < ε
    simpa [Real.dist_eq, max_lt_iff, hε] using hv
  rcases h with h | h
  · have ht := (step (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)).1
    change 0 ≤ z + -(ε / 2) at ht
    linarith
  · have ht := (step (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)).2
    change ‖x‖ + (z + ε / 2) ≤ 1 at ht
    linarith

theorem det_baseEquiv {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) :
    LinearMap.det (baseEquiv w hw).toLinearMap = ∏ i, w i := by
  classical
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hm : LinearMap.toMatrix b.toBasis b.toBasis (baseEquiv w hw).toLinearMap =
      Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    change w i * ((b.toBasis j) i) = Matrix.diagonal w i j
    rw [b.coe_toBasis]
    by_cases h : i = j
    · subst j
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, h]
  rw [hm, Matrix.det_diagonal]

/-- The ratio between the volumes before and after a horizontal diagonal stretch. -/
theorem baseEquiv_volume {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (D : Set (Space k)) :
    volume (baseEquiv w hw '' D) = ENNReal.ofReal (∏ i, w i) * volume D := by
  change volume ((baseEquiv w hw).toLinearMap '' D) = _
  rw [Measure.addHaar_image_linearMap, det_baseEquiv, abs_of_pos (Finset.prod_pos fun i _ => hw i)]

end OpaqueSets
