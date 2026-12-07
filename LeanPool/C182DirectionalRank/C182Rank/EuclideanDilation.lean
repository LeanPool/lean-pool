/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.PhysicalFeatureExhaustion
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The planar occupied-space Jacobian and the precise conversion between the
cyclic Fourier phase and the archive's positive angular Fourier phase. -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace C182Rank

theorem cyclic_wave_change {d : ℕ} {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] D) {R : ℝ} (hR : 0 < R) {Q : Set D}
    (hQ : MeasurableSet Q) (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ ξ in Q, Complex.exp (((2 * Real.pi * ⟪ξ, e x - e y⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
      (((R / (2 * Real.pi)) ^ d : ℝ) : ℂ) *
      ∫ p in (fun p => (R / (2 * Real.pi)) • e p) ⁻¹' Q,
        Complex.exp (((R * ⟪p, x - y⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
  let a := R / (2 * Real.pi)
  have ha : 0 < a := div_pos hR (by positivity)
  let f (ξ : D) : ℂ := Q.indicator
    (fun ζ => Complex.exp (((2 * Real.pi * ⟪ζ, e x - e y⟫_ℝ : ℝ) : ℂ) * Complex.I)) ξ
  let P : Set (EuclideanSpace ℝ (Fin d)) := (fun p => a • e p) ⁻¹' Q
  have hP : MeasurableSet P := hQ.preimage (e.continuous.const_smul a).measurable
  have he (p : EuclideanSpace ℝ (Fin d)) :
      f (e (a • p)) = P.indicator
        (fun p => Complex.exp (((R * ⟪p, x - y⟫_ℝ : ℝ) : ℂ) * Complex.I)) p := by
    have fact : 2 * Real.pi * a = R := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
    by_cases hp : p ∈ P
    · have h' : e (a • p) ∈ Q := by simpa only [P, mem_preimage, map_smul] using hp
      dsimp only [f]
      rw [indicator_of_mem h', indicator_of_mem hp]
      congr 3
      rw [← map_sub, map_smul, real_inner_smul_left, e.inner_map_map, ← mul_assoc, fact]
    · have h' : e (a • p) ∉ Q := by simpa only [P, mem_preimage, map_smul] using hp
      dsimp only [f]
      rw [indicator_of_notMem h', indicator_of_notMem hp]
  have jac := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (f ∘ e) a (hR := ha.le)
  rw [finrank_euclideanSpace_fin] at jac
  have hj : (∫ p : EuclideanSpace ℝ (Fin d), (f ∘ e) (a • p)) =
      (a ^ d)⁻¹ • ∫ ξ : D, f ξ := by
    exact jac.trans (congrArg ((a ^ d)⁻¹ • ·)
      (e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv) f))
  have hpull : (∫ p : EuclideanSpace ℝ (Fin d), (f ∘ e) (a • p)) =
      ∫ p in P, Complex.exp (((R * ⟪p, x - y⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_indicator hP]
    exact integral_congr_ae (Filter.Eventually.of_forall he)
  rw [hpull] at hj
  rw [← integral_indicator hQ]
  change (∫ ξ : D, f ξ) = ((a ^ d : ℝ) : ℂ) * _
  rw [hj, ← Complex.real_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]

end C182Rank
