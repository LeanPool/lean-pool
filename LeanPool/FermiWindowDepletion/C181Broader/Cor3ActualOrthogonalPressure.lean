/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualApertureExchange
import all LeanPool.C182DirectionalRank.Fredholm.OrderedGram
import all LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Orthogonal covariance of the original angular experiment and pressure -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Pointwise InnerProductSpace
namespace C181Broader
open PhysicalKernelDeterminant C182Fredholm

/-- Simultaneously rotating the angular sea and the two spatial
arguments preserves the original kernel, with its exact Haar factor. -/
theorem cor3_actual_angular_kernel_orthogonal {d : ℕ}
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (F : Set (PhysicalSpace d))
    (x y : PhysicalSpace d) :
    eq10AngularCountKernel (Q '' F) (Q x) (Q y) = eq10AngularCountKernel F x y := by
  let φ (p : PhysicalSpace d) := Complex.exp (↑(inner ℝ p (Q x-Q y)) * Complex.I)
  have hV := Q.measurePreserving.setIntegral_image_emb Q.toMeasurableEquiv.measurableEmbedding φ F
  change ((2 * Real.pi)^d)⁻¹ • (∫ p in Q '' F, φ p) =
    ((2 * Real.pi)^d)⁻¹ • (∫ p in F, Complex.exp (↑(inner ℝ p (x-y)) * Complex.I))
  rw [hV]
  simp only [φ, ← map_sub, Q.inner_map_map]

/-- Simultaneously rotating the two genuine bodies preserves the exact
finite ordered Fredholm angular series at every scalar field z. -/
theorem cor3_actual_angular_series_orthogonal {d : ℕ}
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (A F : Set (PhysicalSpace d)) (z : ℝ) :
    eq10AngularSeries (Q '' F) (Q '' A) z = eq10AngularSeries F A z := by
  classical
  unfold eq10AngularSeries
  apply tsum_congr
  intro n
  congr 1
  unfold coefficient
  congr 1
  let E := MeasurableEquiv.piCongrRight (fun _ : Fin n => Q.toMeasurableEquiv)
  have hq : MeasurePreserving Q (volume.restrict A) (volume.restrict (Q '' A)) :=
    Q.measurePreserving.restrict_image_emb Q.toMeasurableEquiv.measurableEmbedding A
  have hE : MeasurePreserving E
      (Measure.pi (fun _ : Fin n => volume.restrict A))
      (Measure.pi (fun _ : Fin n => volume.restrict (Q '' A))) :=
    measurePreserving_pi _ _ (fun _ ↦ hq)
  let f (p : Fin n → PhysicalSpace d) :=
    ((Matrix.of fun i j : Fin n => eq10AngularCountKernel (Q '' F) (p i) (p j)).det).re
  have he := hE.integral_comp' f
  change (∫ p, f p ∂Measure.pi (fun _ : Fin n => volume.restrict (Q '' A))) = _
  rw [← he]
  apply integral_congr_ae
  apply ae_of_all _
  intro p
  change ((Matrix.of fun i j : Fin n => eq10AngularCountKernel (Q '' F) (Q (p i)) (Q (p
    j))).det).re = _
  simp only [cor3_actual_angular_kernel_orthogonal]
  rfl

/-- The simultaneous orthogonal image of the physical aperture/sea
pair has the identical original all-real-radius pressure. -/
theorem cor3_actual_pressure_orthogonal {d : ℕ}
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (A F : Set (PhysicalSpace d)) (u : ℝ) :
    cor3ActualPressure (Q '' A) (Q '' F) u = cor3ActualPressure A F u := by
  unfold cor3ActualPressure
  congr 1
  funext R
  have hr : R • (Q '' A) = Q '' (R • A) := by
    change (fun x : PhysicalSpace d => R • x) '' (Q '' A) =
      Q '' ((fun x : PhysicalSpace d => R • x) '' A)
    rw [image_image, image_image]
    exact image_congr (fun x _ ↦ (Q.map_smul R x).symm)
  rw [hr, cor3_actual_angular_series_orthogonal]

/-- An orthogonal equivalence fixes the actual origin-centered
spherical sea as a set. -/
theorem cor3_orthogonal_preserves_spherical_sea {d : ℕ}
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (r : ℝ) :
    Q '' Metric.closedBall 0 r = Metric.closedBall 0 r := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Q.norm_map] using hx
  · intro hp
    refine ⟨Q.symm p, ?_, Q.apply_symm_apply p⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Q.symm.norm_map] using hp

/-- At a fixed spherical sea the original pressure is invariant under
orthogonal changes of the spatial body alone. -/
theorem cor3_actual_spherical_sea_pressure_orthogonal {d : ℕ}
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (A : Set (PhysicalSpace d)) (r u : ℝ) :
    cor3ActualPressure (Q '' A) (Metric.closedBall 0 r) u =
      cor3ActualPressure A (Metric.closedBall 0 r) u := by
  have h := cor3_actual_pressure_orthogonal Q A (Metric.closedBall 0 r) u
  rw [cor3_orthogonal_preserves_spherical_sea] at h
  exact h

end C181Broader
