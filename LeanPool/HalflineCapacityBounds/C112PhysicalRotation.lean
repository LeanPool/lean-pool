/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalProjections
public import LeanPool.HalflineCapacityBounds.C112PhysicalDilation
public import LeanPool.HalflineCapacityBounds.C112MetaplecticGaussian

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite
open C112

theorem momentumScale_pos : 0 < momentumScale := by unfold momentumScale; positivity

/-- The scalar in the position coordinate of the rotated Fourier transform. -/
def outputScale (τ : ℝ) : ℝ := -(τ * momentumScale) / (Real.pi * Real.sqrt 3)

theorem outputScale_mul (τ y : ℝ) :
    outputScale τ * y = rotatedFourierCoordinate τ y := by
  unfold outputScale rotatedFourierCoordinate
  ring

theorem outputScale_ne_zero (τ : ℝ) (hτ : τ ^ 2 = 1) : outputScale τ ≠ 0 := by
  have h : τ ≠ 0 := by intro e; simp [e] at hτ
  have hp : (Real.pi * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h momentumScale_pos.ne')) hp

/-- The laboratory input orbital from the x′ oscillator orbital. -/
def inputScale : FullLine ≃ₗᵢ[ℂ] FullLine := dilation momentumScale momentumScale_pos.ne'

/-- Conversion of the inverse-Fourier coordinate to x′, including the
quadratic output phase which leaves every position cut invariant. -/
def outputFrame (τ : ℝ) (hτ : τ ^ 2 = 1) : FullLine ≃ₗᵢ[ℂ] FullLine :=
  (dilation (outputScale τ) (outputScale_ne_zero τ hτ)).trans
    (freeEvolution (τ / (2 * Real.sqrt 3)))

/-- The literal two endpoint metaplectic operators in x′ coordinates. -/
def rotation (τ : ℝ) (hτ : τ ^ 2 = 1) : FullLine ≃ₗᵢ[ℂ] FullLine :=
  (inputScale.trans ((freeEvolution τ).trans (Lp.fourierTransformₗᵢ ℝ ℂ).symm)).trans
    (outputFrame τ hτ)

theorem outputFrame_apply_ae (τ : ℝ) (hτ : τ ^ 2 = 1) (f : FullLine) :
    outputFrame τ hτ f =ᵐ[volume] fun y =>
      freePhase (τ / (2 * Real.sqrt 3)) y * (Real.sqrt |outputScale τ| : ℂ) *
        f (rotatedFourierCoordinate τ y) := by
  let D := dilation (outputScale τ) (outputScale_ne_zero τ hτ)
  filter_upwards [freePropagation_apply_ae (τ / (2 * Real.sqrt 3)) (D f),
    dilation_apply (outputScale τ) (outputScale_ne_zero τ hτ) f] with y h₁ h₂
  change freePropagation (τ / (2 * Real.sqrt 3)) (D f) y = _
  change D f y = _ at h₂
  rw [h₁, h₂, outputScale_mul, mul_assoc]

private theorem outputFrame_intertwines (τ : ℝ) (hτ : τ ^ 2 = 1) (s : Set ℝ)
    (hs : MeasurableSet s) (hcut : ∀ y : ℝ, rotatedFourierCoordinate τ y ∈ s ↔ 0 < y)
    (f : FullLine) :
    positiveMomentum (outputFrame τ hτ f) =
      outputFrame τ hτ (lineCut s hs f) := by
  apply Lp.ext
  have hc := (scale_quasiMeasurePreserving (outputScale_ne_zero τ hτ)).ae_eq_comp
    (lineCut_apply_ae s hs f)
  filter_upwards [outputFrame_apply_ae τ hτ f, outputFrame_apply_ae τ hτ (lineCut s hs f),
    lineCut_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi (outputFrame τ hτ f), hc]
    with y hf hg hp hcutf
  change lineCut (Ioi (0 : ℝ)) measurableSet_Ioi (outputFrame τ hτ f) y =
    outputFrame τ hτ (lineCut s hs f) y
  change lineCut s hs f (outputScale τ * y) = (s.indicator (fun z => f z)) (outputScale τ * y)
    at hcutf
  rw [outputScale_mul] at hcutf
  rw [hp, hg, hcutf]
  by_cases h : 0 < y
  · simp [h, (hcut y).2 h, hf]
  · have h' : rotatedFourierCoordinate τ y ∉ s := fun hh => h ((hcut y).1 hh)
    simp [h, h']

/-- Pull the actual endpoint cut into oscillator coordinates and conjugate
the positive-coordinate projection by the literal metaplectic unitary. -/
theorem endpoint_cut_conjugation (τ : ℝ) (hτ : τ ^ 2 = 1) (s : Set ℝ)
    (hs : MeasurableSet s) (hcut : ∀ y : ℝ, rotatedFourierCoordinate τ y ∈ s ↔ 0 < y)
    (f g : FullLine) :
    ⟪rotation τ hτ f, positiveMomentum (rotation τ hτ g)⟫_ℂ =
      ⟪positionAt τ (inputScale f), lineCut s hs (positionAt τ (inputScale g))⟫_ℂ := by
  change ⟪outputFrame τ hτ (positionAt τ (inputScale f)),
    positiveMomentum (outputFrame τ hτ (positionAt τ (inputScale g)))⟫_ℂ = _
  rw [outputFrame_intertwines τ hτ s hs hcut, LinearIsometryEquiv.inner_map_map]

private lemma position_inner_projection (τ : ℝ) (f g : FullLine) :
    ⟪positionAt τ f, lineCut (Iio (0 : ℝ)) measurableSet_Iio (positionAt τ g)⟫_ℂ =
      ⟪f, leftProjectionAt τ g⟫_ℂ := by
  change _ = ⟪f, (positionAt τ).adjoint (lineCut (Iio (0 : ℝ)) measurableSet_Iio (positionAt τ
    g))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]

theorem endpoint_forward_conjugation (f g : FullLine) :
    ⟪rotation 1 (by norm_num) f, positiveMomentum (rotation 1 (by norm_num) g)⟫_ℂ =
      ⟪inputScale f, leftProjectionAt 1 (inputScale g)⟫_ℂ := by
  rw [endpoint_cut_conjugation 1 (by norm_num) (Iio (0 : ℝ)) measurableSet_Iio
    rotatedFourierCoordinate_forward_left, position_inner_projection]

theorem endpoint_backward_conjugation (f g : FullLine) :
    ⟪rotation (-1) (by norm_num) f, positiveMomentum (rotation (-1) (by norm_num) g)⟫_ℂ =
      ⟪inputScale f, (1 - leftProjectionAt (-1)) (inputScale g)⟫_ℂ := by
  rw [endpoint_cut_conjugation (-1) (by norm_num) (Ioi (0 : ℝ)) measurableSet_Ioi
    rotatedFourierCoordinate_backward_right]
  change ⟪positionAt (-1) (inputScale f), positiveMomentum (positionAt (-1) (inputScale g))⟫_ℂ = _
  have he : positiveMomentum = 1 - lineCut (Iio (0 : ℝ)) measurableSet_Iio :=
    eq_sub_of_add_eq positiveMomentum_add_negativeMomentum
  rw [he]
  simp only [sub_apply, one_apply_eq_self, inner_sub_right,
    position_inner_projection]
  congr 1
  rw [positionAt_eq_isometry]
  exact LinearIsometryEquiv.inner_map_map _ _ _


end C112.Hermite
