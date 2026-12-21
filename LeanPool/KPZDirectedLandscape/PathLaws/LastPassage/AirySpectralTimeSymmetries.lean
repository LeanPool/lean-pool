/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright 2026 Yuchen Liao
SPDX-License-Identifier: Apache-2.0
The translation argument adapts the public Liao snapshot pinned at
f8bbc66a5d513a59247c13ac9effc37bc0d7af61; see
docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt.
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryKernelGaussianComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-! # Airy spectral time symmetries -/

@[expose] public section

namespace PathLaws
open MeasureTheory Set
noncomputable section

/-- The literal physical Airy contour used in the pinned Liao spectral kernel. -/
def physicalAiryProfile (u : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ s : ℝ,
  (Complex.exp ((1 + (s : ℂ) * Complex.I)^3 / 3 -
    (u : ℂ) * (1 + (s : ℂ) * Complex.I))).re

/-- The literal stationary Airy kernel uses the occupied branch for nonpositive
separation and the negative energy branch for positive separation. -/
def physicalAirySpectralKernel (d u v : ℝ) : ℝ :=
  if 0 < d then
    -(∫ z in Iio (0 : ℝ), Real.exp (d*z) * physicalAiryProfile (u+z) * physicalAiryProfile (v+z))
  else
    ∫ z in Ioi (0 : ℝ), Real.exp (d*z) * physicalAiryProfile (u+z) * physicalAiryProfile (v+z)

/-- The contour and selected-branch integrability certificate. Its inputs are
the local `physicalAirySpectralKernel` strict clock branch and
`physicalAiryProfile`, together with accepted
`physical_airyContour_nonpositive_clock`, `physical_airyContour_positive_clock`,
and `airyContour_integrable` declarations from `AiryGaussianComplement`. -/
theorem physicalAirySpectralKernel_integrability (d u v : ℝ) :
    (∀ w : ℝ, Integrable (fun s : ℝ =>
      (Complex.exp ((1 + (s : ℂ) * Complex.I)^3 / 3 -
        (w : ℂ) * (1 + (s : ℂ) * Complex.I))).re)) ∧
    (if 0 < d then
      IntegrableOn (fun z : ℝ => Real.exp (d*z) * physicalAiryProfile (u+z) *
        physicalAiryProfile (v+z)) (Iio 0)
    else
      IntegrableOn (fun z : ℝ => Real.exp (d*z) * physicalAiryProfile (u+z) *
        physicalAiryProfile (v+z)) (Ioi 0)) := by
  constructor
  · exact airyContour_integrable
  · by_cases hd : 0 < d
    · simp only [ite_eq_left hd]
      simpa [physicalAiryProfile] using
        (physical_airyContour_positive_clock hd u v).2.2.1
    · simp only [ite_eq_right hd]
      have h := physical_airyContour_nonpositive_clock (le_of_not_gt hd) u v
      simpa [physicalAiryProfile] using h.2.2.1

/-- Translation of all clocks leaves the finite spectral determinant unchanged.
This is the common clock shift cancellation of pinned Liao
`RecenteringAiryStationarity.extendedKernel_translate`. -/
theorem physicalAirySpectralDeterminant_clock_translation {n : ℕ}
    (t x : Fin n → ℝ) (c : ℝ) :
    (Matrix.of fun i j : Fin n =>
      physicalAirySpectralKernel ((t j+c) - (t i+c)) (x i) (x j)).det =
    (Matrix.of fun i j : Fin n =>
      physicalAirySpectralKernel (t j - t i) (x i) (x j)).det := by
  -- Entrywise cancellation makes the shifted matrix equal to the original one.
  have hMatrix : (Matrix.of fun i j : Fin n =>
      physicalAirySpectralKernel ((t j+c) - (t i+c)) (x i) (x j)) =
      Matrix.of fun i j : Fin n =>
      physicalAirySpectralKernel (t j - t i) (x i) (x j) := by
    ext i j
    ring_nf
  -- Determinants respect equality of matrices.
  exact congrArg Matrix.det hMatrix

/-- The reflected determinant identity in the arbitrary-profile form of pinned
Liao `AiryKernel.extendedKernel`, providing the reflection determinant
ingredient used in DOV L:reverseW. -/
theorem airy_spectral_determinant_time_reflection (A : ℝ → ℝ) {n : ℕ}
    (t x : Fin n → ℝ) :
    let K := fun d u v : ℝ =>
      if 0 < d then -(∫ z in Iio (0 : ℝ), Real.exp (d*z) * A (u+z) * A (v+z))
      else ∫ z in Ioi (0 : ℝ), Real.exp (d*z) * A (u+z) * A (v+z)
    (Matrix.of fun i j : Fin n => K (-t j - (-t i)) (x i) (x j)).det =
      (Matrix.of fun i j : Fin n => K (t j - t i) (x i) (x j)).det := by
  dsimp
  let K := fun d u v : ℝ =>
    if 0 < d then -(∫ z in Iio (0 : ℝ), Real.exp (d*z) * A (u+z) * A (v+z))
    else ∫ z in Ioi (0 : ℝ), Real.exp (d*z) * A (u+z) * A (v+z)
  have hentry (i j : Fin n) : K (-t j - (-t i)) (x i) (x j) =
      K (t i - t j) (x j) (x i) := by
    dsimp [K]
    -- Reflection gives exactly the reversed signed clock difference.
    have hd : -t j - (-t i) = t i - t j := by ring
    rw [hd]
    by_cases h : 0 < t i - t j
    · simp only [ite_eq_left h]
      have hEq : (fun z : ℝ => Real.exp ((t i - t j)*z) * A (x i+z) * A (x j+z)) =ᵐ[volume.restrict
        (Iio 0)]
          (fun z : ℝ => Real.exp ((t i - t j)*z) * A (x j+z) * A (x i+z)) := by
        filter_upwards [] with z
        ring
      have hIntegral := integral_congr_ae hEq
      exact congrArg (fun y : ℝ => -y) hIntegral
    · simp only [ite_eq_right h]
      -- The nonpositive branch includes the tie at zero.
      have hEq : (fun z : ℝ => Real.exp ((t i - t j)*z) * A (x i+z) * A (x j+z)) =ᵐ[volume.restrict
        (Ioi 0)]
          (fun z : ℝ => Real.exp ((t i - t j)*z) * A (x j+z) * A (x i+z)) := by
        filter_upwards [] with z
        ring
      exact integral_congr_ae hEq
  let M := Matrix.of fun i j : Fin n => K (-t j - (-t i)) (x i) (x j)
  let N := Matrix.of fun i j : Fin n => K (t j - t i) (x i) (x j)
  have hMN : M = N.transpose := by
    -- Entry extensionality identifies reflection with transposition.
    ext i j
    change K (-t j - (-t i)) (x i) (x j) = K (t i - t j) (x j) (x i)
    exact hentry i j
  change M.det = N.det
  rw [hMN, Matrix.det_transpose]

/-- Specialization of the arbitrary-profile reflection identity to the
physical Airy profile. Source: pinned Liao `AiryKernel.extendedKernel` and
DOV L:reverseW. -/
theorem physicalAirySpectralDeterminant_time_reflection {n : ℕ}
    (t x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n =>
      physicalAirySpectralKernel ((-t j) - (-t i)) (x i) (x j)).det =
    (Matrix.of fun i j : Fin n =>
      physicalAirySpectralKernel (t j - t i) (x i) (x j)).det := by
  simpa [physicalAirySpectralKernel, physicalAiryProfile] using
    (airy_spectral_determinant_time_reflection physicalAiryProfile t x)


end
end PathLaws
