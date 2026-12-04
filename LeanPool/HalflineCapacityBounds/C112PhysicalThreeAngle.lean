/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalRotationEigen
public import LeanPool.HalflineCapacityBounds.C112RotationPhaseAngles

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite
open C112

/-- The physical positive-momentum cut is carried by the same positive
coordinate cut under the actual x′ change of variable. -/
theorem inputScale_positiveMoment (f : FullLine) :
    positiveMomentum (inputScale f) = inputScale (positiveMomentum f) := by
  apply Lp.ext
  have hc := (scale_quasiMeasurePreserving momentumScale_pos.ne').ae_eq_comp
    (lineCut_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi f)
  filter_upwards [lineCut_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi (inputScale f),
    dilation_apply momentumScale momentumScale_pos.ne' f,
    dilation_apply momentumScale momentumScale_pos.ne' (positiveMomentum f), hc]
    with u h₁ h₂ h₃ h₄
  change lineCut (Ioi (0 : ℝ)) measurableSet_Ioi (inputScale f) u =
    inputScale (positiveMomentum f) u
  change inputScale f u = _ at h₂
  change inputScale (positiveMomentum f) u = _ at h₃
  change positiveMomentum f (momentumScale * u) =
    (Ioi (0 : ℝ)).indicator (fun x => f x) (momentumScale * u) at h₄
  rw [h₁, h₃, h₄]
  have he : 0 < momentumScale * u ↔ 0 < u := mul_pos_iff_of_pos_left momentumScale_pos
  by_cases h : 0 < u
  · simp [h, he.mpr h, h₂]
  · simp [h, mt he.mp h]

/-- Twice the actual positive cut is the identity plus the actual sign. -/
theorem twice_positiveMomentum (f : FullLine) :
    (2 : ℂ) • positiveMomentum f = f + spatialSign f := by
  apply Lp.ext
  filter_upwards [lineCut_apply_ae (Ioi (0 : ℝ)) measurableSet_Ioi f,
    spatialSign_apply_ae f, Lp.coeFn_smul (2 : ℂ) (positiveMomentum f),
    Lp.coeFn_add f (spatialSign f)] with x h₁ h₂ h₃ h₄
  rw [h₃, h₄]
  change (2 : ℂ) * positiveMomentum f x = f x + spatialSign f x
  change positiveMomentum f x = _ at h₁
  rw [h₁, h₂]
  by_cases h : 0 < x
  · simp [signMultiplier, h, two_mul]
  · simp [signMultiplier, h]

/-- The sharp cut matrix is the sum of the identity and the actual sign
matrix, with the manuscript’s factor one-half. -/
theorem positiveMomentum_orbital_inner (m n : ℕ) :
    2 * ⟪orbital m, positiveMomentum (orbital n)⟫_ℂ =
      ⟪orbital m, orbital n⟫_ℂ + ⟪orbital m, spatialSign (orbital n)⟫_ℂ := by
  rw [← inner_smul_right, twice_positiveMomentum, inner_add_right]

private lemma orbital_inner_self (n : ℕ) : ⟪orbital n, orbital n⟫_ℂ = 1 := by
  have ha : orbital n =ᵐ[volume] fun x => (mode n x : ℂ) := by
    unfold orbital
    apply MemLp.coeFn_toLp
  rw [L2.inner_def, ← Complex.ofReal_one, ← mode_normalized n, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, pow_two]

theorem rotationScalar_unit (τ : ℝ) (hτ : τ ^ 2 = 1) :
    conj (rotationScalar τ) * rotationScalar τ = 1 := by
  have h := congrArg (fun v : FullLine => ⟪v,v⟫_ℂ) (rotation_orbital τ hτ 0)
  simp only [LinearIsometryEquiv.inner_map_map, pow_zero, mul_one, orbital_inner_self,
    inner_smul_left, inner_smul_right] at h
  simpa only [mul_comm] using h.symm

private theorem rotation_coefficient (τ : ℝ) (hτ : τ ^ 2 = 1) (m n : ℕ) :
    ⟪rotation τ hτ (orbital m), positiveMomentum (rotation τ hτ (orbital n))⟫_ℂ =
      (conj (phase τ) ^ m * phase τ ^ n) * ⟪orbital m, positiveMomentum (orbital n)⟫_ℂ := by
  rw [rotation_orbital τ hτ m, rotation_orbital τ hτ n, map_smul,
    inner_smul_left, inner_smul_right, map_mul, map_pow]
  have h := rotationScalar_unit τ hτ
  linear_combination (conj (phase τ) ^ m * phase τ ^ n *
    ⟪orbital m, positiveMomentum (orbital n)⟫_ℂ) * h

/-- The exact matrix of the actual corrected observable in the Hermite
coordinate. The spectral phase comes from the physical free propagator. -/
theorem correctedBackflow_hermite_matrix (m n : ℕ) :
    ⟪inputScale (orbital m), correctedBackflow (inputScale (orbital n))⟫_ℂ =
      (1 + conj (phase 1) ^ m * phase 1 ^ n + conj (phase (-1)) ^ m * phase (-1) ^ n) *
        ⟪orbital m, positiveMomentum (orbital n)⟫_ℂ - 2*⟪orbital m, orbital n⟫_ℂ := by
  rw [correctedBackflow_eq_sum_physical_cuts]
  change ⟪inputScale (orbital m), positiveMomentum (inputScale (orbital n)) +
    leftProjectionAt 1 (inputScale (orbital n)) +
      (1 - leftProjectionAt (-1)) (inputScale (orbital n)) -
      (2 : ℕ) • inputScale (orbital n)⟫_ℂ = _
  rw [two_nsmul, inner_sub_right, inner_add_right, inner_add_right, inner_add_right,
    inputScale_positiveMoment, LinearIsometryEquiv.inner_map_map,
    ← endpoint_forward_conjugation, ← endpoint_backward_conjugation,
    rotation_coefficient, rotation_coefficient, LinearIsometryEquiv.inner_map_map]
  ring


end C112.Hermite
