/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualDetOneOrientationContinuation
public import LeanPool.C179Clock.C179Cover.ActualComparisonTranslatedDiagonalWords
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual E2 Four Port Calibration. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The special-linear matrix carrying the base point of the upper half-plane to the given
port. -/
def c179PhysicalPortGL (z : ℍ) : A62U5.Deck.RGL :=
  Matrix.SpecialLinearGroup.mapGL ℝ z.toSL2R

/-- The projective action carrying the upper-half-plane base point to the given port. -/
def c179PhysicalPortPGL (z : ℍ) : PGL(2, ℝ) :=
  ProjGenLinGroup.mk (c179PhysicalPortGL z)

theorem c179_physical_port_GL_det (z : ℍ) : (c179PhysicalPortGL z).det.val = 1 := by
  change ((Matrix.SpecialLinearGroup.mapGL ℝ z.toSL2R).det : ℝ) = 1
  simp only [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one]

theorem c179_physical_port_PGL_smul_i (z : ℍ) :
    c179PhysicalPortPGL z • UpperHalfPlane.I = z := by
  rw [c179PhysicalPortPGL, pglMk_smul]
  change (Matrix.SpecialLinearGroup.mapGL ℝ z.toSL2R) • UpperHalfPlane.I = z
  exact UpperHalfPlane.toSL2R_smul_I z

theorem c179_futurePort_i : futurePort UpperHalfPlane.I = ![1, 0, 0] := by
  funext k
  fin_cases k <;>
    norm_num [futurePort, UpperHalfPlane.I, UpperHalfPlane.re, UpperHalfPlane.im]

theorem c179_coverScalar_on_i (X : CoverMatrix) :
    coverScalar UpperHalfPlane.I UpperHalfPlane.I X = X 0 0 := by
  rw [coverScalar, c179_futurePort_i]
  simp [lorentzPair, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]

private theorem c179_actual_lorentz_inverse_exchange (p : PGL(2, ℝ)) (x y : CoverVector) :
    lorentzPair x ((actualDeckMatrix p⁻¹).mulVec y) =
      lorentzPair ((actualDeckMatrix p).mulVec x) y := by
  have h := c179_actual_individual_deck_lorentz p x ((actualDeckMatrix p⁻¹).mulVec y)
  rw [Matrix.mulVec_mulVec, ← actual_deck_mul, mul_inv_cancel, actual_deck_one,
    Matrix.one_mulVec] at h
  exact h.symm

theorem c179_coverScalar_recenter_actual (u v : ℍ) (X : CoverMatrix) :
    (actualDeckMatrix (c179PhysicalPortPGL u)⁻¹ * X *
      actualDeckMatrix (c179PhysicalPortPGL v)) 0 0 = coverScalar u v X := by
  rw [← c179_coverScalar_on_i (actualDeckMatrix (c179PhysicalPortPGL u)⁻¹ * X *
    actualDeckMatrix (c179PhysicalPortPGL v))]
  simp only [coverScalar, ← Matrix.mulVec_mulVec]
  rw [c179_actual_lorentz_inverse_exchange, actual_deck_intertwines, actual_deck_intertwines,
    c179_physical_port_PGL_smul_i, c179_physical_port_PGL_smul_i]

/-- The real-linear comparison expressed in the four physical port frames. -/
def c179E2CalibratedComparison (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (u v u' v' : ℍ) : CoverMatrix →ₗ[ℝ] CoverMatrix :=
  (c179TranslatedComparison LinearMap.id (c179PhysicalPortPGL u)⁻¹
    (c179PhysicalPortPGL v)).comp
    (c179TranslatedComparison T (c179PhysicalPortPGL u') (c179PhysicalPortPGL v')⁻¹)

theorem c179_E2_calibrated_at_matrix (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (u v u' v' : ℍ) (X : CoverMatrix) :
    c179E2CalibratedComparison T u v u' v' X =
      actualDeckMatrix (c179PhysicalPortPGL u)⁻¹ *
        T (actualDeckMatrix (c179PhysicalPortPGL u') * X *
          actualDeckMatrix (c179PhysicalPortPGL v')⁻¹) *
        actualDeckMatrix (c179PhysicalPortPGL v) := rfl

theorem c179_E2_calibrated_00 (T : CoverMatrix →ₗ[ℝ] CoverMatrix) (u v u' v' : ℍ)
    (hScalar : ∀ X : CoverMatrix, coverScalar u v (T X) = coverScalar u' v' X)
    (X : CoverMatrix) :
    c179E2CalibratedComparison T u v u' v' X 0 0 = X 0 0 := by
  rw [c179_E2_calibrated_at_matrix, c179_coverScalar_recenter_actual, hScalar,
    ← c179_coverScalar_recenter_actual]
  let M := actualDeckMatrix (c179PhysicalPortPGL u')
  let N := actualDeckMatrix (c179PhysicalPortPGL v')⁻¹
  let M' := actualDeckMatrix (c179PhysicalPortPGL u')⁻¹
  let N' := actualDeckMatrix (c179PhysicalPortPGL v')
  have hM : M' * M = 1 := by
    change actualDeckMatrix (c179PhysicalPortPGL u')⁻¹ *
      actualDeckMatrix (c179PhysicalPortPGL u') = 1
    rw [← actual_deck_mul, inv_mul_cancel, actual_deck_one]
  have hN : N * N' = 1 := by
    change actualDeckMatrix (c179PhysicalPortPGL v')⁻¹ *
      actualDeckMatrix (c179PhysicalPortPGL v') = 1
    rw [← actual_deck_mul, inv_mul_cancel, actual_deck_one]
  have hX : M' * (M * X * N) * N' = X := by
    calc
      _ = (M' * M) * X * (N * N') := by simp only [← mul_assoc]
      _ = _ := by rw [hM, hN, one_mul, mul_one]
  exact congrArg (fun Y : CoverMatrix => Y 0 0) hX

theorem c179_original_E2_calibrated_positive_comparison
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hScalar : ∀ X : CoverMatrix, coverScalar u v (T X) = coverScalar u' (t • v₀) X)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) :
    let L := c179E2CalibratedComparison T u v u' (t • v₀)
    (∀ X : CoverMatrix, L X 0 0 = X 0 0) ∧
      ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ x y : CoverVector,
        let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
        lorentzPair (M.mulVec x) (M.mulVec y) = lorentzPair x y := by
  refine ⟨c179_E2_calibrated_00 T u v u' (t • v₀) hScalar, ?_⟩
  intro A hDet x y
  let z : ℍ := t • v₀
  let B := c179PhysicalPortGL u' * A * (c179PhysicalPortGL z)⁻¹
  have hA' : A.det = 1 := Units.ext hDet
  have hu' : (c179PhysicalPortGL u').det = 1 := Units.ext (c179_physical_port_GL_det u')
  have hz : (c179PhysicalPortGL z).det = 1 := Units.ext (c179_physical_port_GL_det z)
  have hB : B.det.val = 1 := by
    change ((c179PhysicalPortGL u' * A * (c179PhysicalPortGL z)⁻¹).det : ℝ) = 1
    simp only [map_mul, map_inv, hu', hA', hz, inv_one, mul_one, Units.val_one]
  have hIn :
      actualDeckMatrix (c179PhysicalPortPGL u') * actualDeckMatrix (ProjGenLinGroup.mk A) *
        actualDeckMatrix (c179PhysicalPortPGL z)⁻¹ =
          actualDeckMatrix (ProjGenLinGroup.mk B) := by
    change _ = actualDeckMatrix
      (ProjGenLinGroup.mk (c179PhysicalPortGL u' * A * (c179PhysicalPortGL z)⁻¹))
    simp only [c179PhysicalPortPGL, map_mul, map_inv, actual_deck_mul]
  have hPositive := c179_original_matched_positive_orientation_all_det_one Γ Λ
    u v u' v₀ hΛ h0 t T hMatch B hB
  change lorentzPair
    ((c179E2CalibratedComparison T u v u' z (actualDeckMatrix (ProjGenLinGroup.mk A))).mulVec x)
    ((c179E2CalibratedComparison T u v u' z (actualDeckMatrix (ProjGenLinGroup.mk A))).mulVec y) =
    lorentzPair x y
  simp only [c179_E2_calibrated_at_matrix, hIn, ← Matrix.mulVec_mulVec]
  rw [c179_actual_individual_deck_lorentz, hPositive, c179_actual_individual_deck_lorentz]

end
end C179Cover
