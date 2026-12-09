/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2NativeSpatialRotation
public import LeanPool.C179Clock.C179Cover.ActualNativeDiagonalLaurent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E2 Independent Native Boost. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

/-- The even coefficient of a diagonal Lorentz boost parameterized by a real unit. -/
def c179E2BoostC (r : ℝˣ) : ℝ :=
  ((r : ℝ) ^ 2 + ((r⁻¹ : ℝˣ) : ℝ) ^ 2) / 2

/-- The odd coefficient of a diagonal Lorentz boost parameterized by a real unit. -/
def c179E2BoostS (r : ℝˣ) : ℝ :=
  ((r : ℝ) ^ 2 - ((r⁻¹ : ℝˣ) : ℝ) ^ 2) / 2

/-- The literal Rₓ Rᵧᵀ in the two actual spatial coordinates. -/
def c179E2RotationH (x₁ x₂ y₁ y₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x₂*y₂+x₁*y₁, x₁*y₂-x₂*y₁;
     x₂*y₁-x₁*y₂, x₁*y₁+x₂*y₂]

theorem c179_E2_rotation_H_on_y (x₁ x₂ y₁ y₂ : ℝ)
    (hy : y₁ ^ 2 + y₂ ^ 2 = 1) :
    (c179E2RotationH x₁ x₂ y₁ y₂).mulVec ![y₁,y₂] = ![x₁,x₂] := by
  funext i
  fin_cases i
  · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    change (x₂*y₂+x₁*y₁)*y₁ + (x₁*y₂-x₂*y₁)*y₂ = x₁
    calc
      _ = x₁ * (y₁^2+y₂^2) := by ring
      _ = _ := by rw [hy, mul_one]
  · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    change (x₂*y₁-x₁*y₂)*y₁ + (x₁*y₁+x₂*y₂)*y₂ = x₂
    calc
      _ = x₂ * (y₁^2+y₂^2) := by ring
      _ = _ := by rw [hy, mul_one]

/-- Independently rotated boost, in the exact original time/space ordering. -/
def c179E2RotatedBoostMatrix (x₁ x₂ y₁ y₂ : ℝ) (r : ℝˣ) : CoverMatrix :=
  let c := c179E2BoostC r
  let s := c179E2BoostS r
  let H := c179E2RotationH x₁ x₂ y₁ y₂
  !![c, s*y₁, s*y₂;
     s*x₁, H 0 0 + (c-1)*x₁*y₁, H 0 1 + (c-1)*x₁*y₂;
     s*x₂, H 1 0 + (c-1)*x₂*y₁, H 1 1 + (c-1)*x₂*y₂]

theorem c179_E2_native_boost_hyperbola (r : ℝˣ) :
    c179E2BoostC r ^ 2 - c179E2BoostS r ^ 2 = 1 := by
  calc
    _ = ((r : ℝ) * ((r⁻¹ : ℝˣ) : ℝ)) ^ 2 := by
      unfold c179E2BoostC c179E2BoostS
      ring
    _ = _ := by rw [Units.mul_inv, one_pow]

private theorem c179_E2_native_rotation_inverse_matrix (Q : A62U5.Deck.RGL)
    (x₁ x₂ : ℝ) (hx : x₁ ^ 2 + x₂ ^ 2 = 1)
    (hQ : actualDeckMatrix (ProjGenLinGroup.mk Q) =
      !![1, 0, 0; 0, x₂, x₁; 0, -x₁, x₂]) :
    actualDeckMatrix (ProjGenLinGroup.mk Q)⁻¹ =
      !![1,0,0; 0,x₂,-x₁; 0,x₁,x₂] := by
  let M := actualDeckMatrix (ProjGenLinGroup.mk Q)
  let N : CoverMatrix := !![1,0,0; 0,x₂,-x₁; 0,x₁,x₂]
  let L := actualDeckMatrix (ProjGenLinGroup.mk Q)⁻¹
  have hMN : M * N = 1 := by
    change actualDeckMatrix (ProjGenLinGroup.mk Q) * N = 1
    rw [hQ]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [N, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;>
      nlinarith only [hx]
  have hLM : L * M = 1 := by
    change actualDeckMatrix (ProjGenLinGroup.mk Q)⁻¹ *
      actualDeckMatrix (ProjGenLinGroup.mk Q) = 1
    rw [← actual_deck_mul, inv_mul_cancel, actual_deck_one]
  change L = N
  calc
    L = L * (M * N) := by rw [hMN, mul_one]
    _ = N := by rw [← mul_assoc, hLM, one_mul]

private theorem c179_E2_native_boost_mul_blocks (x₁ x₂ y₁ y₂ : ℝ) (r : ℝˣ) :
    (!![1,0,0; 0,x₂,x₁; 0,-x₁,x₂] : CoverMatrix) *
        (!![c179E2BoostC r,0,c179E2BoostS r; 0,1,0;
            c179E2BoostS r,0,c179E2BoostC r] : CoverMatrix) *
        (!![1,0,0; 0,y₂,-y₁; 0,y₁,y₂] : CoverMatrix) =
      c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2RotatedBoostMatrix, c179E2RotationH, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- Both original positive rotations and the original diagonal parameter are used
on one genuine representative, with independently chosen unit directions. -/
theorem c179_E2_independent_native_rotated_boost (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ^ 2 + x₂ ^ 2 = 1) (hy : y₁ ^ 2 + y₂ ^ 2 = 1) (r : ℝˣ) :
    ∃ A : A62U5.Deck.RGL, A.det.val = 1 ∧
      actualDeckMatrix (ProjGenLinGroup.mk A) = c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r := by
  obtain ⟨Qx,hQx,hX⟩ := c179_E2_native_rotation_at_unit x₁ x₂ hx
  obtain ⟨Qy,hQy,hY⟩ := c179_E2_native_rotation_at_unit y₁ y₂ hy
  refine ⟨Qx * c179NativeDiagonalGL r * Qy⁻¹, ?_, ?_⟩
  · have hD : (c179NativeDiagonalGL r).det.val = 1 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      change (Matrix.diagonal (c179DiagonalEntries r)).det = 1
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      exact r.mul_inv
    have hQx' : Qx.det = 1 := Units.ext hQx
    have hQy' : Qy.det = 1 := Units.ext hQy
    have hD' : (c179NativeDiagonalGL r).det = 1 := Units.ext hD
    simp only [map_mul, map_inv, hQx', hQy', hD', inv_one, mul_one, Units.val_one]
  · have hYi := c179_E2_native_rotation_inverse_matrix Qy y₁ y₂ hy hY
    simp only [map_mul, map_inv, actual_deck_mul, hX, hYi]
    change (!![1,0,0; 0,x₂,x₁; 0,-x₁,x₂] : CoverMatrix) *
        actualDeckMatrix (c179NativeDiagonalLabel r) *
        (!![1,0,0; 0,y₂,-y₁; 0,y₁,y₂] : CoverMatrix) = _
    rw [c179_native_diagonal_lorentz]
    exact c179_E2_native_boost_mul_blocks x₁ x₂ y₁ y₂ r

end
end C179Cover
