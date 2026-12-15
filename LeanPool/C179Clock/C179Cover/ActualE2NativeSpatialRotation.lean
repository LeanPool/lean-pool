/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeDeckAction
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E2 Native Spatial Rotation. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

/-- Genuine rotation in the native real GL₂ model. -/
def c179E2NativeRotationGL (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    A62U5.Deck.RGL :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, -b; b, a] (by
    rw [Matrix.det_fin_two]
    change a * a - (-b) * b ≠ 0
    have h : a * a - (-b) * b = 1 := by nlinarith only [hab]
    rw [h]
    exact one_ne_zero)

theorem c179_E2_native_rotation_det (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (c179E2NativeRotationGL a b hab).det.val = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (!![a, -b; b, a] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
  rw [Matrix.det_fin_two]
  change a * a - (-b) * b = 1
  nlinarith only [hab]

theorem c179_E2_native_rotation_matrix (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    actualDeckMatrix (ProjGenLinGroup.mk (c179E2NativeRotationGL a b hab)) =
      !![1, 0, 0;
         0, a ^ 2 - b ^ 2, 2 * a * b;
         0, -(2 * a * b), a ^ 2 - b ^ 2] := by
  rw [actual_deck_eq_of_normalized _
    (by rw [c179_E2_native_rotation_det a b hab, abs_one])]
  have h00 : c179E2NativeRotationGL a b hab 0 0 = a := rfl
  have h01 : c179E2NativeRotationGL a b hab 0 1 = -b := rfl
  have h10 : c179E2NativeRotationGL a b hab 1 0 = b := rfl
  have h11 : c179E2NativeRotationGL a b hab 1 1 = a := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedLorentz, h00, h01, h10, h11] <;>
    nlinarith only [hab]

theorem c179_E2_native_rotation_half_angle (x₁ x₂ : ℝ)
    (hx : x₁ ^ 2 + x₂ ^ 2 = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ 2 * a * b = x₁ ∧ a ^ 2 - b ^ 2 = x₂ := by
  have hx₂ : -1 ≤ x₂ := by
    by_contra! h
    have hp : 0 < (x₂ + 1) * (x₂ - 1) :=
      mul_pos_of_neg_of_neg (by linarith only [h]) (by linarith only [h])
    nlinarith only [hx, hp, sq_nonneg x₁]
  by_cases hs : x₂ = -1
  · have hz : x₁ = 0 := by
      have hh : x₁ ^ 2 = 0 := by
        rw [hs] at hx
        nlinarith only [hx]
      exact sq_eq_zero_iff.mp hh
    refine ⟨0, 1, by norm_num, ?_, ?_⟩
    · simp [hz]
    · norm_num [hs]
  · have hp : 0 < (1 + x₂) / 2 := by
      have hlt : -1 < x₂ := lt_of_le_of_ne hx₂ (Ne.symm hs)
      linarith only [hlt]
    let a := Real.sqrt ((1 + x₂) / 2)
    let b := x₁ / (2 * a)
    have ha : 0 < a := Real.sqrt_pos.2 hp
    have hsa : a ^ 2 = (1 + x₂) / 2 := Real.sq_sqrt hp.le
    have hab : 2 * a * b = x₁ := by
      change (2 * a) * (x₁ / (2 * a)) = x₁
      exact mul_div_cancel₀ x₁ (mul_ne_zero (by norm_num) ha.ne')
    have hprod : (4 * a ^ 2) * b ^ 2 = x₁ ^ 2 := by
      calc
        _ = (2 * a * b) ^ 2 := by ring
        _ = _ := congrArg (fun t : ℝ => t ^ 2) hab
    have hprod' : (4 * a ^ 2) * ((1 - x₂) / 2) = x₁ ^ 2 := by
      rw [hsa]
      nlinarith only [hx]
    have hf : 4 * a ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha.ne')
    have hsb : b ^ 2 = (1 - x₂) / 2 := by
      exact mul_left_cancel₀ hf (hprod.trans hprod'.symm)
    exact ⟨a, b, by linarith only [hsa, hsb], hab, by linarith only [hsa, hsb]⟩

/-- Every spatial unit is the e₂ column of a positive, actual native label. -/
theorem c179_E2_native_rotation_at_unit (x₁ x₂ : ℝ)
    (hx : x₁ ^ 2 + x₂ ^ 2 = 1) :
    ∃ Q : A62U5.Deck.RGL, Q.det.val = 1 ∧
      actualDeckMatrix (ProjGenLinGroup.mk Q) =
        !![1, 0, 0; 0, x₂, x₁; 0, -x₁, x₂] := by
  obtain ⟨a,b,hab,hx₁,hx₂⟩ := c179_E2_native_rotation_half_angle x₁ x₂ hx
  refine ⟨c179E2NativeRotationGL a b hab, c179_E2_native_rotation_det a b hab, ?_⟩
  rw [c179_E2_native_rotation_matrix a b hab, hx₁, hx₂]

end
end C179Cover
