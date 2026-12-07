/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestBoostAxisOrbit
public import LeanPool.C179Clock.C179Cover.ActualIndividualLorentz
public import LeanPool.C179Clock.C179Cover.ActualNativeBoostDerivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Native Boost Axial. -/

@[expose] public section
namespace C179Cover

open Matrix Set Module UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The linear map from an axial vector to its infinitesimal Lorentz matrix. -/
def c179LorentzAxial : CoverVector →ₗ[ℝ] CoverMatrix where
  toFun w := !![0, -w 2, w 1; -w 2, 0, w 0; w 1, -w 0, 0]
  map_add' x y := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.add_apply, Pi.add_apply] <;> ring
  map_smul' a w := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]

theorem c179_lorentz_axial_injective : Function.Injective c179LorentzAxial := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun X : CoverMatrix => X 1 2) h
  · exact congrArg (fun X : CoverMatrix => X 0 2) h
  · have hh := congrArg (fun X : CoverMatrix => X 0 1) h
    change -x 2 = -y 2 at hh
    exact neg_injective hh

private def c179Columns (w x y : CoverVector) : CoverMatrix :=
  Matrix.of (fun i => ![w i, x i, y i])

private theorem c179_axial_pair (w x y : CoverVector) :
    lorentzPair ((c179LorentzAxial w).mulVec x) y = Matrix.det (c179Columns w x y) := by
  rw [Matrix.det_fin_three]
  simp [lorentzPair, c179LorentzAxial, c179Columns, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

private theorem c179_axial_columns_mul (M : CoverMatrix) (w x y : CoverVector) :
    M * c179Columns w x y = c179Columns (M.mulVec w) (M.mulVec x) (M.mulVec y) := by
  apply Matrix.ext
  intro i j
  fin_cases j <;> simp [c179Columns, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]

private theorem c179_lorentz_right_separates {x y : CoverVector}
    (h : ∀ z : CoverVector, lorentzPair x z = lorentzPair y z) : x = y := by
  funext i
  fin_cases i
  · have hh := h ![1, 0, 0]
    norm_num [lorentzPair] at hh
    exact hh
  · have hh := h ![0, 1, 0]
    norm_num [lorentzPair] at hh
    exact hh
  · have hh := h ![0, 0, 1]
    norm_num [lorentzPair] at hh
    exact hh

private theorem c179_lorentz_left_smul_axial (a : ℝ) (x y : CoverVector) :
    lorentzPair (a • x) y = a * lorentzPair x y := by
  simp only [lorentzPair, Pi.smul_apply, smul_eq_mul]
  ring

theorem c179_actual_deck_det_ne_zero (p : PGL(2, ℝ)) :
    (actualDeckMatrix p).det ≠ 0 := by
  have hi : actualDeckMatrix p * actualDeckMatrix p⁻¹ = 1 := by
    rw [← actual_deck_mul, mul_inv_cancel, actual_deck_one]
  have hd : (actualDeckMatrix p).det * (actualDeckMatrix p⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hi, Matrix.det_one]
  intro hz
  rw [hz, zero_mul] at hd
  exact zero_ne_one hd

theorem c179_actual_axial_conjugation (p : PGL(2, ℝ)) (w : CoverVector) :
    actualDeckMatrix p * c179LorentzAxial w * actualDeckMatrix p⁻¹ =
      ((actualDeckMatrix p).det)⁻¹ • c179LorentzAxial ((actualDeckMatrix p).mulVec w) := by
  let M := actualDeckMatrix p
  let N := actualDeckMatrix p⁻¹
  have hMN : M * N = 1 := by
    change actualDeckMatrix p * actualDeckMatrix p⁻¹ = 1
    rw [← actual_deck_mul, mul_inv_cancel, actual_deck_one]
  have hMul (x : CoverVector) :
      (c179LorentzAxial (M.mulVec w)).mulVec (M.mulVec x) =
        M.det • M.mulVec ((c179LorentzAxial w).mulVec x) := by
    apply c179_lorentz_right_separates
    intro z
    let y := N.mulVec z
    have hy : M.mulVec y = z := by
      change M.mulVec (N.mulVec z) = z
      rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    rw [← hy]
    calc
      _ = Matrix.det (c179Columns (M.mulVec w) (M.mulVec x) (M.mulVec y)) :=
        c179_axial_pair _ _ _
      _ = M.det * Matrix.det (c179Columns w x y) := by
        rw [← c179_axial_columns_mul, Matrix.det_mul]
      _ = M.det * lorentzPair ((c179LorentzAxial w).mulVec x) y := by rw [c179_axial_pair]
      _ = M.det * lorentzPair (M.mulVec ((c179LorentzAxial w).mulVec x)) (M.mulVec y) :=
        congrArg (fun c : ℝ => M.det * c)
          (c179_actual_individual_deck_lorentz p ((c179LorentzAxial w).mulVec x) y).symm
      _ = _ := (c179_lorentz_left_smul_axial _ _ _).symm
  have hScale : c179LorentzAxial (M.mulVec w) = M.det • (M * c179LorentzAxial w * N) := by
    apply Matrix.ext_iff_mulVec.2
    intro z
    have h := hMul (N.mulVec z)
    rw [Matrix.mulVec_mulVec z M N, hMN, Matrix.one_mulVec] at h
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h
  change M * c179LorentzAxial w * N =
    M.det⁻¹ • c179LorentzAxial (M.mulVec w)
  rw [hScale, smul_smul, inv_mul_cancel₀ (c179_actual_deck_det_ne_zero p), one_smul]

theorem c179_native_boost_generator_axial :
    c179BoostGenerator = c179LorentzAxial ![0, 1, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [c179BoostGenerator, c179LorentzAxial]

/-- The tangent of the conjugated native boost at its identity parameter. -/
def c179ActualBoostTangent (p : PGL(2, ℝ)) : CoverMatrix :=
  (2 : ℝ) • (actualDeckMatrix p * c179BoostGenerator * actualDeckMatrix p⁻¹)

theorem c179_actual_boost_tangent_axial (p : PGL(2, ℝ)) :
    c179ActualBoostTangent p =
      (2 * ((actualDeckMatrix p).det)⁻¹ : ℝ) • c179LorentzAxial (c179NativeBoostAxis p) := by
  change (2 : ℝ) • (actualDeckMatrix p * c179BoostGenerator * actualDeckMatrix p⁻¹) =
    (2 * ((actualDeckMatrix p).det)⁻¹ : ℝ) •
      c179LorentzAxial ((actualDeckMatrix p).mulVec ![0, 1, 0])
  rw [c179_native_boost_generator_axial, c179_actual_axial_conjugation, smul_smul]

theorem c179_original_guest_three_independent_actual_boost_tangents
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (q : PGL(2, ℝ)) :
    ∃ g : Fin 3 → Λ, LinearIndependent ℝ
      (fun j => c179ActualBoostTangent ((g j : PGL(2, ℝ)) * q)) ∧
      ∀ j : Fin 3, HasDerivAt
        (fun a : ℝ => (c179NativeConjBoostPath ((g j : PGL(2, ℝ)) * q) a :
          Fin 3 → Fin 3 → ℝ))
        (c179ActualBoostTangent ((g j : PGL(2, ℝ)) * q) : Fin 3 → Fin 3 → ℝ) 1 := by
  obtain ⟨B, g, hg⟩ := c179_original_guest_three_conjugate_boost_axes Λ hD q
  let p (j : Fin 3) := (g j : PGL(2, ℝ)) * q
  let c (j : Fin 3) : ℝˣ := Units.mk0
    (2 * ((actualDeckMatrix (p j)).det)⁻¹)
    (mul_ne_zero two_ne_zero (inv_ne_zero (c179_actual_deck_det_ne_zero (p j))))
  have hLine := (B.linearIndependent.map' c179LorentzAxial
    (LinearMap.ker_eq_bot.2 c179_lorentz_axial_injective)).units_smul c
  have hEq : (fun j => c179ActualBoostTangent (p j)) = c • (c179LorentzAxial ∘ ⇑B) := by
    funext j
    change c179ActualBoostTangent (p j) =
      (2 * ((actualDeckMatrix (p j)).det)⁻¹ : ℝ) • c179LorentzAxial (B j)
    have hAxis : c179NativeBoostAxis (p j) = B j := hg j
    rw [c179_actual_boost_tangent_axial, hAxis]
  refine ⟨g, ?_, ?_⟩
  · rw [show (fun j => c179ActualBoostTangent ((g j : PGL(2, ℝ)) * q)) =
      c • (c179LorentzAxial ∘ ⇑B) from hEq]
    exact hLine
  · intro j
    exact c179_native_conj_boost_hasDerivAt (p j)

end
end C179Cover
