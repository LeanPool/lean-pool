/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestExpandingTrace
public import LeanPool.C179Clock.C179Cover.ActualNativeDiagonalLaurent
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Expanding Diagonal. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem c179_real_two_root_vector (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : X.det = 1) (a : ℝ)
    (ha : a ^ 2 - (X 0 0 + X 1 1) * a + 1 = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ X.mulVec v = a • v := by
  have hX' : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hX
  have hz : (X - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    nlinarith only [hX', ha]
  obtain ⟨v, hv, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := X - a • 1)).2 hz
  refine ⟨v, hv, sub_eq_zero.mp ?_⟩
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv0

theorem c179_det_one_expanding_real_diagonal
    (A : A62U5.Deck.RGL) (hDet : A.det.val = 1) (hTrace : 2 < A 0 0 + A 1 1) :
    ∃ (Q : A62U5.Deck.RGL) (r : ℝˣ), 1 < (r : ℝ) ∧
      A = Q * c179NativeDiagonalGL r * Q⁻¹ := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := A
  let t : ℝ := X 0 0 + X 1 1
  have ht : 2 < t := hTrace
  have hDetX : X.det = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply] at hDet
    exact hDet
  have hDisc : 0 < t ^ 2 - 4 := by nlinarith only [ht, sq_nonneg (t - 2)]
  let d := Real.sqrt (t ^ 2 - 4)
  have hd : 0 < d := Real.sqrt_pos.2 hDisc
  have hd2 : d ^ 2 = t ^ 2 - 4 := Real.sq_sqrt hDisc.le
  let R := (t + d) / 2
  let S := (t - d) / 2
  have hR : 1 < R := by dsimp only [R]; linarith
  have hSR : S < R := by dsimp only [S, R]; linarith
  have hRS : R * S = 1 := by dsimp only [R, S]; nlinarith only [hd2]
  have hRp : R ^ 2 - t * R + 1 = 0 := by dsimp only [R]; nlinarith only [hd2]
  have hSp : S ^ 2 - t * S + 1 = 0 := by dsimp only [S]; nlinarith only [hd2]
  obtain ⟨u, hu0, hu⟩ := c179_real_two_root_vector X hDetX R hRp
  obtain ⟨v, hv0, hv⟩ := c179_real_two_root_vector X hDetX S hSp
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i => ![u i, v i])
  have hCVec (w : Fin 2 → ℝ) : C.mulVec w = w 0 • u + w 1 • v := by
    funext i
    simp [C, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hCDet : C.det ≠ 0 := by
    intro hzero
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := C)).2 hzero
    have hRel : w 0 • u + w 1 • v = 0 := (hCVec w).symm.trans hw
    have hRelA : w 0 • (R • u) + w 1 • (S • v) = 0 := by
      have hM := congrArg X.mulVec hRel
      rw [Matrix.mulVec_add, Matrix.mulVec_smul X (w 0) u, Matrix.mulVec_smul X (w 1) v,
        hu, hv, Matrix.mulVec_zero] at hM
      exact hM
    have hProd (j : Fin 2) : (S - R) * w 1 * v j = 0 := by
      have hj0 := congrFun hRel j
      have hj1 := congrFun hRelA j
      change w 0 * u j + w 1 * v j = 0 at hj0
      change w 0 * (R * u j) + w 1 * (S * v j) = 0 at hj1
      calc
        _ = (w 0 * (R * u j) + w 1 * (S * v j)) -
            R * (w 0 * u j + w 1 * v j) := by ring
        _ = 0 := by rw [hj1, hj0, mul_zero, sub_zero]
    have hw1 : w 1 = 0 := by
      by_contra h1
      apply hv0
      funext j
      change v j = 0
      exact (mul_eq_zero.mp (hProd j)).resolve_left (mul_ne_zero (sub_ne_zero.mpr hSR.ne) h1)
    have hwfirst : w 0 = 0 := by
      by_contra hfirst
      apply hu0
      funext j
      have hj := congrFun hRel j
      change w 0 * u j + w 1 * v j = 0 at hj
      rw [hw1, zero_mul, add_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_left hfirst
    apply hw0
    funext j
    fin_cases j
    · exact hwfirst
    · exact hw1
  have hRne : R ≠ 0 := ne_of_gt (zero_lt_one.trans hR)
  let r := Units.mk0 R hRne
  have hrInv : ((r⁻¹ : ℝˣ) : ℝ) = S :=
    mul_left_cancel₀ hRne (r.mul_inv.trans hRS.symm)
  let Q := Matrix.GeneralLinearGroup.mkOfDetNeZero C hCDet
  have hMul : A * Q = Q * c179NativeDiagonalGL r := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (X * C) i j = (C * Matrix.diagonal (c179DiagonalEntries r)) i j
    fin_cases j
    · calc
        _ = (X.mulVec u) i := by simp [C, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]
        _ = R * u i := congrFun hu i
        _ = _ := by
          rw [Matrix.mul_diagonal]
          change R * u i = u i * R
          exact mul_comm _ _
    · calc
        _ = (X.mulVec v) i := by simp [C, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]
        _ = S * v i := congrFun hv i
        _ = _ := by
          rw [Matrix.mul_diagonal]
          change S * v i = v i * ((r⁻¹ : ℝˣ) : ℝ)
          rw [hrInv]
          exact mul_comm _ _
  refine ⟨Q, r, hR, ?_⟩
  calc
    A = (A * Q) * Q⁻¹ := by simp [mul_assoc]
    _ = Q * c179NativeDiagonalGL r * Q⁻¹ := congrArg (fun Z => Z * Q⁻¹) hMul

theorem c179_original_guest_has_actual_conjugate_diagonal
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) :
    ∃ (g : Λ) (q : PGL(2, ℝ)) (r : ℝˣ), 1 < (r : ℝ) ∧
      (g : PGL(2, ℝ)) = q * c179NativeDiagonalLabel r * q⁻¹ := by
  obtain ⟨g, A, hLabel, hDet, hTrace⟩ := c179_original_guest_has_genuine_expanding_trace Λ hD h0
  obtain ⟨Q, r, hr, hA⟩ := c179_det_one_expanding_real_diagonal A hDet hTrace
  refine ⟨g, ProjGenLinGroup.mk Q, r, hr, ?_⟩
  calc
    (g : PGL(2, ℝ)) = ProjGenLinGroup.mk A := hLabel.symm
    _ = _ := by
      change ProjGenLinGroup.mk A =
        ProjGenLinGroup.mk Q * ProjGenLinGroup.mk (c179NativeDiagonalGL r) *
          (ProjGenLinGroup.mk Q)⁻¹
      rw [hA, map_mul, map_mul, map_inv]

end
end C179Cover
