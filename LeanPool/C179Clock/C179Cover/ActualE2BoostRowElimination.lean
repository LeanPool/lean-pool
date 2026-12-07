/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2BoostColumnElimination
public import LeanPool.C179Clock.C179Cover.ActualNativeLorentzRowsDet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E2 Boost Row Elimination. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

private theorem c179_E2_J_square : c179LorentzJ * c179LorentzJ = 1 := by
  change Matrix.diagonal (![1,-1,-1] : Fin 3 → ℝ) * Matrix.diagonal ![1,-1,-1] = 1
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 => (![1,-1,-1] : Fin 3 → ℝ) i * (![1,-1,-1] : Fin 3 → ℝ) i) =
      fun _ => (1 : ℝ) := by
    funext i
    fin_cases i <;> norm_num
  rw [h, Matrix.diagonal_one]

private theorem c179_E2_std_pair (i j : Fin 3) :
    lorentzPair (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = c179LorentzJ i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [lorentzPair, c179LorentzJ, Matrix.diagonal_apply, Pi.single_apply]

private theorem c179_E2_column_entry (M : CoverMatrix) (i j : Fin 3) :
    (Mᵀ * c179LorentzJ * M) i j = lorentzPair (M.col i) (M.col j) := by
  rw [Matrix.mul_apply]
  simp [c179LorentzJ, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.col,
    Fin.sum_univ_three, lorentzPair]
  ring

private theorem c179_E2_time_row_entry (M : CoverMatrix) :
    (M * c179LorentzJ * Mᵀ) 0 0 = lorentzPair (M 0) (M 0) := by
  rw [Matrix.mul_apply]
  simp [c179LorentzJ, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three, lorentzPair]
  ring

/-- Individual images of the actual positive family have the row identity as well.
No injectivity or determinant sign of the comparison map is needed. -/
theorem c179_E2_row_lorentz_of_pair (M : CoverMatrix)
    (h : ∀ u v : CoverVector, lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v) :
    M * c179LorentzJ * Mᵀ = c179LorentzJ := by
  have hCol : Mᵀ * c179LorentzJ * M = c179LorentzJ := by
    apply Matrix.ext
    intro i j
    rw [c179_E2_column_entry]
    have ht := h (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, c179_E2_std_pair] at ht
    exact ht
  have hLeft : (c179LorentzJ * Mᵀ * c179LorentzJ) * M = 1 := by
    calc
      _ = c179LorentzJ * (Mᵀ * c179LorentzJ * M) := by simp only [mul_assoc]
      _ = _ := by rw [hCol, c179_E2_J_square]
  have hRight : M * (c179LorentzJ * Mᵀ * c179LorentzJ) = 1 :=
    (_root_.mul_eq_one_comm).mp hLeft
  calc
    M * c179LorentzJ * Mᵀ = (M * (c179LorentzJ * Mᵀ * c179LorentzJ)) * c179LorentzJ := by
      simp only [mul_assoc, c179_E2_J_square, mul_one]
    _ = _ := by rw [hRight, one_mul]

private theorem c179_E2_native_boost_row_norm
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1) (r : ℝˣ) :
    let M := L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)
    (M 0 1)^2 + (M 0 2)^2 = (c179E2BoostS r)^2 := by
  obtain ⟨A,hA,hRead⟩ := c179_E2_independent_native_rotated_boost x₁ x₂ y₁ y₂ hx hy r
  let M := L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)
  have hRow : M * c179LorentzJ * Mᵀ = c179LorentzJ := by
    have hR := c179_E2_row_lorentz_of_pair
      (L (actualDeckMatrix (ProjGenLinGroup.mk A))) (hLorentz A hA)
    rw [hRead] at hR
    exact hR
  have hv : (M 0 0)^2 - (M 0 1)^2 - (M 0 2)^2 = 1 := by
    have he : (M * c179LorentzJ * Mᵀ) 0 0 = c179LorentzJ 0 0 :=
      congrArg (fun X : CoverMatrix => X 0 0) hRow
    rw [c179_E2_time_row_entry] at he
    simpa [lorentzPair, c179LorentzJ, Matrix.diagonal_apply, pow_two] using he
  have hm : M 0 0 = c179E2BoostC r := h00 _
  rw [hm] at hv
  nlinarith only [hv, c179_E2_native_boost_hyperbola r]

theorem c179_E2_native_boost_time_row
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1) :
    let O := c179E2OffDiagonal x₁ x₂ y₁ y₂
    let P := c179E2SpatialTensor x₁ x₂ y₁ y₂
    (L P) 0 1 = 0 ∧ (L P) 0 2 = 0 ∧
      ((L O) 0 1)^2 + ((L O) 0 2)^2 = 1 ∧
      ∀ r : ℝˣ, ∀ i : Fin 3, i = 1 ∨ i = 2 →
        (L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)) 0 i =
          c179E2BoostS r * (L O) 0 i := by
  have hn (b : Bool) (r : ℝˣ) :
      let y₁' := if b then -y₁ else y₁
      let y₂' := if b then -y₂ else y₂
      let X := L (c179E2RotatedBoostMatrix x₁ x₂ y₁' y₂' r)
      (c179E2TimeEntry true 1 X)^2 + (c179E2TimeEntry true 2 X)^2 = (c179E2BoostS r)^2 := by
    cases b
    · exact c179_E2_native_boost_row_norm L h00 hLorentz x₁ x₂ y₁ y₂ hx hy r
    · have hy' : (-y₁)^2+(-y₂)^2=1 := by simpa only [neg_sq] using hy
      exact c179_E2_native_boost_row_norm L h00 hLorentz x₁ x₂ (-y₁) (-y₂) hx hy' r
  exact c179_E2_native_boost_time_entry_from_norm L true x₁ x₂ y₁ y₂ hn

end
end C179Cover
