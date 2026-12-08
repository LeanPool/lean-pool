/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2FourPortCalibration
public import LeanPool.C179Clock.C179Cover.ActualE2IndependentNativeBoost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E2 Boost Column Elimination. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The matrix whose time-space blocks carry the two spatial vectors. -/
def c179E2OffDiagonal (x₁ x₂ y₁ y₂ : ℝ) : CoverMatrix :=
  !![0,y₁,y₂; x₁,0,0; x₂,0,0]

/-- The spatial rank-one tensor embedded in the lower-right block of a Lorentz matrix. -/
def c179E2SpatialTensor (x₁ x₂ y₁ y₂ : ℝ) : CoverMatrix :=
  !![0,0,0; 0,x₁*y₁,x₁*y₂; 0,x₂*y₁,x₂*y₂]

private def c179E2EvenBlock (x₁ x₂ y₁ y₂ : ℝ) : CoverMatrix :=
  !![1,0,0; 0,x₁*y₁,x₁*y₂; 0,x₂*y₁,x₂*y₂]

private theorem c179_E2_native_boost_split (x₁ x₂ y₁ y₂ : ℝ) (r : ℝˣ) :
    c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r =
      c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ 1 +
        (c179E2BoostS r • c179E2OffDiagonal x₁ x₂ y₁ y₂ +
          (c179E2BoostC r - 1) • c179E2EvenBlock x₁ x₂ y₁ y₂) := by
  have hc : c179E2BoostC 1 = 1 := by norm_num [c179E2BoostC]
  have hs : c179E2BoostS 1 = 0 := by norm_num [c179E2BoostS]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2RotatedBoostMatrix, c179E2OffDiagonal, c179E2EvenBlock,
      hc, hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

private theorem c179_E2_even_block_sub (x₁ x₂ y₁ y₂ : ℝ) :
    c179E2EvenBlock x₁ x₂ y₁ y₂ - c179E2EvenBlock x₁ x₂ (-y₁) (-y₂) =
      (2 : ℝ) • c179E2SpatialTensor x₁ x₂ y₁ y₂ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2EvenBlock, c179E2SpatialTensor, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] <;> ring

/-- An entry of the time row or time column selected by the Boolean flag. -/
def c179E2TimeEntry (row : Bool) (i : Fin 3) (M : CoverMatrix) : ℝ :=
  if row then M 0 i else M i 0

private theorem c179_E2_time_entry_add (row : Bool) (i : Fin 3) (M N : CoverMatrix) :
    c179E2TimeEntry row i (M+N) = c179E2TimeEntry row i M + c179E2TimeEntry row i N := by
  cases row <;> rfl

private theorem c179_E2_time_entry_sub (row : Bool) (i : Fin 3) (M N : CoverMatrix) :
    c179E2TimeEntry row i (M-N) = c179E2TimeEntry row i M - c179E2TimeEntry row i N := by
  cases row <;> rfl

private theorem c179_E2_time_entry_smul (row : Bool) (i : Fin 3) (a : ℝ) (M : CoverMatrix) :
    c179E2TimeEntry row i (a • M) = a * c179E2TimeEntry row i M := by
  cases row <;> rfl

private theorem c179_E2_three_quadratics
    (z₁ z₂ d₁ d₂ : ℝ)
    (hp : ((15 / 8) * z₁ + (9 / 8) * d₁) ^ 2 + ((15 / 8) * z₂ + (9 / 8) * d₂) ^ 2 = (15 / 8) ^ 2)
    (hm : ((-15 / 8) * z₁ + (9 / 8) * d₁) ^ 2 + ((-15 / 8) * z₂ + (9 / 8) * d₂) ^ 2 = (-15 / 8) ^ 2)
    (ht : ((40 / 9) * z₁ + (32 / 9) * d₁) ^ 2 + ((40 / 9) * z₂ + (32 / 9) * d₂) ^ 2 =
      (40 / 9) ^ 2) :
    d₁ = 0 ∧ d₂ = 0 ∧ z₁^2 + z₂^2 = 1 := by
  have hd : d₁^2 + d₂^2 = 0 := by
    linear_combination (81/448 : ℝ) * ht - (32/27 : ℝ) * hp + (32/189 : ℝ) * hm
  have hz : z₁^2 + z₂^2 = 1 := by
    linear_combination (32/225 : ℝ) * hp + (32/225 : ℝ) * hm - (9/25 : ℝ) * hd
  exact ⟨sq_eq_zero_iff.mp (by nlinarith only [hd, sq_nonneg d₂]),
    sq_eq_zero_iff.mp (by nlinarith only [hd, sq_nonneg d₁]), hz⟩

/-- Deliberately not a row-Lorentz supplier. The required exact norm is explicit;
row and column share these finite algebraic calculations. -/
theorem c179_E2_native_boost_time_entry_from_norm
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix) (row : Bool) (x₁ x₂ y₁ y₂ : ℝ)
    (hn : ∀ b : Bool, ∀ r : ℝˣ,
      let y₁' := if b then -y₁ else y₁
      let y₂' := if b then -y₂ else y₂
      let X := L (c179E2RotatedBoostMatrix x₁ x₂ y₁' y₂' r)
      (c179E2TimeEntry row 1 X)^2 + (c179E2TimeEntry row 2 X)^2 = (c179E2BoostS r)^2) :
    let O := c179E2OffDiagonal x₁ x₂ y₁ y₂
    let P := c179E2SpatialTensor x₁ x₂ y₁ y₂
    c179E2TimeEntry row 1 (L P) = 0 ∧ c179E2TimeEntry row 2 (L P) = 0 ∧
      (c179E2TimeEntry row 1 (L O))^2 + (c179E2TimeEntry row 2 (L O))^2 = 1 ∧
      ∀ r : ℝˣ, ∀ i : Fin 3, i = 1 ∨ i = 2 →
        c179E2TimeEntry row i (L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)) =
          c179E2BoostS r * c179E2TimeEntry row i (L O) := by
  have helper (y₁' y₂' : ℝ)
      (hN : ∀ r : ℝˣ,
        let X := L (c179E2RotatedBoostMatrix x₁ x₂ y₁' y₂' r)
        (c179E2TimeEntry row 1 X)^2 + (c179E2TimeEntry row 2 X)^2 = (c179E2BoostS r)^2) :
      let E := c179E2EvenBlock x₁ x₂ y₁' y₂'
      let O := c179E2OffDiagonal x₁ x₂ y₁' y₂'
      c179E2TimeEntry row 1 (L E) = 0 ∧ c179E2TimeEntry row 2 (L E) = 0 ∧
        (c179E2TimeEntry row 1 (L O))^2 + (c179E2TimeEntry row 2 (L O))^2 = 1 ∧
        ∀ r : ℝˣ, ∀ i : Fin 3, i = 1 ∨ i = 2 →
          c179E2TimeEntry row i (L (c179E2RotatedBoostMatrix x₁ x₂ y₁' y₂' r)) =
            c179E2BoostS r * c179E2TimeEntry row i (L O) := by
    let F (r : ℝˣ) (i : Fin 3) :=
      c179E2TimeEntry row i (L (c179E2RotatedBoostMatrix x₁ x₂ y₁' y₂' r))
    let z (i : Fin 3) := c179E2TimeEntry row i (L (c179E2OffDiagonal x₁ x₂ y₁' y₂'))
    let d (i : Fin 3) := c179E2TimeEntry row i (L (c179E2EvenBlock x₁ x₂ y₁' y₂'))
    have hNorm (r : ℝˣ) : (F r 1)^2 + (F r 2)^2 = (c179E2BoostS r)^2 := hN r
    have hb : (F 1 1)^2 + (F 1 2)^2 = 0 := by
      simpa [c179E2BoostS] using hNorm 1
    have hb₁ : F 1 1 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hb, sq_nonneg (F 1 2)])
    have hb₂ : F 1 2 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hb, sq_nonneg (F 1 1)])
    have hf (r : ℝˣ) (i : Fin 3) (hi : F 1 i = 0) :
        F r i = c179E2BoostS r * z i + (c179E2BoostC r - 1) * d i := by
      have ht := congrArg (fun X : CoverMatrix => c179E2TimeEntry row i (L X))
        (c179_E2_native_boost_split x₁ x₂ y₁' y₂' r)
      have ht' : F r i = F 1 i + (c179E2BoostS r * z i + (c179E2BoostC r - 1) * d i) := by
        simpa only [map_add, map_smul, c179_E2_time_entry_add, c179_E2_time_entry_smul] using ht
      simpa only [hi, zero_add] using ht'
    let rp := Units.mk0 (2 : ℝ) (by norm_num)
    let rm := Units.mk0 (1/2 : ℝ) (by norm_num)
    let rt := Units.mk0 (3 : ℝ) (by norm_num)
    have hp : ((15/8)*z 1+(9/8)*d 1)^2 + ((15/8)*z 2+(9/8)*d 2)^2 = (15/8)^2 := by
      have hh := hNorm rp
      rw [hf rp 1 hb₁, hf rp 2 hb₂] at hh
      norm_num [rp, c179E2BoostC, c179E2BoostS, Units.val_mk0, Units.val_inv_eq_inv_val] at hh ⊢
      exact hh
    have hm : ((-15/8)*z 1+(9/8)*d 1)^2 + ((-15/8)*z 2+(9/8)*d 2)^2 = (-15/8)^2 := by
      have hh := hNorm rm
      rw [hf rm 1 hb₁, hf rm 2 hb₂] at hh
      norm_num [rm, c179E2BoostC, c179E2BoostS, Units.val_mk0, Units.val_inv_eq_inv_val] at hh ⊢
      exact hh
    have ht : ((40/9)*z 1+(32/9)*d 1)^2 + ((40/9)*z 2+(32/9)*d 2)^2 = (40/9)^2 := by
      have hh := hNorm rt
      rw [hf rt 1 hb₁, hf rt 2 hb₂] at hh
      norm_num [rt, c179E2BoostC, c179E2BoostS, Units.val_mk0, Units.val_inv_eq_inv_val] at hh ⊢
      exact hh
    obtain ⟨hd₁,hd₂,hz⟩ := c179_E2_three_quadratics (z 1) (z 2) (d 1) (d 2) hp hm ht
    refine ⟨hd₁,hd₂,hz,?_⟩
    intro r i hi
    change F r i = c179E2BoostS r * z i
    rcases hi with rfl | rfl
    · simpa only [hd₁, mul_zero, add_zero] using hf r 1 hb₁
    · simpa only [hd₂, mul_zero, add_zero] using hf r 2 hb₂
  have hP := helper y₁ y₂ (hn false)
  have hM := helper (-y₁) (-y₂) (hn true)
  refine ⟨?_,?_,hP.2.2.1,hP.2.2.2⟩
  · have he := congrArg (fun X : CoverMatrix => c179E2TimeEntry row 1 (L X))
      (c179_E2_even_block_sub x₁ x₂ y₁ y₂)
    simp only [map_sub, map_smul, c179_E2_time_entry_sub, c179_E2_time_entry_smul,
      hP.1, hM.1, sub_self] at he
    linarith only [he]
  · have he := congrArg (fun X : CoverMatrix => c179E2TimeEntry row 2 (L X))
      (c179_E2_even_block_sub x₁ x₂ y₁ y₂)
    simp only [map_sub, map_smul, c179_E2_time_entry_sub, c179_E2_time_entry_smul,
      hP.2.1, hM.2.1, sub_self] at he
    linarith only [he]

private theorem c179_E2_native_boost_column_norm
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1) (r : ℝˣ) :
    let M := L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)
    (M 1 0)^2 + (M 2 0)^2 = (c179E2BoostS r)^2 := by
  obtain ⟨A,hA,hRead⟩ := c179_E2_independent_native_rotated_boost x₁ x₂ y₁ y₂ hx hy r
  let M := L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)
  let e : CoverVector := Pi.single (0 : Fin 3) 1
  have hh : lorentzPair (M.mulVec e) (M.mulVec e) = lorentzPair e e := by
    change lorentzPair ((L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)).mulVec e)
      ((L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)).mulVec e) = lorentzPair e e
    rw [← hRead]
    exact hLorentz A hA e e
  have ht : lorentzPair (M.col 0) (M.col 0) = (1 : ℝ) := by
    simpa [e, Matrix.mulVec_single_one, lorentzPair, Pi.single_apply] using hh
  have hv : (M 0 0)^2 - (M 1 0)^2 - (M 2 0)^2 = 1 := by
    simpa only [lorentzPair, Matrix.col, Matrix.transpose_apply, pow_two] using ht
  have hm : M 0 0 = c179E2BoostC r := h00 _
  rw [hm] at hv
  nlinarith only [hv, c179_E2_native_boost_hyperbola r]

theorem c179_E2_native_boost_time_column
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1) :
    let O := c179E2OffDiagonal x₁ x₂ y₁ y₂
    let P := c179E2SpatialTensor x₁ x₂ y₁ y₂
    (L P) 1 0 = 0 ∧ (L P) 2 0 = 0 ∧
      ((L O) 1 0)^2 + ((L O) 2 0)^2 = 1 ∧
      ∀ r : ℝˣ, ∀ i : Fin 3, i = 1 ∨ i = 2 →
        (L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)) i 0 =
          c179E2BoostS r * (L O) i 0 := by
  have hn (b : Bool) (r : ℝˣ) :
      let y₁' := if b then -y₁ else y₁
      let y₂' := if b then -y₂ else y₂
      let X := L (c179E2RotatedBoostMatrix x₁ x₂ y₁' y₂' r)
      (c179E2TimeEntry false 1 X)^2 + (c179E2TimeEntry false 2 X)^2 = (c179E2BoostS r)^2 := by
    cases b
    · exact c179_E2_native_boost_column_norm L h00 hLorentz x₁ x₂ y₁ y₂ hx hy r
    · have hy' : (-y₁)^2+(-y₂)^2=1 := by simpa only [neg_sq] using hy
      exact c179_E2_native_boost_column_norm L h00 hLorentz x₁ x₂ (-y₁) (-y₂) hx hy' r
  exact c179_E2_native_boost_time_entry_from_norm L false x₁ x₂ y₁ y₂ hn

end
end C179Cover
