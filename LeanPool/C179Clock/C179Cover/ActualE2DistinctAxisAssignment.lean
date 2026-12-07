/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2OrthogonalInputDichotomy
public import LeanPool.C179Clock.C179Cover.ActualE2NativeNullRankOne
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E2 Distinct Axis Assignment. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

/-- The two spatial vectors assembled into the matrix used in the null-input calculation. -/
def c179E2NullVectorInput (x y : Fin 2 → ℝ) : CoverMatrix :=
  c179E2NullInput (x 0) (x 1) (y 0) (y 1)

/-- The matrix unit supported at the time-time entry. -/
def c179E2TimeMatrixUnit : CoverMatrix :=
  !![1,0,0;0,0,0;0,0,0]

private theorem c179_E2_axis_add (b : Bool) (i : Fin 3) (P Q : CoverMatrix) :
    c179E2TimeEntry b i (P+Q) = c179E2TimeEntry b i P + c179E2TimeEntry b i Q := by
  cases b <;> rfl

private theorem c179_E2_boost_one_identity :
    c179E2RotatedBoostMatrix 1 0 1 0 (1 : ℝˣ) = (1 : CoverMatrix) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2RotatedBoostMatrix, c179E2BoostC, c179E2BoostS,
      c179E2RotationH, Matrix.one_apply]

private theorem c179_E2_identity_decompose :
    (1 : CoverMatrix) =
      c179E2TimeMatrixUnit + c179E2SpatialTensor 1 0 1 0 + c179E2SpatialTensor 0 1 0 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2TimeMatrixUnit, c179E2SpatialTensor, Matrix.one_apply, Matrix.add_apply]

private theorem c179_E2_null_decompose (x y : Fin 2 → ℝ) :
    c179E2NullVectorInput x y = c179E2TimeMatrixUnit +
      c179E2OffDiagonal (x 0) (x 1) (y 0) (y 1) + c179E2SpatialTensor (x 0) (x 1) (y 0) (y 1) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2NullVectorInput,c179E2NullInput,c179E2TimeMatrixUnit,c179E2OffDiagonal,
      c179E2SpatialTensor,Matrix.add_apply]

private theorem c179_E2_null_sign_average (x y : Fin 2 → ℝ) :
    c179E2NullVectorInput x y + c179E2NullVectorInput (-x) y +
      c179E2NullVectorInput x (-y) + c179E2NullVectorInput (-x) (-y) =
      (4 : ℝ) • c179E2TimeMatrixUnit := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179E2NullVectorInput,c179E2NullInput,c179E2TimeMatrixUnit,Pi.neg_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

private theorem c179_E2_spatial_tensor_axis_zero (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1)
    (row : Bool) (i : Fin 2) :
    c179E2TimeEntry row i.succ (L (c179E2SpatialTensor x₁ x₂ y₁ y₂)) = 0 := by
  have hC := c179_E2_native_boost_time_column L h00 hLorentz x₁ x₂ y₁ y₂ hx hy
  have hR := c179_E2_native_boost_time_row L h00 hLorentz x₁ x₂ y₁ y₂ hx hy
  cases row <;> fin_cases i
  · exact hC.1
  · exact hC.2.1
  · exact hR.1
  · exact hR.2.1

private theorem c179_E2_time_unit_axis_zero (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (row : Bool) (i : Fin 2) :
    c179E2TimeEntry row i.succ (L c179E2TimeMatrixUnit) = 0 := by
  have h₀ : (1 : ℝ)^2 + 0^2 = 1 := by norm_num
  have h₁ : (0 : ℝ)^2 + 1^2 = 1 := by norm_num
  have hi : i.succ = (1 : Fin 3) ∨ i.succ = 2 := by fin_cases i <;> decide
  have hS : c179E2BoostS 1 = 0 := by norm_num [c179E2BoostS]
  have hI : c179E2TimeEntry row i.succ (L 1) = 0 := by
    cases row
    · have h := (c179_E2_native_boost_time_column L h00 hLorentz 1 0 1 0 h₀ h₀).2.2.2 1 i.succ hi
      rw [c179_E2_boost_one_identity,hS,zero_mul] at h
      exact h
    · have h := (c179_E2_native_boost_time_row L h00 hLorentz 1 0 1 0 h₀ h₀).2.2.2 1 i.succ hi
      rw [c179_E2_boost_one_identity,hS,zero_mul] at h
      exact h
  have hh := congrArg (fun X : CoverMatrix => c179E2TimeEntry row i.succ (L X))
    c179_E2_identity_decompose
  have hh' : c179E2TimeEntry row i.succ (L 1) =
      c179E2TimeEntry row i.succ (L c179E2TimeMatrixUnit) +
      c179E2TimeEntry row i.succ (L (c179E2SpatialTensor 1 0 1 0)) +
      c179E2TimeEntry row i.succ (L (c179E2SpatialTensor 0 1 0 1)) := by
    simpa only [map_add,c179_E2_axis_add] using hh
  rw [hI, c179_E2_spatial_tensor_axis_zero L h00 hLorentz 1 0 1 0 h₀ h₀ row i,
    c179_E2_spatial_tensor_axis_zero L h00 hLorentz 0 1 0 1 h₁ h₁ row i, add_zero,add_zero] at hh'
  exact hh'.symm

theorem c179_E2_original_null_axis_read (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x y : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1) (hy : c179E2SpatialNormSq y = 1)
    (row : Bool) (i : Fin 2) :
    c179E2TimeEntry row i.succ (L (c179E2NullVectorInput x y)) =
      ((c179E2XSpatialCoefficients L row).mulVec x +
        (c179E2YSpatialCoefficients L row).mulVec y) i := by
  have hp := c179_E2_spatial_tensor_axis_zero L h00 hLorentz (x 0) (x 1) (y 0) (y 1) hx hy row i
  have he := c179_E2_time_unit_axis_zero L h00 hLorentz row i
  have hO := congrArg (fun X : CoverMatrix => c179E2TimeEntry row i.succ (L X))
    (c179_E2_null_decompose x y)
  have hO' : c179E2TimeEntry row i.succ (L (c179E2NullVectorInput x y)) =
      c179E2TimeEntry row i.succ (L (c179E2OffDiagonal (x 0) (x 1) (y 0) (y 1))) := by
    simpa only [map_add,c179_E2_axis_add,hp,he,zero_add,add_zero] using hO
  exact hO'.trans (congrArg (fun v : Fin 2 → ℝ => v i)
    (c179_E2_spatial_coefficients_actual_read L row x y))

private theorem c179_E2_column_gram_coordinate (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : Aᵀ * A = 1) (i j : Fin 2) :
    (A.col i) 0 * (A.col j) 0 + (A.col i) 1 * (A.col j) 1 =
      if i=j then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X i j) hA
  simpa [Matrix.col,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.one_apply] using h

private theorem c179_E2_no_common_original_axis (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) (useY : Bool)
    (hRead : ∀ x y : Fin 2 → ℝ, c179E2SpatialNormSq x = 1 → c179E2SpatialNormSq y = 1 →
      (∀ i : Fin 2, (L (c179E2NullVectorInput x y)) i.succ 0 =
        (A.mulVec (if useY then y else x)) i) ∧
      (∀ j : Fin 2, (L (c179E2NullVectorInput x y)) 0 j.succ =
        (B.mulVec (if useY then y else x)) j)) :
    False := by
  have hProd (x y : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1)
      (hy : c179E2SpatialNormSq y = 1) (i j : Fin 2) :
      (L (c179E2NullVectorInput x y)) i.succ j.succ =
        (A.mulVec (if useY then y else x)) i * (B.mulVec (if useY then y else x)) j := by
    have hRank := (c179_E2_native_null_image_rank_one L h00 hLorentz
      (x 0) (x 1) (y 0) (y 1) hx hy).2 i.succ j.succ
    exact hRank.trans (congrArg₂ (· * ·) ((hRead x y hx hy).1 i) ((hRead x y hx hy).2 j))
  have hConst (x y : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1)
      (hy : c179E2SpatialNormSq y = 1) (i j : Fin 2) :
      (A.mulVec (if useY then y else x)) i * (B.mulVec (if useY then y else x)) j =
        (L c179E2TimeMatrixUnit) i.succ j.succ := by
    have hx' : c179E2SpatialNormSq (-x) = 1 := by
      simpa only [c179E2SpatialNormSq,Pi.neg_apply,neg_sq] using hx
    have hy' : c179E2SpatialNormSq (-y) = 1 := by
      simpa only [c179E2SpatialNormSq,Pi.neg_apply,neg_sq] using hy
    have hh := congrArg (fun X : CoverMatrix => (L X) i.succ j.succ) (c179_E2_null_sign_average x y)
    have he : (L (c179E2NullVectorInput x y)) i.succ j.succ +
        (L (c179E2NullVectorInput (-x) y)) i.succ j.succ +
        (L (c179E2NullVectorInput x (-y))) i.succ j.succ +
        (L (c179E2NullVectorInput (-x) (-y))) i.succ j.succ =
        4*(L c179E2TimeMatrixUnit) i.succ j.succ := by
      simpa only [map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using hh
    rw [hProd x y hx hy i j, hProd (-x) y hx' hy i j, hProd x (-y) hx hy' i j,
      hProd (-x) (-y) hx' hy' i j] at he
    have hFour (q : ℝ) (hq : q+q+q+q = 4*(L c179E2TimeMatrixUnit) i.succ j.succ) :
        q = (L c179E2TimeMatrixUnit) i.succ j.succ := by linarith only [hq]
    cases useY
    · change (A.mulVec x) i * (B.mulVec x) j = _
      apply hFour
      simpa [Matrix.mulVec_neg, Pi.neg_apply, neg_mul_neg] using he
    · change (A.mulVec y) i * (B.mulVec y) j = _
      apply hFour
      simpa [Matrix.mulVec_neg, Pi.neg_apply, neg_mul_neg] using he
  let e (j : Fin 2) : Fin 2 → ℝ := Pi.single j 1
  have hE (j : Fin 2) : c179E2SpatialNormSq (e j) = 1 := by
    fin_cases j <;> norm_num [e,c179E2SpatialNormSq,Pi.single_apply]
  have hEq (i j : Fin 2) : (A.col 0) i * (B.col 0) j = (A.col 1) i * (B.col 1) j := by
    have h₀ := hConst (e 0) (e 0) (hE 0) (hE 0) i j
    have h₁ := hConst (e 1) (e 1) (hE 1) (hE 1) i j
    simpa only [ite_self,e,Matrix.mulVec_single_one] using h₀.trans h₁.symm
  have hA₀ : (A.col 0) 0 * (A.col 0) 0 + (A.col 0) 1 * (A.col 0) 1 = 1 := by
    simpa using c179_E2_column_gram_coordinate A hA 0 0
  have hA₁ : (A.col 0) 0 * (A.col 1) 0 + (A.col 0) 1 * (A.col 1) 1 = 0 := by
    simpa using c179_E2_column_gram_coordinate A hA 0 1
  have hZ (j : Fin 2) : (B.col 0) j = 0 := by
    calc
      _ = ((A.col 0) 0 * (A.col 0) 0 + (A.col 0) 1 * (A.col 0) 1) * (B.col 0) j := by
        rw [hA₀,one_mul]
      _ = ((A.col 0) 0 * (A.col 1) 0 + (A.col 0) 1 * (A.col 1) 1) * (B.col 1) j := by
        linear_combination (A.col 0) 0 * hEq 0 j + (A.col 0) 1 * hEq 1 j
      _ = 0 := by rw [hA₁,zero_mul]
  have hB₀ := c179_E2_column_gram_coordinate B hB 0 0
  have hz0 : B 0 0 = 0 := hZ 0
  have hz1 : B 1 0 = 0 := hZ 1
  simp [Matrix.col_apply, hz0, hz1] at hB₀

/-- Exactly the direct or swapped case, on the original calibrated input axes. -/
theorem c179_E2_original_axes_use_distinct_inputs (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v) :
    let Xc := c179E2XSpatialCoefficients L false
    let Yc := c179E2YSpatialCoefficients L false
    let Xr := c179E2XSpatialCoefficients L true
    let Yr := c179E2YSpatialCoefficients L true
    (Xcᵀ*Xc=1 ∧ Yc=0 ∧ Xr=0 ∧ Yrᵀ*Yr=1) ∨
      (Xc=0 ∧ Ycᵀ*Yc=1 ∧ Xrᵀ*Xr=1 ∧ Yr=0) := by
  let Xc := c179E2XSpatialCoefficients L false
  let Yc := c179E2YSpatialCoefficients L false
  let Xr := c179E2XSpatialCoefficients L true
  let Yr := c179E2YSpatialCoefficients L true
  have hc : (Xcᵀ*Xc=1 ∧ Yc=0) ∨ (Xc=0 ∧ Ycᵀ*Yc=1) :=
    (c179_E2_native_axis_orthogonal_or_zero L h00 hLorentz false).2
  have hr : (Xrᵀ*Xr=1 ∧ Yr=0) ∨ (Xr=0 ∧ Yrᵀ*Yr=1) :=
    (c179_E2_native_axis_orthogonal_or_zero L h00 hLorentz true).2
  rcases hc with ⟨hc,hcz⟩ | ⟨hcz,hc⟩ <;> rcases hr with ⟨hr,hrz⟩ | ⟨hrz,hr⟩
  · exfalso
    apply c179_E2_no_common_original_axis L h00 hLorentz Xc Xr hc hr false
    intro x y hx hy
    constructor
    · intro i
      have hh : (L (c179E2NullVectorInput x y)) i.succ 0 =
          (Xc.mulVec x + Yc.mulVec y) i :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy false i
      change (L (c179E2NullVectorInput x y)) i.succ 0 = (Xc.mulVec x) i
      simpa only [hcz,Matrix.zero_mulVec,add_zero] using hh
    · intro j
      have hh : (L (c179E2NullVectorInput x y)) 0 j.succ =
          (Xr.mulVec x + Yr.mulVec y) j :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy true j
      change (L (c179E2NullVectorInput x y)) 0 j.succ = (Xr.mulVec x) j
      simpa only [hrz,Matrix.zero_mulVec,add_zero] using hh
  · exact Or.inl ⟨hc,hcz,hrz,hr⟩
  · exact Or.inr ⟨hcz,hc,hr,hrz⟩
  · exfalso
    apply c179_E2_no_common_original_axis L h00 hLorentz Yc Yr hc hr true
    intro x y hx hy
    constructor
    · intro i
      have hh : (L (c179E2NullVectorInput x y)) i.succ 0 =
          (Xc.mulVec x + Yc.mulVec y) i :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy false i
      change (L (c179E2NullVectorInput x y)) i.succ 0 = (Yc.mulVec y) i
      simpa only [hcz,Matrix.zero_mulVec,zero_add] using hh
    · intro j
      have hh : (L (c179E2NullVectorInput x y)) 0 j.succ =
          (Xr.mulVec x + Yr.mulVec y) j :=
        c179_E2_original_null_axis_read L h00 hLorentz x y hx hy true j
      change (L (c179E2NullVectorInput x y)) 0 j.succ = (Yr.mulVec y) j
      simpa only [hrz,Matrix.zero_mulVec,zero_add] using hh

end
end C179Cover
