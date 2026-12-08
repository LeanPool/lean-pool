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

/-! Appendix E: Actual E2 Native Null Rank One. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

/-- Exactly (1,x)ᵀ(1,y), in the original Lorentz coordinates. -/
def c179E2NullInput (x₁ x₂ y₁ y₂ : ℝ) : CoverMatrix :=
  !![1,y₁,y₂; x₁,x₁*y₁,x₁*y₂; x₂,x₂*y₁,x₂*y₂]

/-- Literal middle coefficient of the positive native boost after clearing 2t. -/
def c179E2NativeBoostMiddle (x₁ x₂ y₁ y₂ : ℝ) : CoverMatrix :=
  let H := c179E2RotationH x₁ x₂ y₁ y₂
  !![0,0,0;
     0,2*(H 0 0 - x₁*y₁),2*(H 0 1 - x₁*y₂);
     0,2*(H 1 0 - x₂*y₁),2*(H 1 1 - x₂*y₂)]

private theorem c179_E2_boost_scaled_coeffs (r : ℝˣ) :
    let t := (r : ℝ)^2
    (2*t)*c179E2BoostC r = t^2+1 ∧ (2*t)*c179E2BoostS r = t^2-1 := by
  have hInv : (r : ℝ) * ((r⁻¹ : ℝˣ) : ℝ) = 1 := r.mul_inv
  constructor
  · unfold c179E2BoostC
    calc
      _ = ((r : ℝ)^2)^2 + ((r : ℝ) * ((r⁻¹ : ℝˣ) : ℝ))^2 := by ring
      _ = _ := by rw [hInv, one_pow]
  · unfold c179E2BoostS
    calc
      _ = ((r : ℝ)^2)^2 - ((r : ℝ) * ((r⁻¹ : ℝˣ) : ℝ))^2 := by ring
      _ = _ := by rw [hInv, one_pow]

theorem c179_E2_native_boost_quadratic (x₁ x₂ y₁ y₂ : ℝ) (r : ℝˣ) :
    let t := (r : ℝ)^2
    (2*t) • c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r =
      t^2 • c179E2NullInput x₁ x₂ y₁ y₂ +
        t • c179E2NativeBoostMiddle x₁ x₂ y₁ y₂ +
        c179E2NullInput (-x₁) (-x₂) (-y₁) (-y₂) := by
  let t := (r : ℝ)^2
  let c := c179E2BoostC r
  let s := c179E2BoostS r
  let H := c179E2RotationH x₁ x₂ y₁ y₂
  have hc : (2*t)*c = t^2+1 := (c179_E2_boost_scaled_coeffs r).1
  have hs : (2*t)*s = t^2-1 := (c179_E2_boost_scaled_coeffs r).2
  have hO (z : ℝ) : (2*t)*(s*z) = t^2*z + -z := by linear_combination z * hs
  have hD (p q : ℝ) : (2*t)*(p+(c-1)*q) = t^2*q + t*(2*(p-q)) + q := by
    linear_combination q * hc
  change (2*t) • c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r =
    t^2 • c179E2NullInput x₁ x₂ y₁ y₂ + t • c179E2NativeBoostMiddle x₁ x₂ y₁ y₂ +
    c179E2NullInput (-x₁) (-x₂) (-y₁) (-y₂)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change (2*t)*c = (t^2*1 + t*0) + 1
    simpa only [mul_one, mul_zero, add_zero] using hc
  · change (2*t)*(s*y₁) = (t^2*y₁ + t*0) + -y₁
    simpa only [mul_zero, add_zero] using hO y₁
  · change (2*t)*(s*y₂) = (t^2*y₂ + t*0) + -y₂
    simpa only [mul_zero, add_zero] using hO y₂
  · change (2*t)*(s*x₁) = (t^2*x₁ + t*0) + -x₁
    simpa only [mul_zero, add_zero] using hO x₁
  · change (2*t)*(H 0 0+(c-1)*x₁*y₁) =
      t^2*(x₁*y₁)+t*(2*(H 0 0-x₁*y₁))+(-x₁)*(-y₁)
    simpa only [mul_assoc, neg_mul_neg] using hD (H 0 0) (x₁*y₁)
  · change (2*t)*(H 0 1+(c-1)*x₁*y₂) =
      t^2*(x₁*y₂)+t*(2*(H 0 1-x₁*y₂))+(-x₁)*(-y₂)
    simpa only [mul_assoc, neg_mul_neg] using hD (H 0 1) (x₁*y₂)
  · change (2*t)*(s*x₂) = (t^2*x₂ + t*0) + -x₂
    simpa only [mul_zero, add_zero] using hO x₂
  · change (2*t)*(H 1 0+(c-1)*x₂*y₁) =
      t^2*(x₂*y₁)+t*(2*(H 1 0-x₂*y₁))+(-x₂)*(-y₁)
    simpa only [mul_assoc, neg_mul_neg] using hD (H 1 0) (x₂*y₁)
  · change (2*t)*(H 1 1+(c-1)*x₂*y₂) =
      t^2*(x₂*y₂)+t*(2*(H 1 1-x₂*y₂))+(-x₂)*(-y₂)
    simpa only [mul_assoc, neg_mul_neg] using hD (H 1 1) (x₂*y₂)

private theorem c179_E2_fourth_coeff_from_native_units (a b c d e : ℝ)
    (h : ∀ r : ℝˣ, let t := (r : ℝ)^2; a*t^4+b*t^3+c*t^2+d*t+e=0) :
    a = 0 := by
  let u₂ := Units.mk0 (2 : ℝ) (by norm_num)
  let u₃ := Units.mk0 (3 : ℝ) (by norm_num)
  let u₄ := Units.mk0 (4 : ℝ) (by norm_num)
  let u₅ := Units.mk0 (5 : ℝ) (by norm_num)
  have h₁ := h 1
  have h₂ := h u₂
  have h₃ := h u₃
  have h₄ := h u₄
  have h₅ := h u₅
  norm_num [u₂,u₃,u₄,u₅,Units.val_mk0] at h₁ h₂ h₃ h₄ h₅
  linear_combination (1/8640 : ℝ)*h₁ - (1/3780 : ℝ)*h₂ + (1/4480 : ℝ)*h₃ -
    (1/11340 : ℝ)*h₄ + (1/72576 : ℝ)*h₅

private theorem c179_E2_quad_pair (P Q R U V W : CoverVector) (t : ℝ) :
    lorentzPair (t^2 • P + t • Q + R) (t^2 • U + t • V + W) =
      lorentzPair P U * t^4 + (lorentzPair P V + lorentzPair Q U)*t^3 +
        (lorentzPair P W + lorentzPair Q V + lorentzPair R U)*t^2 +
        (lorentzPair Q W + lorentzPair R V)*t + lorentzPair R W := by
  simp only [lorentzPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem c179_E2_pair_scale_both (u v : CoverVector) (s : ℝ) :
    lorentzPair (s • u) (s • v) = s^2 * lorentzPair u v := by
  simp only [lorentzPair, Pi.smul_apply, smul_eq_mul]
  ring

theorem c179_E2_native_null_image_pair
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1)
    (i j : Fin 3) :
    let M := L (c179E2NullInput x₁ x₂ y₁ y₂)
    lorentzPair (M.col i) (M.col j) = 0 := by
  let P := L (c179E2NullInput x₁ x₂ y₁ y₂)
  let Q := L (c179E2NativeBoostMiddle x₁ x₂ y₁ y₂)
  let R := L (c179E2NullInput (-x₁) (-x₂) (-y₁) (-y₂))
  let ei : CoverVector := Pi.single i 1
  let ej : CoverVector := Pi.single j 1
  let k := lorentzPair ei ej
  apply c179_E2_fourth_coeff_from_native_units
    (lorentzPair (P.col i) (P.col j))
    (lorentzPair (P.col i) (Q.col j) + lorentzPair (Q.col i) (P.col j))
    (lorentzPair (P.col i) (R.col j) + lorentzPair (Q.col i) (Q.col j) +
      lorentzPair (R.col i) (P.col j) - 4*k)
    (lorentzPair (Q.col i) (R.col j) + lorentzPair (R.col i) (Q.col j))
    (lorentzPair (R.col i) (R.col j))
  intro r
  let t := (r : ℝ)^2
  let M := L (c179E2RotatedBoostMatrix x₁ x₂ y₁ y₂ r)
  obtain ⟨A,hA,hRead⟩ := c179_E2_independent_native_rotated_boost x₁ x₂ y₁ y₂ hx hy r
  have hm : lorentzPair (M.col i) (M.col j) = k := by
    have hh := hLorentz A hA ei ej
    change lorentzPair ((L (actualDeckMatrix (ProjGenLinGroup.mk A))).mulVec (Pi.single i 1))
      ((L (actualDeckMatrix (ProjGenLinGroup.mk A))).mulVec (Pi.single j 1)) = k at hh
    rw [hRead, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hh
    exact hh
  have hl (n : Fin 3) : (2*t) • M.col n = t^2 • P.col n + t • Q.col n + R.col n := by
    funext m
    have hh := congrArg (fun X : CoverMatrix => (L X) m n)
      (c179_E2_native_boost_quadratic x₁ x₂ y₁ y₂ r)
    simpa only [P, Q, R, M, t, Matrix.col, Matrix.transpose_apply, map_add, map_smul,
      Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hh
  have hh := c179_E2_quad_pair (P.col i) (Q.col i) (R.col i) (P.col j) (Q.col j) (R.col j) t
  rw [← hl i, ← hl j, c179_E2_pair_scale_both, hm] at hh
  change lorentzPair (P.col i) (P.col j)*t^4 +
      (lorentzPair (P.col i) (Q.col j) + lorentzPair (Q.col i) (P.col j))*t^3 +
      (lorentzPair (P.col i) (R.col j) + lorentzPair (Q.col i) (Q.col j) +
        lorentzPair (R.col i) (P.col j)-4*k)*t^2 +
      (lorentzPair (Q.col i) (R.col j) + lorentzPair (R.col i) (Q.col j))*t +
      lorentzPair (R.col i) (R.col j) = 0
  linear_combination -hh

/-- With time entry one, pairwise-null columns are all proportional to column zero. -/
theorem c179_E2_rank_one_read_of_null (M : CoverMatrix) (h00 : M 0 0 = 1)
    (h : ∀ i j : Fin 3, lorentzPair (M.col i) (M.col j) = 0) (i j : Fin 3) :
    M i j = M i 0 * M 0 j := by
  have hJ := h j j
  have hP := h j 0
  have hZ := h 0 0
  simp only [lorentzPair, Matrix.col, Matrix.transpose_apply, h00] at hJ hP hZ
  have hz : (M 1 j - M 1 0 * M 0 j)^2 + (M 2 j - M 2 0 * M 0 j)^2 = 0 := by
    linear_combination -hJ + (2*M 0 j)*hP - (M 0 j)^2*hZ
  have h₁ : M 1 j - M 1 0 * M 0 j = 0 := sq_eq_zero_iff.mp
    (by nlinarith only [hz, sq_nonneg (M 2 j - M 2 0 * M 0 j)])
  have h₂ : M 2 j - M 2 0 * M 0 j = 0 := sq_eq_zero_iff.mp
    (by nlinarith only [hz, sq_nonneg (M 1 j - M 1 0 * M 0 j)])
  fin_cases i
  · change M 0 j = M 0 0 * M 0 j
    rw [h00, one_mul]
  · exact sub_eq_zero.mp h₁
  · exact sub_eq_zero.mp h₂

theorem c179_E2_native_null_image_rank_one
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1) :
    let M := L (c179E2NullInput x₁ x₂ y₁ y₂)
    M 0 0 = 1 ∧ ∀ i j : Fin 3, M i j = M i 0 * M 0 j :=
  ⟨h00 _, c179_E2_rank_one_read_of_null _ (h00 _)
    (c179_E2_native_null_image_pair L hLorentz x₁ x₂ y₁ y₂ hx hy)⟩

end
end C179Cover
