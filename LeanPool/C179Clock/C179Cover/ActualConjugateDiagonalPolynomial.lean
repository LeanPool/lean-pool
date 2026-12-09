/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualNativeDiagonalLaurent
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Conjugate Diagonal Polynomial. -/

@[expose] public section
namespace C179Cover

open Matrix Set UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane Polynomial
noncomputable section

/-- The leading matrix coefficient of the cleared diagonal boost representation. -/
def c179DiagonalCoeff4 : CoverMatrix :=
  !![1 / 2, 0, 1 / 2;
     0, 0, 0;
     1 / 2, 0, 1 / 2]

/-- The middle matrix coefficient of the cleared diagonal boost representation. -/
def c179DiagonalCoeff2 : CoverMatrix :=
  !![0, 0, 0;
     0, 1, 0;
     0, 0, 0]

/-- The constant matrix coefficient of the cleared diagonal boost representation. -/
def c179DiagonalCoeff0 : CoverMatrix :=
  !![1 / 2, 0, -(1 / 2);
     0, 0, 0;
     -(1 / 2), 0, 1 / 2]

theorem c179_native_diagonal_clear_denominator (s : ℝˣ) :
    (s : ℝ) ^ 2 • actualDeckMatrix (c179NativeDiagonalLabel s) =
      (s : ℝ) ^ 4 • c179DiagonalCoeff4 + (s : ℝ) ^ 2 • c179DiagonalCoeff2 +
        c179DiagonalCoeff0 := by
  let a : ℝ := s
  let b : ℝ := (s⁻¹ : ℝˣ)
  have hab : a * b = 1 := s.mul_inv
  have hsq : a ^ 2 * b ^ 2 = 1 := by
    rw [← mul_pow, hab, one_pow]
  have hPlus : a ^ 2 * ((a ^ 2 + b ^ 2) / 2) = (a ^ 4 + 1) / 2 := by
    calc
      _ = (a ^ 4 + a ^ 2 * b ^ 2) / 2 := by ring
      _ = _ := by rw [hsq]
  have hMinus : a ^ 2 * ((a ^ 2 - b ^ 2) / 2) = (a ^ 4 - 1) / 2 := by
    calc
      _ = (a ^ 4 - a ^ 2 * b ^ 2) / 2 := by ring
      _ = _ := by rw [hsq]
  rw [c179_native_diagonal_lorentz]
  change a ^ 2 • (!![(a ^ 2 + b ^ 2) / 2, 0, (a ^ 2 - b ^ 2) / 2;
    0, 1, 0;
    (a ^ 2 - b ^ 2) / 2, 0, (a ^ 2 + b ^ 2) / 2] : CoverMatrix) =
    a ^ 4 • c179DiagonalCoeff4 + a ^ 2 • c179DiagonalCoeff2 + c179DiagonalCoeff0
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179DiagonalCoeff4, c179DiagonalCoeff2, c179DiagonalCoeff0,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hPlus, hMinus] <;> ring

private theorem c179_polynomial_zero_on_expanding_powers (P : ℝ[X]) (a : ℝ)
    (ha : 1 < a) (hZeros : ∀ n : ℕ, P.eval (a ^ n) = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot P
  have hInf : (Set.range (fun n : ℕ => a ^ n)).Infinite :=
    Set.infinite_range_of_injective (pow_right_strictMono₀ ha).injective
  apply hInf.mono
  rintro _ ⟨n, rfl⟩
  exact hZeros n

theorem c179_original_comparison_lorentz_on_conjugate_diagonal
    (Λ : Subgroup PGL(2, ℝ)) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hGuest : ∀ g : Λ, ∀ x y : CoverVector,
      lorentzPair ((T (actualDeckMatrix (g : PGL(2, ℝ)))).mulVec x)
        ((T (actualDeckMatrix (g : PGL(2, ℝ)))).mulVec y) = lorentzPair x y)
    (q : PGL(2, ℝ)) (r : ℝˣ) (hr : 1 < (r : ℝ))
    (hg : q * c179NativeDiagonalLabel r * q⁻¹ ∈ Λ)
    (s : ℝˣ) (x y : CoverVector) :
    let M := T (actualDeckMatrix (q * c179NativeDiagonalLabel s * q⁻¹))
    lorentzPair (M.mulVec x) (M.mulVec y) = lorentzPair x y := by
  let C : CoverMatrix →ₗ[ℝ] CoverMatrix := {
    toFun := fun X => actualDeckMatrix q * X * actualDeckMatrix q⁻¹
    map_add' X Y := by
      change actualDeckMatrix q * (X + Y) * actualDeckMatrix q⁻¹ =
        actualDeckMatrix q * X * actualDeckMatrix q⁻¹ +
          actualDeckMatrix q * Y * actualDeckMatrix q⁻¹
      rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' a X := by
      change actualDeckMatrix q * (a • X) * actualDeckMatrix q⁻¹ =
        a • (actualDeckMatrix q * X * actualDeckMatrix q⁻¹)
      rw [Matrix.mul_smul, Matrix.smul_mul] }
  let L := T.comp C
  have hConj (a : ℝˣ) :
      L (actualDeckMatrix (c179NativeDiagonalLabel a)) =
        T (actualDeckMatrix (q * c179NativeDiagonalLabel a * q⁻¹)) := by
    change T (actualDeckMatrix q * actualDeckMatrix (c179NativeDiagonalLabel a) *
      actualDeckMatrix q⁻¹) = _
    rw [actual_deck_mul, actual_deck_mul]
  let f (z : CoverVector) (i : Fin 3) : ℝ[X] :=
    Polynomial.C ((L c179DiagonalCoeff4).mulVec z i) * Polynomial.X ^ 4 +
      Polynomial.C ((L c179DiagonalCoeff2).mulVec z i) * Polynomial.X ^ 2 +
      Polynomial.C ((L c179DiagonalCoeff0).mulVec z i)
  have hEvalCoord (a : ℝ) (z : CoverVector) (i : Fin 3) :
      (f z i).eval a =
        (L (a ^ 4 • c179DiagonalCoeff4 + a ^ 2 • c179DiagonalCoeff2 +
          c179DiagonalCoeff0)).mulVec z i := by
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, L.map_add, L.map_smul, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hActualCoord (a : ℝˣ) (z : CoverVector) (i : Fin 3) :
      (f z i).eval (a : ℝ) = (a : ℝ) ^ 2 *
        ((T (actualDeckMatrix (q * c179NativeDiagonalLabel a * q⁻¹))).mulVec z) i := by
    simp only [hEvalCoord, ← c179_native_diagonal_clear_denominator a, L.map_smul, hConj,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  let P : ℝ[X] :=
    f x 0 * f y 0 - f x 1 * f y 1 - f x 2 * f y 2 -
      Polynomial.X ^ 4 * Polynomial.C (lorentzPair x y)
  have hEval (a : ℝˣ) :
      P.eval (a : ℝ) = (a : ℝ) ^ 4 *
        (lorentzPair ((T (actualDeckMatrix (q * c179NativeDiagonalLabel a * q⁻¹))).mulVec x)
          ((T (actualDeckMatrix (q * c179NativeDiagonalLabel a * q⁻¹))).mulVec y) -
          lorentzPair x y) := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hActualCoord, lorentzPair]
    ring
  have hZeros (n : ℕ) : P.eval ((r : ℝ) ^ n) = 0 := by
    have hn : q * c179NativeDiagonalLabel (r ^ n) * q⁻¹ ∈ Λ := by
      rw [← c179_native_diagonal_power_conjugacy q r n]
      exact Λ.pow_mem hg n
    have hh : lorentzPair
          ((T (actualDeckMatrix (q * c179NativeDiagonalLabel (r ^ n) * q⁻¹))).mulVec x)
          ((T (actualDeckMatrix (q * c179NativeDiagonalLabel (r ^ n) * q⁻¹))).mulVec y) =
          lorentzPair x y := hGuest ⟨_, hn⟩ x y
    rw [← Units.val_pow_eq_pow_val r n, hEval, hh, sub_self, mul_zero]
  have hP : P = 0 := c179_polynomial_zero_on_expanding_powers P (r : ℝ) hr hZeros
  have hs : P.eval (s : ℝ) = 0 := by rw [hP, Polynomial.eval_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((hEval s).symm.trans hs)).resolve_left
    (pow_ne_zero _ s.ne_zero))

end
end C179Cover
