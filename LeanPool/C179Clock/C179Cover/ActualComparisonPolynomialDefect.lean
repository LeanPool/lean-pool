/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeLorentzScalar
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Basis
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Comparison Polynomial Defect. -/

@[expose] public section
namespace C179Cover

open Filter Set Metric Matrix Polynomial
open scoped Polynomial Topology BigOperators
noncomputable section

/-- The polynomial obtained by applying a real linear matrix readout entry by entry. -/
def c179MatrixReadPolynomial (L : CoverMatrix →ₗ[ℝ] ℝ)
    (N : Matrix (Fin 3) (Fin 3) ℝ[X]) : ℝ[X] :=
  ∑ i : Fin 3, ∑ j : Fin 3, Polynomial.C (L (Matrix.single i j 1)) * N i j

theorem c179_matrix_read_polynomial_eval (L : CoverMatrix →ₗ[ℝ] ℝ)
    (N : Matrix (Fin 3) (Fin 3) ℝ[X]) (a : ℝ) :
    (c179MatrixReadPolynomial L N).eval a = L (N.map (Polynomial.eval a)) := by
  let X : CoverMatrix := N.map (Polynomial.eval a)
  have hX : X = ∑ i : Fin 3, ∑ j : Fin 3, X i j • Matrix.single i j 1 := by
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, Matrix.single i j (X i j) := Matrix.matrix_eq_sum_single X
      _ = _ := by simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, L (Matrix.single i j 1) * X i j := by
      change (Polynomial.evalRingHom a)
        (∑ i : Fin 3, ∑ j : Fin 3, Polynomial.C (L (Matrix.single i j 1)) * N i j) = _
      simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, X,
        Matrix.map_apply]
    _ = L (∑ i : Fin 3, ∑ j : Fin 3, X i j • Matrix.single i j 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
    _ = L X := congrArg L hX.symm

/-- The selected coordinate of the transformed matrix acting on a fixed lifted port vector. -/
def c179PolynomialPhysicalCoord (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (z : CoverVector) (i : Fin 3) : CoverMatrix →ₗ[ℝ] ℝ where
  toFun X := ((T X).mulVec z) i
  map_add' X Y := by
    change ((T (X + Y)).mulVec z) i = ((T X).mulVec z) i + ((T Y).mulVec z) i
    simp only [T.map_add, Matrix.add_mulVec, Pi.add_apply]
  map_smul' a X := by
    change ((T (a • X)).mulVec z) i = a • ((T X).mulVec z) i
    simp only [T.map_smul, Matrix.smul_mulVec, Pi.smul_apply]

/-- The polynomial defect in Lorentz-pairing preservation after the matrix denominator is
cleared. -/
def c179ActualPolynomialDefect (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (N : Matrix (Fin 3) (Fin 3) ℝ[X]) (s : ℝ[X]) (x y : CoverVector) : ℝ[X] :=
  let f z i := c179MatrixReadPolynomial (c179PolynomialPhysicalCoord T z i) N
  f x 0 * f y 0 - f x 1 * f y 1 - f x 2 * f y 2 -
    s ^ 2 * Polynomial.C (lorentzPair x y)

theorem c179_actual_polynomial_defect_eval_scaled (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (N : Matrix (Fin 3) (Fin 3) ℝ[X]) (s : ℝ[X]) (x y : CoverVector)
    (a : ℝ) (M : CoverMatrix) (hM : N.map (Polynomial.eval a) = s.eval a • M) :
    (c179ActualPolynomialDefect T N s x y).eval a =
      (s.eval a) ^ 2 * (lorentzPair ((T M).mulVec x) ((T M).mulVec y) - lorentzPair x y) := by
  have hRead (z : CoverVector) (i : Fin 3) :
      (c179MatrixReadPolynomial (c179PolynomialPhysicalCoord T z i) N).eval a =
        s.eval a * ((T M).mulVec z) i := by
    rw [c179_matrix_read_polynomial_eval, hM]
    change ((T (s.eval a • M)).mulVec z) i = s.eval a * ((T M).mulVec z) i
    simp only [T.map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [c179ActualPolynomialDefect, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, hRead, lorentzPair]
  ring

theorem c179_real_polynomial_zero_of_neighborhood (P : ℝ[X])
    (h : ∀ᶠ a in 𝓝 (0 : ℝ), P.eval a = 0) : P = 0 := by
  have hN : {a : ℝ | P.eval a = 0} ∈ 𝓝 (0 : ℝ) := h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hi : (Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  apply Polynomial.eq_zero_of_infinite_isRoot P
  apply hi.mono
  intro a ha
  apply hball
  change dist a 0 < ε
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ha

end
end C179Cover
