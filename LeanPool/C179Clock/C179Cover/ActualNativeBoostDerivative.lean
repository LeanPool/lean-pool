/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualComparisonTranslatedDiagonalWords
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual Native Boost Derivative. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

/-- The diagonal matrix supported on the time axis and the boosted spatial axis. -/
def c179BoostCornerDiagonal : CoverMatrix :=
  !![1, 0, 0; 0, 0, 0; 0, 0, 1]

/-- The projection onto the spatial axis fixed by the reference boost. -/
def c179BoostMiddle : CoverMatrix :=
  !![0, 0, 0; 0, 1, 0; 0, 0, 0]

/-- The infinitesimal generator coupling the time axis and the boosted spatial axis. -/
def c179BoostGenerator : CoverMatrix :=
  !![0, 0, 1; 0, 0, 0; 1, 0, 0]

/-- The native real-parameter boost written using the even and odd diagonal coefficients. -/
def c179NativeRealBoostPath (a : ℝ) : CoverMatrix :=
  ((a ^ 2 + (a⁻¹) ^ 2) / 2) • c179BoostCornerDiagonal + c179BoostMiddle +
    ((a ^ 2 - (a⁻¹) ^ 2) / 2) • c179BoostGenerator

theorem c179_native_real_boost_path_at_unit (a : ℝˣ) :
    c179NativeRealBoostPath (a : ℝ) = actualDeckMatrix (c179NativeDiagonalLabel a) := by
  have ha : ((a⁻¹ : ℝˣ) : ℝ) = (a : ℝ)⁻¹ :=
    mul_left_cancel₀ a.ne_zero (a.mul_inv.trans a.mul_inv'.symm)
  rw [c179_native_diagonal_lorentz, ha]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179NativeRealBoostPath, c179BoostCornerDiagonal, c179BoostMiddle,
      c179BoostGenerator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem c179_native_real_boost_hasDerivAt :
    HasDerivAt (fun a : ℝ => fun i j : Fin 3 => c179NativeRealBoostPath a i j)
      ((2 : ℝ) • (fun i j : Fin 3 => c179BoostGenerator i j)) 1 := by
  have hSq : HasDerivAt (fun a : ℝ => a ^ 2) 2 1 := by
    convert (hasDerivAt_id' (1 : ℝ)).pow 2 using 1; norm_num
  have hInvSq : HasDerivAt (fun a : ℝ => (a⁻¹) ^ 2) (-2) 1 := by
    convert (hasDerivAt_inv (show (1 : ℝ) ≠ 0 by exact one_ne_zero)).pow 2 using 1; norm_num
  have hPlus : HasDerivAt (fun a : ℝ => (a ^ 2 + (a⁻¹) ^ 2) / 2) 0 1 := by
    convert (hSq.add hInvSq).div_const (2 : ℝ) using 1; norm_num
  have hMinus : HasDerivAt (fun a : ℝ => (a ^ 2 - (a⁻¹) ^ 2) / 2) 2 1 := by
    convert (hSq.sub hInvSq).div_const (2 : ℝ) using 1; norm_num
  have h := ((hPlus.smul_const (fun i j : Fin 3 => c179BoostCornerDiagonal i j)).add_const
    (fun i j : Fin 3 => c179BoostMiddle i j)).add
    (hMinus.smul_const (fun i j : Fin 3 => c179BoostGenerator i j))
  convert h using 1
  · funext a i j
    simp only [c179NativeRealBoostPath, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply]
  · simp only [zero_smul, zero_add]

/-- The reference boost conjugated by the Lorentz matrix of a native projective
transformation. -/
def c179NativeConjBoostPath (p : PGL(2, ℝ)) (a : ℝ) : CoverMatrix :=
  actualDeckMatrix p * c179NativeRealBoostPath a * actualDeckMatrix p⁻¹

theorem c179_native_conj_boost_path_at_unit (p : PGL(2, ℝ)) (a : ℝˣ) :
    c179NativeConjBoostPath p (a : ℝ) =
      actualDeckMatrix (p * c179NativeDiagonalLabel a * p⁻¹) := by
  rw [c179NativeConjBoostPath, c179_native_real_boost_path_at_unit,
    actual_deck_mul, actual_deck_mul]

theorem c179_native_conj_boost_hasDerivAt (p : PGL(2, ℝ)) :
    HasDerivAt (fun a : ℝ => fun i j : Fin 3 => c179NativeConjBoostPath p a i j)
      ((2 : ℝ) • (fun i j : Fin 3 =>
        (actualDeckMatrix p * c179BoostGenerator * actualDeckMatrix p⁻¹) i j)) 1 := by
  let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 3 → ℝ) :=
    c179TranslatedComparison (LinearMap.id : CoverMatrix →ₗ[ℝ] CoverMatrix) p p⁻¹
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
    c179_native_real_boost_hasDerivAt
  change HasDerivAt (fun a : ℝ => fun i j : Fin 3 => c179NativeConjBoostPath p a i j)
    ((actualDeckMatrix p * ((2 : ℝ) • c179BoostGenerator) * actualDeckMatrix p⁻¹ :
      CoverMatrix) : Fin 3 → Fin 3 → ℝ) 1 at h
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  convert h using 1

end
end C179Cover
