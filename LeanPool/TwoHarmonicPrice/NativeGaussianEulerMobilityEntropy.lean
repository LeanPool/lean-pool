/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianEulerMoments
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Mobility energy of the actual signed Gaussian Euler transition -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ProbabilityTheory BigOperators

namespace C201.AppendixB.Path

/-- The explicit driver control realizes the given current and its squared
norm gives the inverse-mobility energy. Here the mobility is σσᵀ and the
driver dimension may differ from the state dimension. -/
theorem gaussianEuler_mobilityControl {d I : Type*} [Fintype d] [DecidableEq d] [Fintype I]
    (σ : Matrix d I ℝ) (u : d → ℝ) (hM : (σ * σ.transpose).PosDef) :
    let w := ((σ * σ.transpose)⁻¹).mulVec u
    let c := σ.transpose.mulVec w
    σ.mulVec c = u ∧ (∑ j, c j ^ 2) = dotProduct u w := by
  let M := σ * σ.transpose
  let w := (M⁻¹).mulVec u
  let c := σ.transpose.mulVec w
  change σ.mulVec c = u ∧ (∑ j, c j ^ 2) = dotProduct u w
  have hDet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hCurrent : σ.mulVec c = u := by
    calc
      σ.mulVec c = M.mulVec w := Matrix.mulVec_mulVec w σ σ.transpose
      _ = (M * M⁻¹).mulVec u := Matrix.mulVec_mulVec u M M⁻¹
      _ = u := by rw [Matrix.mul_nonsing_inv M hDet, Matrix.one_mulVec]
  refine ⟨hCurrent, ?_⟩
  calc
    (∑ j, c j ^ 2) = dotProduct c c := by simp only [dotProduct, pow_two]
    _ = dotProduct w (σ.mulVec c) := Matrix.dotProduct_transpose_mulVec σ c w
    _ = dotProduct u w := by rw [hCurrent, dotProduct_comm]

/-- At a common state with positive definite mobility M=σσᵀ, the native
forward-versus-minus Euler KL is bounded by the duration times vᵀM⁻¹v. -/
theorem nativeGaussianEulerStepLaw_klDiv_le_mobilityEnergy {d I : Type*} [Fintype d]
    [DecidableEq d] [Fintype I] (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ)
    (x : d → ℝ) (h : ℝ≥0) (hh : 0 < h) (hM : (σ x * (σ x).transpose).PosDef) :
    klDiv (nativeGaussianEulerStepLaw .forward β v σ x h)
        (nativeGaussianEulerStepLaw .reversed β v σ x h) ≤
      ENNReal.ofReal
        ((h : ℝ) * dotProduct (v x) (((σ x * (σ x).transpose)⁻¹).mulVec (v x))) := by
  let w := ((σ x * (σ x).transpose)⁻¹).mulVec (v x)
  let c := (σ x).transpose.mulVec w
  have hc : (σ x).mulVec c = v x ∧ (∑ j, c j ^ 2) = dotProduct (v x) w :=
    gaussianEuler_mobilityControl (σ x) (v x) hM
  have hCurrent (i : d) : v x i = ∑ j, σ x i j * c j := (congrFun hc.1 i).symm
  calc
    _ ≤ ENNReal.ofReal ((h : ℝ) * ∑ j, c j ^ 2) :=
      nativeGaussianEulerStepLaw_klDiv_le β v σ x h hh c hCurrent
    _ = _ := by rw [hc.2]

/-- The same native transition has covariance 2hM for every sign, with
literal mobility matrix M=σσᵀ. -/
theorem nativeGaussianEulerStepLaw_covariance_mobility {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ)
    (x : d → ℝ) (h : ℝ≥0) (i j : d) :
    cov[fun y ↦ y i, fun y ↦ y j; nativeGaussianEulerStepLaw sign β v σ x h] =
      (2 * (h : ℝ)) * (σ x * (σ x).transpose) i j := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
    nativeGaussianEulerStepLaw_covariance sign β v σ x h i j

end C201.AppendixB.Path
