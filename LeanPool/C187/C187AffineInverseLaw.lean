/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The exact quadratic remainder of the inverse of an affine operator. -/

@[expose] public section

namespace C187.PassB

/-- A right inverse at the perturbed coupling and a left inverse at zero give
the exact first-order remainder without a commutation hypothesis. -/
theorem affineInverse_firstOrder_remainder {A : Type*} [Ring A] [Algebra ℝ A]
    (B W P Q : A) (g : ℝ) (hPB : P * B = 1) (hAQ : (B + g • W) * Q = 1) :
    Q - P + g • (P * W * P) = g ^ 2 • ((P * W) * (P * W * Q)) := by
  have hDelta : Q - P = (-g) • (P * W * Q) := by
    calc
      Q - P = (P * B) * Q - P * ((B + g • W) * Q) := by rw [hPB, hAQ, one_mul, mul_one]
      _ = (-g) • (P * W * Q) := by
        rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_assoc, neg_smul]
        simp only [mul_assoc]
        abel
  calc
    Q - P + g • (P * W * P) = (-g) • (P * W * Q) + g • (P * W * P) :=
      congrArg (· + g • (P * W * P)) hDelta
    _ = (-g) • ((P * W) * (Q - P)) := by
      rw [mul_sub, smul_sub, neg_smul, neg_smul]
      abel
    _ = g ^ 2 • ((P * W) * (P * W * Q)) := by
      rw [hDelta, Algebra.mul_smul_comm, smul_smul]
      congr 1
      ring

/-- If both inverses have norm at most four, the operator-norm error is
quadratic with a constant determined by the actual interaction operator. -/
theorem affineInverse_firstOrder_norm_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (B W P Q : A) (g : ℝ) (hPB : P * B = 1) (hAQ : (B + g • W) * Q = 1)
    (hP : ‖P‖ ≤ 4) (hQ : ‖Q‖ ≤ 4) :
    ‖Q - P + g • (P * W * P)‖ ≤ 64 * g ^ 2 * ‖W‖ ^ 2 := by
  rw [affineInverse_firstOrder_remainder B W P Q g hPB hAQ, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hPW : ‖P * W‖ ≤ 4 * ‖W‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have hPWQ : ‖P * W * Q‖ ≤ (4 * ‖W‖) * 4 :=
    (norm_mul_le _ _).trans (mul_le_mul hPW hQ (norm_nonneg _) (by positivity))
  calc
    _ ≤ g ^ 2 * ((4 * ‖W‖) * ((4 * ‖W‖) * 4)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (norm_mul_le _ _).trans (mul_le_mul hPW hPWQ (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The same first-order law after compression from the graph to its state
space. In the physical application the right map is the adjoint of the
state projection. -/
theorem compressed_affineInverse_firstOrder_norm_le {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : X →L[ℝ] H) (K : H →L[ℝ] X) (B W : X →L[ℝ] X)
    (e₀ eg : X ≃L[ℝ] X) (g : ℝ)
    (h₀ : e₀.toContinuousLinearMap = B) (hg : eg.toContinuousLinearMap = B + g • W)
    (hP : ‖e₀.symm.toContinuousLinearMap‖ ≤ 4) (hQ : ‖eg.symm.toContinuousLinearMap‖ ≤ 4) :
    let P := e₀.symm.toContinuousLinearMap
    let Q := eg.symm.toContinuousLinearMap
    ‖J.comp (Q.comp K) - J.comp (P.comp K) + g • J.comp ((P * W * P).comp K)‖ ≤
      ‖J‖ * ‖K‖ * (64 * g ^ 2 * ‖W‖ ^ 2) := by
  let P := e₀.symm.toContinuousLinearMap
  let Q := eg.symm.toContinuousLinearMap
  have hPB : P * B = 1 := by
    rw [← h₀]
    ext x : 1
    exact e₀.symm_apply_apply x
  have hAQ : (B + g • W) * Q = 1 := by
    rw [← hg]
    ext x : 1
    exact eg.apply_symm_apply x
  let D := Q - P + g • (P * W * P)
  have heq : J.comp (D.comp K) =
      J.comp (Q.comp K) - J.comp (P.comp K) + g • J.comp ((P * W * P).comp K) := by
    simp only [D, ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul]
  change ‖J.comp (Q.comp K) - J.comp (P.comp K) + g • J.comp ((P * W * P).comp K)‖ ≤ _
  rw [← heq]
  have hD : ‖D‖ ≤ 64 * g ^ 2 * ‖W‖ ^ 2 :=
    affineInverse_firstOrder_norm_le B W P Q g hPB hAQ hP hQ
  calc
    ‖J.comp (D.comp K)‖ ≤ ‖J‖ * ‖D.comp K‖ :=
      ContinuousLinearMap.opNorm_comp_le J (D.comp K)
    _ ≤ ‖J‖ * ((64 * g ^ 2 * ‖W‖ ^ 2) * ‖K‖) :=
      mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le D K).trans (mul_le_mul_of_nonneg_right hD
            (norm_nonneg _)))
        (norm_nonneg _)
    _ = _ := by ring

end C187.PassB

end
