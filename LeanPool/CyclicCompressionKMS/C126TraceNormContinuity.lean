/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126TraceNormCore
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Continuity of the finite-matrix trace norm

The trace norm is the sum of singular values in C126TraceNormCore.traceNorm.
The ordinary Euclidean operator norm of the raw finite Pi matrix supplies
a local continuity bound. The later trace-norm inequalities carry no
dimension factor from this argument.
-/

@[expose] public section

noncomputable section
namespace C126TraceNormContinuity

open C126TypedCyclicDraft C126TraceNormCore
open scoped BigOperators InnerProductSpace Topology

/-- The actual Euclidean operator of X, bundled as a continuous linear function
of X in the existing finite Pi topology. Both continuity conversions use only
ordinary finite-dimensional linear continuity. -/
def matrixOperator {A : Type} [Fintype A] :
    Mat A →L[ℂ] (EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) := by
  classical
  exact
    (((LinearMap.toContinuousLinearMap :
      (EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A) ≃ₗ[ℂ]
        (EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)).toLinearMap).comp
      (Matrix.toEuclideanLin : Matrix A A ℂ ≃ₗ[ℂ]
        (EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ A)).toLinearMap).toContinuousLinearMap

/-- Exact coordinate/operator binding: no alternate matrix norm definition. -/
@[simp] theorem matrixOperator_apply {A : Type} [Fintype A] (X : Mat A) :
    matrixOperator X = (by
      classical
      exact (Matrix.toEuclideanLin X).toContinuousLinearMap) := rfl

/-- A finite auxiliary majorant for the actual trace norm. The attained dual
witness and a fixed standard orthonormal basis suffice; no spectral basis needs
to vary continuously. Valid also when A is empty. -/
theorem traceNorm_le_card_mul_opNorm {A : Type} [Fintype A] (X : Mat A) :
    traceNorm X ≤ (Fintype.card A : ℝ) * ‖matrixOperator X‖ := by
  classical
  let b : OrthonormalBasis A ℂ (EuclideanSpace ℂ A) := EuclideanSpace.basisFun A ℂ
  obtain ⟨B, hB, hEq⟩ := exists_dualPair_eq_traceNorm X
  rw [← hEq]
  change (complexPair B (Matrix.toEuclideanLin X)).re ≤ _
  calc
    (complexPair B (Matrix.toEuclideanLin X)).re ≤
        ‖complexPair B (Matrix.toEuclideanLin X)‖ := Complex.re_le_norm _
    _ = ‖∑ i : A, inner ℂ (B (b i)) ((matrixOperator X) (b i))‖ := by
      rw [complexPair_eq_sum B (Matrix.toEuclideanLin X) b]
      rfl
    _ ≤ ∑ i : A, ‖inner ℂ (B (b i)) ((matrixOperator X) (b i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : A, ‖matrixOperator X‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hb : ‖B (b i)‖ ≤ 1 := by
        simpa only [OrthonormalBasis.norm_eq_one, mul_one] using
          B.le_of_opNorm_le hB (b i)
      have hX : ‖(matrixOperator X) (b i)‖ ≤ ‖matrixOperator X‖ := by
        simpa only [OrthonormalBasis.norm_eq_one, mul_one] using
          (matrixOperator X).le_opNorm (b i)
      calc
        ‖inner ℂ (B (b i)) ((matrixOperator X) (b i))‖ ≤
            ‖B (b i)‖ * ‖(matrixOperator X) (b i)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖matrixOperator X‖ :=
          mul_le_mul hb hX (norm_nonneg _) zero_le_one
        _ = ‖matrixOperator X‖ := one_mul _
    _ = (Fintype.card A : ℝ) * ‖matrixOperator X‖ := by simp

/-- The genuine reverse-triangle estimate from the actual core triangle and
negation theorems. It is not an assumed norm field. -/
theorem traceNorm_abs_sub_le {A : Type} [Fintype A] (X Y : Mat A) :
    |traceNorm X - traceNorm Y| ≤ traceNorm (X - Y) := by
  have hXY := traceNorm_add_le (X - Y) Y
  rw [sub_add_cancel] at hXY
  have hYX := traceNorm_add_le (Y - X) X
  rw [sub_add_cancel] at hYX
  rw [show Y - X = -(X - Y) by abel, traceNorm_neg] at hYX
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of precisely the actual singular-value-sum traceNorm, for all
finite square complex Pi matrices in their original topology. -/
theorem continuous_traceNorm {A : Type} [Fintype A] :
    Continuous (fun X : Mat A => traceNorm X) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro X
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hBound : ∀ Y : Mat A,
      dist (traceNorm Y) (traceNorm X) ≤
        (Fintype.card A : ℝ) * ‖matrixOperator (Y - X)‖ := by
    intro Y
    rw [Real.dist_eq]
    exact (traceNorm_abs_sub_le Y X).trans (traceNorm_le_card_mul_opNorm (Y - X))
  apply squeeze_zero (fun _Y => dist_nonneg) hBound
  have hContinuous : Continuous (fun Y : Mat A =>
      (Fintype.card A : ℝ) * ‖matrixOperator (Y - X)‖) :=
    continuous_const.mul
      ((matrixOperator.continuous.comp (continuous_id.sub continuous_const)).norm)
  have hLimit : Filter.Tendsto
      (fun Y : Mat A => (Fintype.card A : ℝ) * ‖matrixOperator (Y - X)‖)
      (𝓝 X) (𝓝 ((Fintype.card A : ℝ) * ‖matrixOperator (X - X)‖)) :=
    hContinuous.continuousAt
  simpa only [sub_self, map_zero, norm_zero, mul_zero] using hLimit

/-- Exact inhabitant of the supplied continuous-cyclic glue's normContinuous
parameter. No import of that conditional target or its conclusions is needed. -/
theorem normContinuous :
    ∀ {A : Type} [Fintype A], Continuous (fun X : Mat A => traceNorm X) := by
  intro A instA
  exact continuous_traceNorm

end C126TraceNormContinuity
