/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.UnitaryNorm

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
(known result; see Lib.DiscreteSeries.Haar.RegularRepL2).

This file: Real determinant of two-sided multiplication; basic API for U(J) and skew coordinates. -/

@[expose] public section

namespace GRH

open Matrix LinearMap Algebra Fintype IsHermInvolution Topology
variable {n} [Fintype n] {J x : Matrix n n ℂ} [IsHermInvolution J] (y : Matrix n n ℝ)

/-- For complex square matrices P of size m and Q of size n, the real-linear map X ↦ PXQ on
complex m×n matrices has determinant |det P|^(2n)·|det Q|^(2m). -/
lemma det_mulLeft_mulRight_real {m} [Fintype m] P Q : (mulRightLinearMap m ℝ Q ∘ₗ mulLeftLinearMap n
  ℝ P).det = ‖det P‖ ^ (2 * card n) * ‖(det Q : ℂ)‖ ^ (2 * card m) := by
  have matrixEntry (a : m) (b : n) (i : m) (j : n) :
      (P * of (Pi.single i (Pi.single j (1 : ℂ))) * Q) a b = P a i * Q j b := by
    have basisEntry : of (Pi.single i (Pi.single j (1 : ℂ))) = Matrix.single i j 1 := by
      ext row col
      by_cases hrow : row = i <;> by_cases hcol : col = j <;>
        simp [Matrix.single, hrow, hcol] <;> aesop
    rw [basisEntry, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  erw [(mulRightLinearMap m
  ℂ Q ∘ₗ mulLeftLinearMap ..).det_restrictScalars, ← det_toMatrix (stdBasis ℂ ..), congrArg det _,
  det_kronecker' P Qᵀ] <;>
    simp [← ext_iff, toMatrix_apply, stdBasis, norm_complex_eq, pow_mul, Complex.sq_norm,
      matrixEntry]

lemma exists_U_coe_eq : xᴴ * J * x = J → ∃ g : U J, g = x := (⟨U.of isUnit x ·, rfl⟩)

lemma isClosedEmbedding_U : IsClosedEmbedding (·.val.val : U J → _) :=
    U.isClosedEmbedding_mat isUnit

lemma continuous_U_iff_matrix {X} [TopologicalSpace X] {f : X → U J} : Continuous f ↔
  Continuous (f · |>.val.val) := isClosedEmbedding_U.continuous_iff

section

omit [Fintype n]

@[simp] lemma skewCoords_skewOfReal : skewCoords (skewOfReal y) = y :=
  ext (by simp [skewCoords, skewOfReal]; grind)

@[simp] lemma conjTranspose_skewOfReal : (skewOfReal y)ᴴ = -skewOfReal y :=
  ext (by simp [skewOfReal]; grind)

@[simp] lemma skewOfReal_skewCoords : xᴴ = -x → skewOfReal (skewCoords x) =
  x := by simp [skewCoords, skewOfReal, Complex.ext_iff, ← ext_iff]; grind

end

end GRH
