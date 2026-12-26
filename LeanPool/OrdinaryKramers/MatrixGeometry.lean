/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import Mathlib.Tactic.Module

/-!
# Matrix geometry for Kramers ground-space spectroscopy

The real gain alignment and complex projector reconstruction use the same equal-Gram
isometry and its zero extension. The operator estimates apply also to singular Grams.
-/

@[expose] public section

open Matrix
noncomputable section

namespace GRR01.MatrixGeometry

private theorem sqrt_add_scalar_le {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    CFC.sqrt (a + t • 1) ≤ CFC.sqrt a + Real.sqrt t • 1 := by
  have hX : 0 ≤ CFC.sqrt a + Real.sqrt t • (1 : A) :=
    add_nonneg (CFC.sqrt_nonneg a) (smul_nonneg (Real.sqrt_nonneg _) zero_le_one)
  have hexp : (CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2 =
      a + t • 1 + (2 * Real.sqrt t) • CFC.sqrt a := by
    rw [pow_two, add_mul, mul_add, mul_add]
    simp only [CFC.sqrt_mul_sqrt_self a ha, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, smul_smul, Real.mul_self_sqrt ht]
    module
  have hsquare : a + t • (1 : A) ≤ (CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2 := by
    rw [hexp]
    exact le_add_of_nonneg_right (smul_nonneg (by positivity) (CFC.sqrt_nonneg a))
  calc
    CFC.sqrt (a + t • 1) ≤ CFC.sqrt ((CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2) :=
      CFC.monotone_sqrt hsquare
    _ = CFC.sqrt a + Real.sqrt t • (1 : A) := CFC.sqrt_sq _ hX

private theorem sqrt_sub_le_scalar {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt a - CFC.sqrt b ≤ Real.sqrt ‖a - b‖ • (1 : A) := by
  have hab : a ≤ b + ‖a - b‖ • (1 : A) := by
    have hd := IsSelfAdjoint.le_algebraMap_norm_self (a - b)
      (ha.isSelfAdjoint.sub hb.isSelfAdjoint)
    rw [Algebra.algebraMap_eq_smul_one] at hd
    exact (sub_le_iff_le_add').mp hd
  have hm := (CFC.monotone_sqrt hab).trans (sqrt_add_scalar_le b hb _ (norm_nonneg _))
  exact (sub_le_iff_le_add').mpr hm

/-- Operator square-root Hölder estimate, including at singular positive operators. -/
theorem sqrt_holder {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖CFC.sqrt a - CFC.sqrt b‖ ≤ Real.sqrt ‖a - b‖ := by
  have hu := sqrt_sub_le_scalar a b ha hb
  have hl : -(Real.sqrt ‖a - b‖ • (1 : A)) ≤ CFC.sqrt a - CFC.sqrt b := by
    have hh := sqrt_sub_le_scalar b a hb ha
    rw [norm_sub_rev] at hh
    simpa only [neg_sub] using neg_le_neg hh
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu
    ((CFC.sqrt_nonneg a).isSelfAdjoint.sub (CFC.sqrt_nonneg b).isSelfAdjoint)
  simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    max_self, mul_one, norm_one] using hn

section Matrix

variable {𝕜 n d e : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [Fintype d] [Fintype e]

theorem equalGram_inner (A : Matrix d n 𝕜) (B : Matrix e n 𝕜)
    (h : Aᴴ * A = Bᴴ * B) (x y : EuclideanSpace 𝕜 n) :
    inner 𝕜 (A.toEuclideanLin x) (A.toEuclideanLin y) =
      inner 𝕜 (B.toEuclideanLin x) (B.toEuclideanLin y) := by
  classical
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change inner 𝕜 x ((Aᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin) y) =
    inner 𝕜 x ((Bᴴ.toEuclideanLin ∘ₗ B.toEuclideanLin) y)
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, h]

theorem equalGram_norm (A : Matrix d n 𝕜) (B : Matrix e n 𝕜)
    (h : Aᴴ * A = Bᴴ * B) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜),
    equalGram_inner A B h x x]

open scoped Matrix.Norms.L2Operator in
theorem frame_norm_one {n d : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype d] (Q : Matrix d n ℂ) (hQ : Qᴴ * Q = 1) : ‖Q‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Q
  rw [hQ, norm_one] at h
  nlinarith [norm_nonneg Q]

end Matrix

section Range

variable {𝕜 V E F : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable (T : V →ₗ[𝕜] E) (S : V →ₗ[𝕜] F) (hn : ∀ x, ‖T x‖ = ‖S x‖)

/-- The canonical isometry from the first factor range into the second ambient space. -/
def rangeIsometry : T.range →ₗᵢ[𝕜] F :=
  S.range.subtypeₗᵢ.comp
    (TauCeti.rangeEquivOfInnerEq (S := T) (T := S) (fun x y => by
      rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
      simp only [← map_add, ← map_sub, ← map_smul, hn])).toLinearIsometry

theorem rangeIsometry_image (x : V) :
    rangeIsometry T S hn ⟨T x, LinearMap.mem_range_self T x⟩ = S x := by
  simp [rangeIsometry]

variable [FiniteDimensional 𝕜 E]

/-- Extend the factor range isometry by zero on the orthogonal complement. -/
def spanMap : E →L[𝕜] F :=
  (rangeIsometry T S hn).toContinuousLinearMap.comp T.range.orthogonalProjectionOnto

theorem spanMap_image (x : V) : spanMap T S hn (T x) = S x := by
  change rangeIsometry T S hn (T.range.orthogonalProjectionOnto (T x)) = S x
  rw [T.range.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨T x, LinearMap.mem_range_self T x⟩, rangeIsometry_image]

theorem spanMap_norm_le : ‖spanMap T S hn‖ ≤ 1 := by
  apply (spanMap T S hn).opNorm_le_bound zero_le_one
  intro x
  change ‖rangeIsometry T S hn (T.range.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
  rw [LinearIsometry.norm_map, one_mul]
  exact T.range.norm_orthogonalProjectionOnto_apply_le x

theorem spanMap_norm (x : E) (hx : x ∈ T.range) : ‖spanMap T S hn x‖ = ‖x‖ := by
  change ‖rangeIsometry T S hn (T.range.orthogonalProjectionOnto x)‖ = ‖x‖
  rw [LinearIsometry.norm_map]
  exact T.range.norm_orthogonalProjectionOnto_apply hx

theorem spanMap_orthogonal_zero (x : E) (hx : x ∈ T.rangeᗮ) : spanMap T S hn x = 0 := by
  change rangeIsometry T S hn (T.range.orthogonalProjectionOnto x) = 0
  rw [T.range.orthogonalProjectionOnto_apply_of_mem_orthogonal hx, map_zero]

variable [CompleteSpace E] [CompleteSpace F]

theorem spanMap_adjoint_comp :
    (spanMap T S hn).adjoint.comp (spanMap T S hn) = T.range.starProjection := by
  let L := (rangeIsometry T S hn).toContinuousLinearMap
  let P := T.range.orthogonalProjectionOnto
  have hL : L.adjoint.comp L = 1 := (rangeIsometry T S hn).adjoint_comp_self
  change (L.comp P).adjoint.comp (L.comp P) = _
  rw [ContinuousLinearMap.adjoint_comp]
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc P.adjoint,
    hL, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  exact congrArg (fun Q => Q.comp P) T.range.adjoint_orthogonalProjectionOnto

end Range

end GRR01.MatrixGeometry
