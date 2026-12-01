/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.Channel
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical whitening of faithful helper marginals

The positive helper square root gives matrix whitening and Euclidean vector normalization.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix

namespace C003B
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- Positive definiteness of the actual system partial trace, with a nonempty system. -/
theorem partialTrace_posDef {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) : (partialTrace B).PosDef := by
  have hκ : (Finset.univ : Finset κ).Nonempty :=
    Finset.card_pos.mp (by simpa only [Finset.card_univ] using hd)
  have h := Matrix.posDef_sum hκ
    (fun a _ => hB.submatrix (e := fun i : ι => (i, a)) (fun _ _ hij => congrArg Prod.fst hij))
  convert h using 1
  ext i j
  simp [partialTrace, Matrix.sum_apply]

/-- The canonical positive helper square root in faithful whitening. -/
noncomputable def helperRoot (B : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt (partialTrace B)

/-- Canonical faithful whitening, using the genuine helper inverse square root. -/
noncomputable def faithfulWhitening (B : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  lift (helperRoot B)⁻¹ * B * (lift (helperRoot B)⁻¹)ᴴ

omit [DecidableEq κ] in
theorem helperRoot_posDef {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) : (helperRoot B).PosDef := by
  have hτ := partialTrace_posDef hB hd
  exact (CFC.sqrt_nonneg (partialTrace B)).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff (partialTrace B) hτ.posSemidef.nonneg).mpr hτ.isUnit)

omit [DecidableEq κ] in
theorem helperRoot_mul_self {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) : helperRoot B * helperRoot B = partialTrace B :=
  CFC.sqrt_mul_sqrt_self _ (partialTrace_posSemidef hB.posSemidef).nonneg

omit [DecidableEq κ] in
theorem helperRoot_inv_mul {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) :
    (helperRoot B)⁻¹ * helperRoot B = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (helperRoot_posDef hB hd).isUnit)

omit [DecidableEq κ] in
theorem helperRoot_mul_inv {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) :
    helperRoot B * (helperRoot B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (helperRoot_posDef hB hd).isUnit)

/-- Faithful whitening has exactly the identity helper marginal. -/
theorem faithfulWhitening_partialTrace {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) : partialTrace (faithfulWhitening B) = 1 := by
  have hn := partialTrace_helper_congruence ((helperRoot B)⁻¹) B
  have hn' : partialTrace (faithfulWhitening B) =
      (helperRoot B)⁻¹ * partialTrace B * ((helperRoot B)⁻¹)ᴴ := by
    simpa only [faithfulWhitening, lift, Matrix.kronecker] using hn
  rw [hn']
  rw [(helperRoot_posDef hB hd).inv.isHermitian.eq, ← helperRoot_mul_self hB]
  simp only [← Matrix.mul_assoc, helperRoot_inv_mul hB hd, Matrix.one_mul,
    helperRoot_mul_inv hB hd]

/-- Whitening total trace is the helper dimension, with no trace bound on B. -/
theorem faithfulWhitening_trace {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) :
    Matrix.trace (faithfulWhitening B) = (Fintype.card ι : ℂ) := by
  rw [← partialTrace_trace, faithfulWhitening_partialTrace hB hd, Matrix.trace_one]

/-- Whitening preserves genuine positive definiteness by invertible congruence. -/
theorem faithfulWhitening_posDef {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) : (faithfulWhitening B).PosDef := by
  have hR : (lift (helperRoot B)⁻¹ : Matrix (ι × κ) (ι × κ) ℂ).PosDef :=
    (helperRoot_posDef hB hd).inv.kronecker Matrix.PosDef.one
  exact hR.isUnit.posDef_star_right_conjugate_iff.mpr hB

/-- The actual dimension-specific reduction bound after canonical whitening. -/
theorem faithfulWhitening_le {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) :
    faithfulWhitening B ≤ (Fintype.card κ : ℂ) • 1 := by
  simpa only [faithfulWhitening_partialTrace hB hd, lift_one] using
    reduction_le (faithfulWhitening_posDef hB hd).posSemidef hd

/-- The canonical square-root congruence exactly recovers the original matrix. -/
theorem faithfulWhitening_recover {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) :
    lift (helperRoot B) * faithfulWhitening B * (lift (helperRoot B))ᴴ = B := by
  have hSI : (lift (helperRoot B) : Matrix (ι × κ) (ι × κ) ℂ) *
      lift (helperRoot B)⁻¹ = 1 := by
    rw [lift_mul, helperRoot_mul_inv hB hd, lift_one]
  have hIS : (lift (helperRoot B)⁻¹ : Matrix (ι × κ) (ι × κ) ℂ) *
      lift (helperRoot B) = 1 := by
    rw [lift_mul, helperRoot_inv_mul hB hd, lift_one]
  simp only [faithfulWhitening, lift_conjTranspose,
    (helperRoot_posDef hB hd).isHermitian.eq, (helperRoot_posDef hB hd).inv.isHermitian.eq]
  simp only [← Matrix.mul_assoc, hSI, Matrix.one_mul]
  rw [Matrix.mul_assoc, hIS, Matrix.mul_one]

/-- Actual endpoint formula in canonical whitened coordinates. -/
theorem faithfulWhitening_endpoint {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) :
    endpoint B = lift (helperRoot B) *
      (((Fintype.card κ : ℂ)^2 - 1)⁻¹ •
        ((Fintype.card κ : ℂ) • 1 - faithfulWhitening B)) * (lift (helperRoot B))ᴴ := by
  have he : endpoint (lift (helperRoot B) * faithfulWhitening B *
      (lift (helperRoot B))ᴴ) = lift (helperRoot B) * endpoint (faithfulWhitening B) *
      (lift (helperRoot B))ᴴ := by
    simpa only [lift, Matrix.kronecker] using
      endpoint_helper_congruence (helperRoot B) (faithfulWhitening B)
  rw [faithfulWhitening_recover hB hd] at he
  rw [he]
  congr 2
  simp only [endpoint, faithfulWhitening_partialTrace hB hd, lift_one]

/-- The deficit is strictly positive, derived from actual endpoint positivity and unitality. -/
theorem faithfulWhitening_deficit_posDef {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) :
    ((Fintype.card κ : ℂ) • 1 - faithfulWhitening B).PosDef := by
  have hW := faithfulWhitening_posDef hB (by omega)
  have hq : (0 : ℂ) < (Fintype.card κ : ℂ)^2 - 1 := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub] using Complex.zero_lt_real.mpr (denominator_pos hd)
  have h := (endpoint_posDef hW hd).smul hq
  simpa only [endpoint, faithfulWhitening_partialTrace hB (by omega), lift_one, smul_smul,
    mul_inv_cancel₀ (denominator_ne_zero hd), one_smul] using h

/-- Exact squared Euclidean norm of a finite complex coordinate vector. -/
def finiteNormSq (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

omit [DecidableEq ι] in
theorem finiteNormSq_nonneg (x : ι → ℂ) : 0 ≤ finiteNormSq x :=
  Finset.sum_nonneg (fun _i _ => Complex.normSq_nonneg _)

omit [DecidableEq ι] in
theorem dotProduct_eq_finiteNormSq (x : ι → ℂ) :
    star x ⬝ᵥ x = (finiteNormSq x : ℂ) := by
  simp only [finiteNormSq, dotProduct, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]

omit [DecidableEq ι] in
theorem finiteNormSq_eq_euclidean (x : ι → ℂ) :
    finiteNormSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, finiteNormSq,
    Complex.normSq_eq_norm_sq]

/-- Rank-one helper operator, with the standard complex conjugation convention. -/
def helperRankOne (x : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec x (star x)

omit [DecidableEq ι] in
theorem helperRankOne_congruence (R : Matrix ι ι ℂ) (x : ι → ℂ) :
    R * helperRankOne x * Rᴴ = helperRankOne (R *ᵥ x) := by
  simp only [helperRankOne, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    star_mulVec]

/-- A concrete rank-one cap implies the exact squared Euclidean norm cap. -/
theorem finiteNormSq_le_one_of_rankOne_le {y : ι → ℂ}
    (hy : helperRankOne y ≤ (1 : Matrix ι ι ℂ)) : finiteNormSq y ≤ 1 := by
  have hform := hy.dotProduct_mulVec_nonneg y
  have hquad : star y ⬝ᵥ ((1 - helperRankOne y) *ᵥ y) =
      star y ⬝ᵥ y - (star y ⬝ᵥ y) * (star y ⬝ᵥ y) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, helperRankOne,
      Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [hquad, dotProduct_eq_finiteNormSq] at hform
  have hr : 0 ≤ finiteNormSq y - finiteNormSq y * finiteNormSq y := by
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] using (Complex.le_def.mp hform).1
  nlinarith [finiteNormSq_nonneg y]

/-- The canonical whitened helper vector. -/
noncomputable def whitenedHelper (B : Matrix (ι × κ) (ι × κ) ℂ) (x : ι → ℂ) : ι → ℂ :=
  (helperRoot B)⁻¹ *ᵥ x

omit [DecidableEq κ] in
/-- Actual marginal domination becomes a rank-one cap after the inverse square-root congruence. -/
theorem whitenedHelper_rankOne_le {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ)
    (hx : helperRankOne x ≤ partialTrace B) :
    helperRankOne (whitenedHelper B x) ≤ (1 : Matrix ι ι ℂ) := by
  have hcon := hx.mul_mul_conjTranspose_same ((helperRoot B)⁻¹)
  rw [Matrix.mul_sub, Matrix.sub_mul, helperRankOne_congruence] at hcon
  have hroot : (helperRoot B)⁻¹ * partialTrace B * ((helperRoot B)⁻¹)ᴴ = 1 := by
    rw [(helperRoot_posDef hB hd).inv.isHermitian.eq, ← helperRoot_mul_self hB]
    simp only [← Matrix.mul_assoc, helperRoot_inv_mul hB hd, Matrix.one_mul,
      helperRoot_mul_inv hB hd]
  rw [hroot] at hcon
  exact hcon

omit [DecidableEq κ] in
/-- Canonical whitening preserves nonzeroness of a helper vector. -/
theorem whitenedHelper_ne_zero {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) {x : ι → ℂ} (hx : x ≠ 0) :
    whitenedHelper B x ≠ 0 := by
  intro h
  have hm := congrArg (fun z => helperRoot B *ᵥ z) h
  apply hx
  simpa only [whitenedHelper, Matrix.mulVec_mulVec, helperRoot_mul_inv hB hd,
    Matrix.one_mulVec, Matrix.mulVec_zero] using hm

omit [DecidableEq κ] in
/-- The faithful helper norm bound, in the exact finite quadratic norm. -/
theorem whitenedHelper_normSq_le_one {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ)
    (hx : helperRankOne x ≤ partialTrace B) : finiteNormSq (whitenedHelper B x) ≤ 1 :=
  finiteNormSq_le_one_of_rankOne_le (whitenedHelper_rankOne_le hB hd x hx)

omit [DecidableEq κ] in
/-- The same bound in EuclideanSpace, not the default coordinate/Pi norm. -/
theorem whitenedHelper_euclidean_norm_le_one {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ)
    (hx : helperRankOne x ≤ partialTrace B) :
    ‖(WithLp.toLp 2 (whitenedHelper B x) : EuclideanSpace ℂ ι)‖ ≤ 1 := by
  have h := whitenedHelper_normSq_le_one hB hd x hx
  rw [finiteNormSq_eq_euclidean] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 (whitenedHelper B x) : EuclideanSpace ℂ ι)]

/-- The Euclidean radius used to normalize the canonical whitened helper vector. -/
noncomputable def helperRadius (B : Matrix (ι × κ) (ι × κ) ℂ) (x : ι → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 (whitenedHelper B x) : EuclideanSpace ℂ ι)‖

/-- Unit helper direction in the canonical whitened coordinates. -/
noncomputable def normalizedWhitenedHelper (B : Matrix (ι × κ) (ι × κ) ℂ)
    (x : ι → ℂ) : ι → ℂ := (helperRadius B x : ℂ)⁻¹ • whitenedHelper B x

omit [DecidableEq κ] in
theorem helperRadius_pos {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) {x : ι → ℂ} (hx : x ≠ 0) :
    0 < helperRadius B x := by
  apply norm_pos_iff.mpr
  intro hz
  apply whitenedHelper_ne_zero hB hd hx
  simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero] using congrArg WithLp.ofLp hz

omit [DecidableEq κ] in
theorem helperRadius_le_one {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ)
    (hx : helperRankOne x ≤ partialTrace B) : helperRadius B x ≤ 1 :=
  whitenedHelper_euclidean_norm_le_one hB hd x hx

omit [DecidableEq κ] in
/-- Normalization gives a unit vector in the genuine Euclidean norm. -/
theorem normalizedWhitenedHelper_unit {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) {x : ι → ℂ} (hx : x ≠ 0) :
    ‖(WithLp.toLp 2 (normalizedWhitenedHelper B x) : EuclideanSpace ℂ ι)‖ = 1 := by
  have hr := helperRadius_pos hB hd hx
  simp only [normalizedWhitenedHelper, WithLp.toLp_smul, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact inv_mul_cancel₀ (ne_of_gt hr)

omit [DecidableEq κ] in
/-- Exact coordinate reconstruction of y from its positive radius and unit direction. -/
theorem whitenedHelper_eq_radius_smul {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) {x : ι → ℂ} (hx : x ≠ 0) :
    whitenedHelper B x = (helperRadius B x : ℂ) • normalizedWhitenedHelper B x := by
  have hr : (helperRadius B x : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (helperRadius_pos hB hd hx))
  simp only [normalizedWhitenedHelper, smul_smul, mul_inv_cancel₀ hr, one_smul]

omit [DecidableEq κ] in
/-- The original square root sends the whitened vector exactly to x. -/
theorem helperRoot_mulVec_whitenedHelper {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ) :
    helperRoot B *ᵥ whitenedHelper B x = x := by
  simp only [whitenedHelper, Matrix.mulVec_mulVec, helperRoot_mul_inv hB hd, Matrix.one_mulVec]

omit [DecidableEq κ] in
/-- The normalized helper direction is sent to the scaled original helper vector. -/
theorem helperRoot_mulVec_normalizedWhitenedHelper {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ) :
    helperRoot B *ᵥ normalizedWhitenedHelper B x = (helperRadius B x : ℂ)⁻¹ • x := by
  simp only [normalizedWhitenedHelper, Matrix.mulVec_smul,
    helperRoot_mulVec_whitenedHelper hB hd]

omit [DecidableEq κ] in
/-- Complete faithful normalization for an actual Euclidean unit helper vector. -/
theorem faithfulHelper_normalization {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ)
    (hxunit : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1)
    (hx : helperRankOne x ≤ partialTrace B) :
    0 < helperRadius B x ∧ helperRadius B x ≤ 1 ∧
    ‖(WithLp.toLp 2 (normalizedWhitenedHelper B x) : EuclideanSpace ℂ ι)‖ = 1 ∧
    whitenedHelper B x = (helperRadius B x : ℂ) • normalizedWhitenedHelper B x := by
  have hx0 : x ≠ 0 := by
    intro hzero
    simp only [hzero, WithLp.toLp_zero, norm_zero] at hxunit
    norm_num at hxunit
  exact ⟨helperRadius_pos hB hd hx0, helperRadius_le_one hB hd x hx,
    normalizedWhitenedHelper_unit hB hd hx0, whitenedHelper_eq_radius_smul hB hd hx0⟩

omit [DecidableEq κ] in
/-- The normalized direction has exactly unit finite quadratic norm. -/
theorem normalizedWhitenedHelper_normSq_one {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) {x : ι → ℂ} (hx : x ≠ 0) :
    finiteNormSq (normalizedWhitenedHelper B x) = 1 := by
  rw [finiteNormSq_eq_euclidean, normalizedWhitenedHelper_unit hB hd hx]
  norm_num

omit [DecidableEq κ] in
/-- The normalized direction has exactly unit complex Gram scalar. -/
theorem normalizedWhitenedHelper_dot_one {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) {x : ι → ℂ} (hx : x ≠ 0) :
    star (normalizedWhitenedHelper B x) ⬝ᵥ normalizedWhitenedHelper B x = 1 := by
  rw [dotProduct_eq_finiteNormSq, normalizedWhitenedHelper_normSq_one hB hd hx]
  norm_num

omit [DecidableEq ι] in
/-- Exact helper-tensor action on tensor coordinates, with helper indices first. -/
theorem lift_mulVec_tensor (S : Matrix ι ι ℂ) (x : ι → ℂ) (v : κ → ℂ) :
    (lift S : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ (fun p => x p.1 * v p.2) =
      fun p => (S *ᵥ x) p.1 * v p.2 := by
  ext ⟨i,a⟩
  simp [lift, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.sum_mul, mul_assoc]

/-- Exact reconstruction of tensor coordinates from canonical whitening. -/
theorem helperRoot_lift_mulVec_whitenedTensor {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) (x : ι → ℂ) (v : κ → ℂ) :
    (lift (helperRoot B) : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ
      (fun p => whitenedHelper B x p.1 * v p.2) = fun p => x p.1 * v p.2 := by
  rw [lift_mulVec_tensor, helperRoot_mulVec_whitenedHelper hB hd]

omit [DecidableEq κ] in
/-- Tensor coordinates preserve the exact radius-times-unit-direction identity. -/
theorem whitenedTensor_eq_radius_smul {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 0 < Fintype.card κ) {x : ι → ℂ} (hx : x ≠ 0) (v : κ → ℂ) :
    (fun p : ι × κ => whitenedHelper B x p.1 * v p.2) =
      (helperRadius B x : ℂ) • (fun p : ι × κ => normalizedWhitenedHelper B x p.1 * v p.2) := by
  rw [whitenedHelper_eq_radius_smul hB hd hx]
  ext p
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]



end C003B
