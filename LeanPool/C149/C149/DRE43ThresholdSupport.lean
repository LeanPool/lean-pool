/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43RepeatedCompletion

/-! # Physical cap inequalities at spectral thresholds

Use the comparison blocks and inverse-dual Gram to bound each threshold contribution.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43ThresholdSupport
open C003B.BlockGap C149.DRE43Completion C149.DRE43GramCompression

variable {k I J I₀ J₀ : Type*}
  [Fintype k] [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀]
  [DecidableEq k] [DecidableEq I] [DecidableEq J]
  [DecidableEq I₀] [DecidableEq J₀]

/-- The two actual compressed comparison blocks. They need not commute with
one another, the helper, or the inverse-dual Gram. -/
def comparisonWeight (C₀ C₁ : Matrix k k ℂ)
    (U : Matrix k I ℂ) (Z : Matrix k J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks (Uᴴ*C₀*U) 0 0 (Zᴴ*C₁*Z)

/-- Literal inverse-dual projection mass, in its exact compressed trace form. -/
def comparisonMass (C₀ C₁ : Matrix k k ℂ) (c : ℝ)
    (U : Matrix k I ℂ) (Z : Matrix k J ℂ) : ℝ :=
  rTr (comparisonWeight C₀ C₁ U Z * (gram c (Uᴴ*Z))⁻¹)

/-- Exact physical equality, retaining all off-diagonal entries within each
comparison block and allowing either threshold frame to be empty. -/
theorem physical_mass_eq (C₀ C₁ : Matrix k k ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (U : Matrix k I ℂ) (Z : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1) :
    rTr ((C149.PhysicalHS.cqVectors c * C149.PhysicalHS.reference C₀ C₁ *
        (C149.PhysicalHS.cqVectors c)ᴴ) *
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U Z)) =
      comparisonMass C₀ C₁ c U Z := by
  rw [C149.ThresholdMass.rangeProjection_trace,
    C149.DualGram.dualColumns_compression _ (C149.PhysicalHS.cqVectors_isUnit hc hc1),
    C149.DualGram.cq_dualColumns_gram c hc hc1 U Z hU hZ]
  rfl

omit [DecidableEq k] in
/-- Ordinary isometric frames give contraction bounds for their overlap;
weighted orthogonality and full complementarity are unnecessary here. -/
theorem overlap_contractions (U : Matrix k I ℂ) (Z : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1) :
    (Uᴴ*Z)*(Uᴴ*Z)ᴴ ≤ (1 : Matrix I I ℂ) ∧
      (Uᴴ*Z)ᴴ*(Uᴴ*Z) ≤ (1 : Matrix J J ℂ) := by
  let _ := Classical.decEq k
  constructor
  · apply Matrix.le_iff.mpr
    have h :=
      (C149.TwoEigenvalueBonus.frame_complement_posSemidef Z hZ).conjTranspose_mul_mul_same U
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, hU] using h
  · apply Matrix.le_iff.mpr
    have h :=
      (C149.TwoEigenvalueBonus.frame_complement_posSemidef U hU).conjTranspose_mul_mul_same Z
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, hZ] using h

omit [DecidableEq k] in
/-- The block-diagonal inverse-Gram bonus is PSD for arbitrary isometric
frames. No commutation assumption on the actual helper/comparison is made. -/
theorem partial_bonus_posSemidef (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix k I ℂ) (Z : Matrix k J ℂ) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1) :
    (C149.TwoEigenvalueBonus.bonusOperator c (Uᴴ*Z)).PosSemidef := by
  obtain ⟨h₀,h₁⟩ := overlap_contractions U Z hU hZ
  have hc2 : c^2 < 1 := by nlinarith
  have hd : 0 < 1-c^2*(1:ℝ)^2 := by nlinarith
  exact (C149.TwoEigenvalueBonus.bonus_bounds_and_commutation
    (0 : Matrix I I ℂ) (0 : Matrix J J ℂ) (Uᴴ*Z) c 1 hc2 hd
    (by simpa using h₀) (by simpa using h₁) (by simp) (by simp)).1

/-- The actual source coefficient operators in one block matrix. The first
is alpha(B0-aI)+beta A I and the second alpha(B1-aI)+alpha A I. -/
def capCoefficient (c alpha beta lambda : ℝ) (U : Matrix k I ℂ)
    (Z : Matrix k J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  alpha • C149.TwoEigenvalueBonus.bonusOperator c (Uᴴ*Z) +
    fromBlocks ((beta*(1-c^2-lambda)) • (1 : Matrix I I ℂ)) 0 0
      ((alpha*(1-c^2-lambda)) • (1 : Matrix J J ℂ))

omit [DecidableEq k] in
/-- Closed-domain coefficient positivity. In particular A=0 is allowed. -/
theorem capCoefficient_posSemidef (c alpha beta lambda : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hA : 0 ≤ 1 - c ^ 2 - lambda) (U : Matrix k I ℂ) (Z : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1) :
    (capCoefficient c alpha beta lambda U Z).PosSemidef := by
  exact ((partial_bonus_posSemidef c hc hc1 U Z hU hZ).smul halpha).add
    (C149.TwoEigenvalueBonus.block_diagonal_posSemidef _ _
      (Matrix.PosSemidef.one.smul (mul_nonneg hbeta hA))
      (Matrix.PosSemidef.one.smul (mul_nonneg halpha hA)))

omit [DecidableEq k] [DecidableEq I] [DecidableEq J] in
lemma comparisonWeight_trace (C₀ C₁ : Matrix k k ℂ)
    (U : Matrix k I ℂ) (Z : Matrix k J ℂ) :
    rTr (comparisonWeight C₀ C₁ U Z) = mass C₀ U + mass C₁ Z := by
  simp only [comparisonWeight, rTr_fromBlocks, mass_eq_compressed_trace]

omit [DecidableEq k] in
/-- Exact scalar expression of the source's coefficient trace. -/
theorem coefficient_trace (C₀ C₁ : Matrix k k ℂ) (c alpha beta lambda : ℝ)
    (U : Matrix k I ℂ) (Z : Matrix k J ℂ) :
    rTr (comparisonWeight C₀ C₁ U Z * capCoefficient c alpha beta lambda U Z) =
      alpha*(comparisonMass C₀ C₁ c U Z-lambda*(mass C₀ U+mass C₁ Z)) +
        (beta-alpha)*(1-c^2-lambda)*mass C₀ U := by
  simp only [capCoefficient, Matrix.mul_add, Matrix.mul_smul, rTr_add, rTr_smul,
    C149.TwoEigenvalueBonus.bonusOperator, Matrix.mul_sub, Matrix.mul_one,
    rTr_sub]
  rw [show rTr (comparisonWeight C₀ C₁ U Z *
      C149.TwoEigenvalueBonus.labelPinch ((C149.TwoEigenvalueBonus.dualGram c (Uᴴ*Z))⁻¹)) =
      comparisonMass C₀ C₁ c U Z from
    trace_labelPinch (Uᴴ*C₀*U) (Zᴴ*C₁*Z) _]
  rw [comparisonWeight_trace]
  simp only [comparisonWeight, Matrix.fromBlocks_multiply, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    rTr_fromBlocks, rTr_smul, ← mass_eq_compressed_trace]
  ring

omit [DecidableEq k] in
lemma capped_coefficient_trace (tau : Matrix k k ℂ) (c alpha beta lambda : ℝ)
    (U : Matrix k I ℂ) (Z : Matrix k J ℂ) :
    rTr (weight tau U Z * capCoefficient c alpha beta lambda U Z) =
      objective tau c alpha beta lambda U Z := by
  have h := coefficient_trace tau tau c alpha beta lambda U Z
  change rTr (weight tau U Z * capCoefficient c alpha beta lambda U Z) = _ at h
  rw [h]
  simp only [objective, bonus, cappedMass]
  change alpha*(cappedMass tau c U Z-lambda*(mass tau U+mass tau Z))+
    (beta-alpha)*(1-c^2-lambda)*mass tau U = _
  unfold cappedMass
  ring

omit [DecidableEq k] in
/-- Per-threshold PSD cap inequality for arbitrary physical comparisons.
The equality C0+C1=tau discharges both cap orders. -/
theorem pointwise_cap (tau C₀ C₁ : Matrix k k ℂ) (c alpha beta lambda : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hA : 0 ≤ 1 - c ^ 2 - lambda) (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hsum : C₀ + C₁ = tau) (U : Matrix k I ℂ) (Z : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1) :
    alpha*(comparisonMass C₀ C₁ c U Z-lambda*(mass C₀ U+mass C₁ Z)) +
      (beta-alpha)*(1-c^2-lambda)*mass C₀ U ≤
        objective tau c alpha beta lambda U Z := by
  have hD : (weight tau U Z-comparisonWeight C₀ C₁ U Z).PosSemidef := by
    have hh := C149.TwoEigenvalueBonus.block_diagonal_posSemidef _ _
      (hC₁.conjTranspose_mul_mul_same U) (hC₀.conjTranspose_mul_mul_same Z)
    convert hh using 1
    rw [← hsum]
    ext i j
    cases i <;> cases j <;>
      simp [weight, comparisonWeight, Matrix.fromBlocks, Matrix.mul_add, Matrix.add_mul]
  have ht := rTr_mul_nonneg hD
    (capCoefficient_posSemidef c alpha beta lambda hc hc1 halpha hbeta hA U Z hU hZ)
  rw [Matrix.sub_mul, rTr_sub, coefficient_trace, capped_coefficient_trace] at ht
  linarith

/-- Simultaneous completion with the native closed multiplier margin. The
exact Lemma43.3 result is used through its generic polynomial join, so this
retains lambda=a when delta=0. -/
theorem repeatedHelper_completion_closed
    (N : ℕ) (hN : 0 < N) (p q c alpha beta lambda : ℝ)
    (hq : 0 < q) (hqp : q < p) (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 ≤ alpha) (hbeta : alpha ≤ beta)
    (hA : 0 ≤ 1 - c ^ 2 - lambda)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (U : Matrix (Fin N ⊕ Fin N) I₀ ℂ) (Z : Matrix (Fin N ⊕ Fin N) J₀ ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1)
    (hUF : F * Fᴴ * U = U) (hZW : W * Wᴴ * Z = Z)
    (hComp : C149.TwoEigenvalueGeometricWrapper.FullWeightedComplement
      (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q) F W)
    (hmargin : lambda ≤ 1 - c ^ 2 - C149.DRE43TraceScalar.chi (p / q) *
      ((1 - c ^ 2) / (1 - c ^ 2 * ((p - q) / (p + q)) ^ 2) - (1 - c ^ 2))) :
    objective (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q)
        c alpha beta lambda U Z ≤
      objective (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q)
        c alpha beta lambda F W := by
  obtain ⟨E₀,hE₀,hFE₀⟩ := selected_coordinates F U hU hUF
  obtain ⟨E₁,hE₁,hWE₁⟩ := selected_coordinates W Z hZ hZW
  let tau := C149.TwoEigenvalueGeometricWrapper.repeatedHelper N p q
  let delta := C149.DRE43TraceScalar.chi (p/q)*
    ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2))
  have hm : 0 ≤ 1-c^2-lambda-delta := by dsimp [delta]; linarith
  have hcoef₀ : 0 ≤ beta*(1-c^2-lambda)-alpha*delta := by
    have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr hbeta) hA)
      (mul_nonneg halpha hm)
    nlinarith
  have hcoef₁ := mul_nonneg halpha hm
  have htau := (C149.TwoEigenvalueGeometricWrapper.repeatedHelper_posDef
    N hN p q (lt_trans hq hqp) hq).posSemidef
  have hm₀ := missing_mass_nonneg tau htau F E₀ hE₀
  have hm₁ := missing_mass_nonneg tau htau W E₁ hE₁
  have hb := multiplier_of_completion tau c alpha beta lambda delta F W E₀ E₁ halpha
    (by simpa only [delta, tau, neg_mul] using
      repeatedHelper_completion N hN p q c hq hqp hc hc1 F W E₀ E₁ hF hW hE₀ hE₁ hComp)
  have hh := add_nonneg (mul_nonneg hcoef₀ hm₀) (mul_nonneg hcoef₁ hm₁)
  rw [hFE₀,hWE₁] at hb hh
  change objective tau c alpha beta lambda U Z ≤ objective tau c alpha beta lambda F W
  linarith


end C149.DRE43ThresholdSupport
