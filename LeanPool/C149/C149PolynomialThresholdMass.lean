/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialFeasibility

/-! The actual inverse-dual Gram mass on a threshold cell has a polynomial
graph after adjoining inverse entries. The equation below clears exactly the
source's (1-c²) normalization; no matrix inverse remains in its syntax. -/

@[expose] public section


noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace C149.PolynomialThresholdMass
open C149.RealPolynomialMatrixEncoding
open C149.DRE43ThresholdSupport C149.DRE43GramCompression

namespace PMatrix
variable {σ m n l k : Type*}

/-- Assemble a polynomial matrix from the real and imaginary parts of four blocks. -/
def fromBlocks (A : PMatrix σ m n) (B : PMatrix σ m k)
    (C : PMatrix σ l n) (D : PMatrix σ l k) : PMatrix σ (m ⊕ l) (n ⊕ k) :=
  ⟨Matrix.fromBlocks A.re B.re C.re D.re, Matrix.fromBlocks A.im B.im C.im D.im⟩

@[simp] theorem eval_fromBlocks (x : σ → ℝ)
    (A : PMatrix σ m n) (B : PMatrix σ m k)
    (C : PMatrix σ l n) (D : PMatrix σ l k) :
    (fromBlocks A B C D).eval x=
      Matrix.fromBlocks (A.eval x) (B.eval x) (C.eval x) (D.eval x) := by
  funext i j
  cases i <;> cases j <;> rfl

end PMatrix

variable {σ H I J : Type*}
  [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Construct the polynomial block core of the threshold Gram matrix. -/
def corePoly (c : RealPolynomialMatrixEncoding.Poly σ)
    (U : PMatrix σ H I) (V : PMatrix σ H J) : PMatrix σ (I ⊕ J) (I ⊕ J) :=
  PMatrix.fromBlocks PMatrix.one
    (PMatrix.zero.sub ((U.conjTranspose.mul V).realScale c))
    (PMatrix.zero.sub ((U.conjTranspose.mul V).conjTranspose.realScale c)) PMatrix.one

omit [DecidableEq H] [Fintype I] [Fintype J] in
@[simp] theorem eval_corePoly (x : σ → ℝ)
    (c : RealPolynomialMatrixEncoding.Poly σ)
    (U : PMatrix σ H I) (V : PMatrix σ H J) :
    (corePoly c U V).eval x=C149.DualGram.core (peval x c) ((U.eval x)ᴴ*V.eval x) := by
  simp [corePoly, C149.DualGram.core]

/-- Encode the normalized threshold Gram inverse as a polynomial matrix equation. -/
def inverseEquation (c : RealPolynomialMatrixEncoding.Poly σ)
    (U : PMatrix σ H I) (V : PMatrix σ H J)
    (R : PMatrix σ (I ⊕ J) (I ⊕ J)) : Formula σ :=
  ((corePoly c U V).mul R).eqFormula (PMatrix.one.realScale (1-c*c))

omit [DecidableEq H] in
/-- Clearing the source normalization is reversible because 0≤c<1 and
isometry make the actual threshold Gram invertible, including empty cuts. -/
theorem inverse_iff_core_equation (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (V : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (R : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    R=(gram c (Uᴴ*V))⁻¹ ↔
      C149.DualGram.core c (Uᴴ*V)*R=(1-c^2) • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) := by
  have ha : 0<1-c^2 := by nlinarith
  have ho := (overlap_contractions U V hU hV).1
  have hu := C149.ThresholdMass.core_isUnit_of_overlap_order c 1 (Uᴴ*V)
    (by simpa using ha) (by simpa using ho)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hi : (gram c (Uᴴ*V))⁻¹=(1-c^2) • (C149.DualGram.core c (Uᴴ*V))⁻¹ := by
    rw [C149.DRE43GramCompression.gram,
      C149.PhysicalHS.inv_real_smul hu (inv_ne_zero ha.ne'), inv_inv]
  rw [hi]
  constructor
  · rintro rfl
    rw [Matrix.mul_smul,Matrix.mul_nonsing_inv _ hd]
  · intro h
    have hh := congrArg (fun Z => (C149.DualGram.core c (Uᴴ*V))⁻¹*Z) h
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] using hh

omit [DecidableEq H] in
theorem holds_inverseEquation_iff (x : σ → ℝ)
    (c : RealPolynomialMatrixEncoding.Poly σ)
    (U : PMatrix σ H I) (V : PMatrix σ H J)
    (R : PMatrix σ (I ⊕ J) (I ⊕ J))
    (hc : 0 ≤ peval x c) (hc1 : peval x c < 1)
    (hU : (U.eval x)ᴴ * U.eval x = 1) (hV : (V.eval x)ᴴ * V.eval x = 1) :
    (inverseEquation c U V R).Holds x ↔
      R.eval x=(gram (peval x c) ((U.eval x)ᴴ*V.eval x))⁻¹ := by
  rw [inverseEquation, RealPolynomialMatrixEncoding.PMatrix.holds_eqFormula]
  simp only [RealPolynomialMatrixEncoding.PMatrix.eval_mul, eval_corePoly,
    RealPolynomialMatrixEncoding.PMatrix.eval_realScale, map_sub, map_one, map_mul,
    RealPolynomialMatrixEncoding.PMatrix.eval_one]
  simpa only [pow_two] using
    (inverse_iff_core_equation (peval x c) hc hc1 (U.eval x) (V.eval x) hU hV (R.eval x)).symm

/-- Assemble the two compressed comparison matrices as a polynomial block diagonal. -/
def comparisonWeightPoly (C0 C1 : PMatrix σ H H)
    (U : PMatrix σ H I) (V : PMatrix σ H J) : PMatrix σ (I ⊕ J) (I ⊕ J) :=
  PMatrix.fromBlocks ((U.conjTranspose.mul C0).mul U) PMatrix.zero PMatrix.zero
    ((V.conjTranspose.mul C1).mul V)

omit [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem eval_comparisonWeightPoly (x : σ → ℝ) (C0 C1 : PMatrix σ H H)
    (U : PMatrix σ H I) (V : PMatrix σ H J) :
    (comparisonWeightPoly C0 C1 U V).eval x=
      comparisonWeight (C0.eval x) (C1.eval x) (U.eval x) (V.eval x) := by
  simp [comparisonWeightPoly, comparisonWeight]

omit [DecidableEq H] in
/-- This is the printed inverse-Gram comparison mass itself, with the
auxiliary inverse constrained by the exact polynomial equation. -/
theorem polynomial_trace_eq_comparisonMass (x : σ → ℝ)
    (c : RealPolynomialMatrixEncoding.Poly σ) (C0 C1 : PMatrix σ H H)
    (U : PMatrix σ H I) (V : PMatrix σ H J)
    (R : PMatrix σ (I ⊕ J) (I ⊕ J))
    (hc : 0 ≤ peval x c) (hc1 : peval x c < 1)
    (hU : (U.eval x)ᴴ * U.eval x = 1) (hV : (V.eval x)ᴴ * V.eval x = 1)
    (hR : (inverseEquation c U V R).Holds x) :
    peval x (((comparisonWeightPoly C0 C1 U V).mul R).traceRe)=
      comparisonMass (C0.eval x) (C1.eval x) (peval x c) (U.eval x) (V.eval x) := by
  have hi := (holds_inverseEquation_iff x c U V R hc hc1 hU hV).mp hR
  simp only [RealPolynomialMatrixEncoding.PMatrix.eval_traceRe,
    RealPolynomialMatrixEncoding.PMatrix.eval_mul, eval_comparisonWeightPoly, hi]
  rfl

end C149.PolynomialThresholdMass
