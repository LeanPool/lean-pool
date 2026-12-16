/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Coefficients
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Code formats for algorithms

Use Mathlib `Partrec` with its standard `Primcodable` instances:
products and lists over naturals and integers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

attribute [local instance 2000] Effective.realCharZero Effective.algebraicFieldSubsemiring
  Effective.realAlgebraicFieldSubsemiring


/-- Rational number: numerator and denominator (zero denominator decodes to zero). -/
abbrev RatCode := ℤ × ℕ

/-- Decode the numerator and denominator as a rational number. -/
def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

/-- Real algebraic number: rational polynomial, constant coefficient first,
and endpoints of a rational open interval isolating one real algebraic root.
Invalid codes decode to zero. -/
abbrev AlgCode := List RatCode × RatCode × RatCode

/-- A pair of codes for the real and imaginary algebraic components. -/
abbrev ComplexCode := AlgCode × AlgCode

open Polynomial in
/-- Build the rational polynomial from a list of coefficient codes in increasing coefficient
order. -/
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0

/-- The value is a root of the coded polynomial in the specified isolating interval. -/
def AlgCode.describes (z : AlgCode) (x : ℝ) : Prop :=
  (decodeRat z.2.1 : ℝ) < x ∧ x < (decodeRat z.2.2 : ℝ) ∧
    Polynomial.aeval x (decodeCoeff z.1) = 0

open Classical in
/-- Decode the unique algebraic root specified by the code, with a fallback for invalid codes.
-/
def decodeAlg (z : AlgCode) : algebraicClosure ℚ ℝ :=
  if h : ∃! x : algebraicClosure ℚ ℝ, z.describes x then
    h.exists.choose
  else 0

open Polynomial in
theorem I_mem_qbar : Complex.I ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · intro h
    simpa using congrArg (eval (0 : ℚ)) h
  · simp

/-- Construct the algebraic complex number from its real and imaginary algebraic components. -/
def mkAlgComplex (x y : algebraicClosure ℚ ℝ) : qbar :=
  ⟨⟨x, y⟩, by
    have h (z : algebraicClosure ℚ ℝ) : ((z : ℝ) : ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ((mem_algebraicClosure_iff.mp z.property).isIntegral.map Complex.ofRealAm).isAlgebraic
    rw [Complex.mk_eq_add_mul_I]
    exact qbar.add_mem (h x) (qbar.mul_mem (h y) I_mem_qbar)⟩

/-- Decode the real and imaginary components and assemble the algebraic complex number. -/
def decodeComplex (z : ComplexCode) : qbar := mkAlgComplex (decodeAlg z.1) (decodeAlg z.2)

/-- Sum of terms. Each term gives a list of variable indices (repeat for powers)
and a coefficient code. A variable index out of range is interpreted as zero
(i.e., that term drops out). -/
abbrev PolyCode (α : Type) := List (List ℕ × α)

open MvPolynomial in
/-- Decode a sparse multivariate polynomial by interpreting the coefficients and summing the
coded terms. -/
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h : i < n then X (⟨i, h⟩ : Fin n) else 0).prod).sum

end OAI.NumberTheory.Transcendence.Effective
