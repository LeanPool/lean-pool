/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Definitions
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.TypeStar

/-! # Differentiation along the exponential graph -/

@[expose] public section
namespace ExponentialGraph
open MvPolynomial

/-- The polynomial vector field tangent to the `i`-th real direction of the graph. -/
noncomputable def tangent {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Vars n) R) : MvPolynomial (Vars n) R :=
  pderiv (Sum.inl i) P + X (Sum.inr i) * pderiv (Sum.inr i) P

@[simp] theorem tangent_add {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (P Q : MvPolynomial (Vars n) R) : tangent i (P + Q) = tangent i P + tangent i Q := by
  simp only [tangent, map_add, mul_add]
  abel

/-- The tangent operator obeys the Leibniz rule. -/
theorem tangent_mul {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (P Q : MvPolynomial (Vars n) R) :
    tangent i (P * Q) = tangent i P * Q + P * tangent i Q := by
  simp only [tangent, pderiv_mul]
  ring

/-- Both terms in the action on a monomial: one lowers the `X` exponent,
and one preserves the monomial and multiplies by the `Y` exponent. -/
theorem tangent_monomial {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (e : Vars n →₀ ℕ) (a : R) :
    tangent i (monomial e a) =
      monomial (e - Finsupp.single (Sum.inl i) 1) (a * (e (Sum.inl i) : R)) +
      e (Sum.inr i) • monomial e a := by
  unfold tangent
  rw [X_mul_pderiv_monomial, pderiv_monomial]

private theorem coeff_X_mul_pderiv {R : Type*} [CommRing R] {σ : Type*}
    (i : σ) (P : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (X i * pderiv i P).coeff e = (e i : R) * P.coeff e := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial d r =>
    rw [X_mul_pderiv_monomial, MvPolynomial.coeff_smul, nsmul_eq_mul]
    by_cases h : d = e
    · subst d
      rfl
    · simp [coeff_monomial, h]

/-- The coefficient identity used in the invariant-subspace argument. -/
theorem coeff_tangent {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Vars n) R) (e : Vars n →₀ ℕ) :
    (tangent i P).coeff e =
      P.coeff (e + Finsupp.single (Sum.inl i) 1) * (e (Sum.inl i) + 1 : R) +
      (e (Sum.inr i) : R) * P.coeff e := by
  simp only [tangent, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_pderiv,
    coeff_X_mul_pderiv]

end ExponentialGraph
