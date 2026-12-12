/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.RelationRank
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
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
import Mathlib.Tactic.Basify

/-! # Polynomial coordinates in a rectangular monomial box -/

@[expose] public section
namespace ExponentialGraph
open MvPolynomial

/-- Form the rational polynomial represented by a box of rational coefficients. -/
noncomputable def fromBox {n k : ℕ} : (BoxExponents n k → ℚ) →ₗ[ℚ] MvPolynomial (Vars n) ℚ where
  toFun c := ∑ e, c e • monomial (boxExponent e) 1
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

/-- A polynomial in the box is reconstructed from its coefficients. -/
theorem fromBox_coeff {n k : ℕ} {P : MvPolynomial (Vars n) ℚ} (hP : P ∈ boxSpace k) :
    fromBox (fun e : BoxExponents n k ↦ P.coeff (boxExponent e)) = P := by
  classical
  ext d
  change (∑ e : BoxExponents n k, P.coeff (boxExponent e) • monomial (boxExponent e)
    (1 : ℚ)).coeff d = _
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hd : P.coeff d = 0
  · rw [hd]
    exact Finset.sum_eq_zero fun e _ ↦ by split_ifs with h <;> simp_all
  · let e : BoxExponents n k := fun j ↦ ⟨d j, hP d hd j⟩
    have he : boxExponent e = d := by ext j; simp [e]
    rw [Finset.sum_eq_single e]
    · simp [he]
    · intro f _ hfe
      have hne : d ≠ boxExponent f := by
        intro h
        apply hfe
        funext j
        apply Fin.ext
        exact (boxExponent_apply f j).symm.trans (congrArg (· j) h.symm)
      simp [Ne.symm hne]
    · simp

/-- Evaluation becomes a linear combination of the box monomial values. -/
theorem eval_fromBox {n k : ℕ} (γ : AlgebraicTuple n) (c : BoxExponents n k → ℚ) :
    aeval (coordinate γ) (fromBox c) = ∑ e, c e • boxMonomial γ e := by
  change aeval (coordinate γ) (∑ e, c e • monomial (boxExponent e) (1 : ℚ)) = _
  simp only [map_sum, map_smul, aeval_box_monomial]

/-- The tangent derivation as a rational linear map. -/
noncomputable def tangentLin {n : ℕ} (i : Fin n) : MvPolynomial (Vars n) ℚ →ₗ[ℚ] MvPolynomial
  (Vars n) ℚ where
  toFun := tangent i
  map_add' := tangent_add i
  map_smul' r P := by
    have hd (j : Vars n) : pderiv j (r • P) = r • pderiv j P :=
      (pderiv j).toLinearMap.map_smul r P
    simp only [tangent, hd, mul_smul_comm, smul_add, RingHom.id_apply]

end ExponentialGraph
