/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Tangent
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

/-! # The chain rule on the exponential graph -/

public section
namespace ExponentialGraph
open MvPolynomial

/-- Freeze the other complex coordinates while varying the real part of the
`i`-th coordinate, with its imaginary part held fixed. -/
@[expose] noncomputable def realLine {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (t : ℝ) :
    Fin n → ℂ := Function.update x i ((t : ℂ) + (x i).im * Complex.I)

private theorem exp_deriv_real (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) + z)) (Complex.exp ((t : ℂ) + z)) t := by
  have hExp : HasDerivAt (fun w : ℂ ↦ Complex.exp w) (Complex.exp ((t : ℂ) + z)) ((t : ℂ) + z) :=
    Complex.hasDerivAt_exp _
  have h : HasDerivAt (fun w : ℂ ↦ Complex.exp (w + z)) (Complex.exp ((t : ℂ) + z)) (t : ℂ) := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      hExp.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const z)
  exact h.comp_ofReal

/-- Evaluating the tangent operator gives the ordinary real derivative on each slice. -/
theorem hasDerivAt_eval_graph {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (t : ℝ)
    (P : MvPolynomial (Vars n) ℂ) :
    HasDerivAt (fun s : ℝ ↦ P.eval (graph (realLine x i s)))
      ((tangent i P).eval (graph (realLine x i t))) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [tangent, pderiv_C] using (hasDerivAt_const t a)
  | add p q hp hq =>
    simpa only [tangent_add, eval_add] using hp.fun_add hq
  | mul_X p j hp =>
    have hx : HasDerivAt (fun s : ℝ ↦ (X j : MvPolynomial (Vars n) ℂ).eval (graph (realLine x i s)))
        ((tangent i (X j : MvPolynomial (Vars n) ℂ)).eval (graph (realLine x i t))) t := by
      cases j with
      | inl l =>
        by_cases h : l = i
        · subst l
          simp only [tangent, pderiv_X_self, pderiv_X_of_ne (Sum.inl_ne_inr), mul_zero, add_zero,
            eval_X, map_one]
          change HasDerivAt (fun s : ℝ ↦ Function.update x i ((s : ℂ) + (x i).im * Complex.I) i) 1 t
          simp only [Function.update_self]
          simpa only [id_eq] using
            ((hasDerivAt_id (t : ℂ)).add_const ((x i).im * Complex.I)).comp_ofReal
        · simp only [tangent, pderiv_X_of_ne (Sum.inl_injective.ne h), pderiv_X_of_ne
          (Sum.inl_ne_inr),
            mul_zero, add_zero, eval_X]
          change HasDerivAt (fun s : ℝ ↦ Function.update x i ((s : ℂ) + (x i).im * Complex.I) l) 0 t
          simpa only [Function.update_of_ne h] using (hasDerivAt_const t (x l))
      | inr l =>
        by_cases h : l = i
        · subst l
          simp only [tangent, pderiv_X_of_ne (Sum.inr_ne_inl), pderiv_X_self, mul_one, zero_add,
            eval_X]
          change HasDerivAt (fun s : ℝ ↦ Complex.exp (Function.update x i ((s : ℂ) + (x i).im *
            Complex.I) i))
            (Complex.exp (Function.update x i ((t : ℂ) + (x i).im * Complex.I) i)) t
          simpa only [Function.update_self] using exp_deriv_real ((x i).im * Complex.I) t
        · simp only [tangent, pderiv_X_of_ne (Sum.inr_ne_inl), pderiv_X_of_ne
          (Sum.inr_injective.ne h),
            mul_zero, add_zero, eval_X]
          change HasDerivAt (fun s : ℝ ↦ Complex.exp (Function.update x i ((s : ℂ) + (x i).im *
            Complex.I) l)) 0 t
          simpa only [Function.update_of_ne h] using (hasDerivAt_const t (Complex.exp (x l)))
    simpa only [tangent_mul, eval_mul, eval_add] using hp.fun_mul hx

/-- The second derivative is obtained by applying the same vector field twice. -/
theorem hasDerivAt_eval_tangent_graph {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (t : ℝ)
    (P : MvPolynomial (Vars n) ℂ) :
    HasDerivAt (fun s : ℝ ↦ (tangent i P).eval (graph (realLine x i s)))
      ((tangent i (tangent i P)).eval (graph (realLine x i t))) t :=
  hasDerivAt_eval_graph x i t (tangent i P)

end ExponentialGraph
