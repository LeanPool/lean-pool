/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.RationalLogResidue
public import LeanPool.C179Clock.C179Analytic.RationalDerivativeResidue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rational Linear Obstruction

Support for the physical clock synchronization theorem. -/

@[expose] public section

namespace C179Analytic
open Polynomial
open scoped BigOperators

variable {k ι : Type*} [Field k]

local notation "pRF" => algebraMap (Polynomial k) (RatFunc k)
local notation "ord₀[" u "]" => (Int.cast ((rootMultiplicity (0 : k) (RatFunc.num u) : ℤ) -
  (rootMultiplicity (0 : k) (RatFunc.denom u) : ℤ)) : k)

private theorem sumLogDerivative_regularRemainder (s : Finset ι)
    (u : ι → RatFunc k) (w : ι → k) (hu : ∀ i ∈ s, u i ≠ 0) :
    ∃ A B : Polynomial k, B.eval 0 ≠ 0 ∧
      (∑ i ∈ s, RatFunc.C (w i) * rationalLogDerivative (u i)) =
      RatFunc.C (∑ i ∈ s, w i * ord₀[u i]) / RatFunc.X + pRF A / pRF B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨⟨A, B, hB, hAB⟩, _⟩ :=
      rationalLogDerivative_simplePoleCoeff (hu i (Finset.mem_insert_self i s))
    obtain ⟨P, Q, hQ, hPQ⟩ :=
      ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    have hBq : B ≠ 0 := by intro e; exact hB (by simp [e])
    have hQq : Q ≠ 0 := by intro e; exact hQ (by simp [e])
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    refine ⟨C (w i) * A * Q + P * B, B * Q,
      by rw [eval_mul]; exact mul_ne_zero hB hQ, ?_⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hAB, hPQ]
    simp only [map_add, map_mul, RatFunc.algebraMap_C]
    field_simp [RatFunc.algebraMap_ne_zero hBq, RatFunc.algebraMap_ne_zero hQq, hX]
    ring

/-- If a rational derivative equals a finite constant-weighted sum of
rational logarithmic derivatives, the same weighted sum of the literal
orders at zero must vanish. Everything is in the native rational field. -/
theorem sum_weighted_ordersAtZero_eq_zero_of_rationalDerivative_eq
    (s : Finset ι) (u : ι → RatFunc k) (w : ι → k) (hu : ∀ i ∈ s, u i ≠ 0)
    {v : RatFunc k}
    (h : rationalDerivative v = ∑ i ∈ s, RatFunc.C (w i) * rationalLogDerivative (u i)) :
    (∑ i ∈ s, w i * ord₀[u i]) = 0 := by
  obtain ⟨A, B, hB, hAB⟩ := sumLogDerivative_regularRemainder s u w hu
  exact rationalDerivative_simplePoleCoeff_eq_zero hB (h.trans hAB)

/-- A nonzero weighted order sum obstructs an exact rational derivative
representation, without a Laurent-series or differential-field premise. -/
theorem rationalDerivative_ne_sum_logDerivatives_of_nonzero_order_sum
    (s : Finset ι) (u : ι → RatFunc k) (w : ι → k) (hu : ∀ i ∈ s, u i ≠ 0)
    (hne : (∑ i ∈ s, w i * ord₀[u i]) ≠ 0) (v : RatFunc k) :
    rationalDerivative v ≠ ∑ i ∈ s, RatFunc.C (w i) * rationalLogDerivative (u i) :=
  fun h => hne (sum_weighted_ordersAtZero_eq_zero_of_rationalDerivative_eq s u w hu h)

end C179Analytic
