/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.Arithmetic
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Set.Card

/-!
# Necessity interface

In the two cases of the box of C (formulated here for tuples on curve
function fields), the excess over c times the radical is unbounded,
over a fixed number field. In fact we have this away from any finite set
of points.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter

/-- The function-field criterion forcing arithmetic excess along the low-genus curve. -/
def Necessity : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [IsCurve F] (x : Fin 4 → F),
    (∀ i, x i ≠ 0) →
    0 < deg (lineDiv x) →
    ∀ c : ℝ, 1 < c → genus F ≤ 1 →
      c * (2 * genus F - 2 + (marks x).ncard : ℝ) ≤ deg (lineDiv x) →
      ∃ (E : Num) (_ : NumberField E), ∀ C : ℝ,
        ∃ᶠ P : Place F in cofinite, (∀ i, P.res (x i) ∈ E) ∧
          c * rad E (P.res ∘ x) + C < hgt (P.res ∘ x)

end OAI.NumberTheory.Vojta.Unbounded.Four
