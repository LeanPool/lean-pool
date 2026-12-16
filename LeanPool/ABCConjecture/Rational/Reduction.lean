/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Rational.ListBound
public import LeanPool.ABCConjecture.Obstruction
import LeanPool.ABCConjecture.Rational.Assembly
import LeanPool.ABCConjecture.Rational.Deduction
import LeanPool.ABCConjecture.Rational.Transfer
import LeanPool.ABCConjecture.Vanishing.Stability
import LeanPool.ABCConjecture.Vanishing.Target
import LeanPool.ABCConjecture.Count.Main
import LeanPool.ABCConjecture.Zero.Main
import LeanPool.ABCConjecture.Rational.ProbesMain
import LeanPool.ABCConjecture.Rational.Residual
import LeanPool.ABCConjecture.Rational.Split

/-!
# Classical abc from the finite obstruction

The reduction obtains the existential multiplier from the finite-list obstruction.
The released preprint *The abc conjecture* uses the analogous separated-height
argument for the exceptional-range theorem `thm:scales` in §13.1.
-/

namespace OAI.NumberTheory.ABC.Rational

/-- Finite-list result, from the finite obstruction. -/
public theorem forbidden (h : FiniteObstruction) : Forbidden :=
  assemble (integerObstruction_of_finiteObstruction h)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma

/-- Classical abc, from the finite obstruction. -/
public theorem reduction (h : FiniteObstruction) : Conjecture :=
  of_forbidden (forbidden h)

end OAI.NumberTheory.ABC.Rational
