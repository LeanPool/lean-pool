/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Effective.Line.Statement
import LeanPool.ABCConjecture.Effective.Line.FrobeniusComparison
import LeanPool.ABCConjecture.Effective.Line.ValuedZeroEstimate
import LeanPool.ABCConjecture.Effective.Line.DerivativeEstimate
import LeanPool.ABCConjecture.Effective.Line.SpanIdentity
import LeanPool.ABCConjecture.Effective.Line.DegreeRestoration
import LeanPool.ABCConjecture.Count.Main
import LeanPool.ABCConjecture.Effective.Line.Specialization

/-!
# Nonvanishing on the line

Frobenius comparison gives a valued zero estimate and hence a large
invariant derivative. The span identity and degree restoration then
yield a nonvanishing polynomial at each admissible ratio.
-/

namespace OAI.NumberTheory.ABC.Effective.Line

public theorem nonvanishing : Nonvanishing := by
  refine Specialize.reduction ABC.Count.auxBound ?_ restore
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end OAI.NumberTheory.ABC.Effective.Line
