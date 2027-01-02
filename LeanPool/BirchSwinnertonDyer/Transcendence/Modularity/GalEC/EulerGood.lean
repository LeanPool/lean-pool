/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.Transcendence.Modularity.GalEC.Trace
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

/-!
# Compatibility of L-coefficients and traces at good primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Filter

/-- For all but finitely many primes `q`, `E` has a model over `ℤ_[q]` and its `q`-th L-coefficient
is `E.a q`. -/
def EulerGoodTheory : Prop :=
  ∀ E : EC ℚ, ∀ᶠ q : Nat.Primes in cofinite,
    (∃ M : EC ℤ_[q], M.Gives E) ∧ E.toWeierstrassCurve.LFunction q = E.a q

end OAI.NumberTheory.Transcendence.Modularity.EC
