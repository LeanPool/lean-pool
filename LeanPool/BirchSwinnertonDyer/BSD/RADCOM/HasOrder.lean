/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Defs
public import LeanPool.BirchSwinnertonDyer.EllipticRank.Statement

/-!
# Analytic rank input for short models
We use a short integral model internally. When using its analytic order,
we can always refer back to the L-function of the original model, in order
to prove a theorem about precisely that L-function and its Euler factors.
Thus there is no need to transport the factors at finitely many bad primes
across a change of variables unless convenient.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- The L-function of some model over `ℚ` isomorphic to the curve `W` has analytic order exactly `a`
at `s = 1`. -/
def HasOrder (W : Curve) (a : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic)
    (u : WeierstrassCurve.VariableChange ℚ) (_ : u • E = W.weier ℚ)
    (L : ℂ → ℂ), OAI.NumberTheory.EllipticRank.IsLFunction E L ∧ analyticOrderAt L 1 = (a : ℕ∞)

/-- Rank lower bound: analytic order `a > 0` at `s = 1` implies there are `a` linearly independent
rational points. -/
def LowerShort : Prop :=
  ∀ (W : Curve) (a : ℕ), 0 < a → HasOrder W a →
    ∃ P : Fin a → W.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end OAI.NumberTheory.BSD.RADCOM
