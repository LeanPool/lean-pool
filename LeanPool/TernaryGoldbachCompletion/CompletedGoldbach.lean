/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.GeneralizedRiemannHypothesis.Main
public import LeanPool.TernaryGoldbachCompletion.CompletedFiniteRows

/-! # CompletedGoldbach

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace CompletedGoldbach

/-- Every odd natural number greater than five is a sum of three primes. -/
theorem ternary_goldbach : TernaryGoldbach.Statement :=
  GoldbachFinite.completed_of_release GRH.riemannHypothesis GRH.LFunction_eq_zero_re_of_isPrimitive


end CompletedGoldbach
