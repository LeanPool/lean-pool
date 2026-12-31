/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Coda

/-!
# Completed L-functions of elliptic curves over the rational numbers

Modularity gives the Hasse–Weil L-function of every elliptic curve over `ℚ` an entire
continuation and a functional equation relating `s` and `2 - s`.
-/

public section

namespace OAI.NumberTheory.RankCircuits

/-- The Euler product of every elliptic curve over `ℚ` continues to an entire function, and its
completion is entire and satisfies a functional equation with sign `1` or `-1`. -/
theorem completion_exists : CompletionExistence :=
  LT.modularity.completion

end OAI.NumberTheory.RankCircuits
