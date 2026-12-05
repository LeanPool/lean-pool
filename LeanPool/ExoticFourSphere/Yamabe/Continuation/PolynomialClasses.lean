/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuation: Polynomial Classes
-/

namespace ExoticFourSphere

namespace Yamabe.Continuation.RationalCohomology

/-- Topological sphere of dimension `n` in Euclidean space. -/
public abbrev sphereEucl (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

end Yamabe.Continuation.RationalCohomology

end ExoticFourSphere
