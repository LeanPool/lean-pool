/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.GeneralizedBusemann

/-!
# Invariant cocycle tilt

The random invariant tilt, with the source's negative sign.
-/

@[expose] public section
open MeasureTheory LPPDifferentiability

namespace LPP.Busemann

/-- The random invariant tilt, with the source's negative sign. The source domain is Khat;
no value is exported for a nonintegrable field. Strong Existence, lines 354–358. -/
noncomputable def invariantCocycleTilt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Lattice → Ω → Ω)
    (weights : Ω → Environment) (B : Lattice → Lattice → Ω → ℝ)
    (_hB : IsGeneralizedBusemann P T weights B) (ω : Ω) : ℝ × ℝ :=
  (-(P[B 0 (1, 0) | latticeInvariantSigma T] ω),
    -(P[B 0 (0, 1) | latticeInvariantSigma T] ω))

end LPP.Busemann
