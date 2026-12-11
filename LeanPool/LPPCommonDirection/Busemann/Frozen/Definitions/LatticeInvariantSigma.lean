/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Lattice invariant sigma

The sigma algebra of measurable events invariant under the full lattice action.
-/

@[expose] public section
open LPPDifferentiability

namespace LPP.Busemann

/-- The sigma algebra of measurable events invariant under the full lattice action.
Strong Existence, accepted source, lines 123–128. -/
@[instance_reducible]
def latticeInvariantSigma {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Lattice → Ω → Ω) : MeasurableSpace Ω :=
  ⨅ z : Lattice, @MeasurableSpace.invariants Ω m (T z)

end LPP.Busemann
