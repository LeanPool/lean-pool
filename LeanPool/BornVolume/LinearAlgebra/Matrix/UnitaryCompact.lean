/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The Borel structure on the matrix unitary group

Tau Ceti supplies compactness of the matrix unitary group. Its Borel σ-algebra is the one
Mathlib's Haar measure needs.
-/

@[expose] public section

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix unitary group carries the Borel σ-algebra induced from its subspace topology. -/
noncomputable instance instMeasurableSpace :
    MeasurableSpace (Matrix.unitaryGroup ι ℂ) :=
  borel _

instance instBorelSpace : BorelSpace (Matrix.unitaryGroup ι ℂ) := ⟨rfl⟩

end Matrix.UnitaryGroup
