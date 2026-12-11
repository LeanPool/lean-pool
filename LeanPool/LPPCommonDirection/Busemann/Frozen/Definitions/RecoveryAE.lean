/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Recovery
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Almost-sure zero-temperature recovery relative to a supplied weight map. -/

@[expose] public section

open MeasureTheory LPPDifferentiability

namespace LPP.Busemann

/-- Definition 4.3 at zero temperature, using the approved pointwise recovery predicate. -/
def recoversWeightMapAE {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (weights : Ω → Environment)
    (B : Lattice → Lattice → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, recoversEnvironment (weights ω) (fun x y => B x y ω)

end LPP.Busemann
