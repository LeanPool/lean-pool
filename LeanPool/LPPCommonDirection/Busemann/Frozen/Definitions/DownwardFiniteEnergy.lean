/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OutsideSigma
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Downward finite energy -/

@[expose] public section

open LPPDifferentiability MeasureTheory

namespace LPP.Busemann

/-- Positive-probability lower weight events have positive conditional probability
almost everywhere given the outside weights and cocycle increments. -/
noncomputable def HasDownwardFiniteEnergy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (weights : Ω → Environment)
    (B : Lattice → Lattice → Ω → ℝ) : Prop := by
  classical
  exact ∀ K : ℝ, 0 < P {ω | weights ω 0 ≤ K} →
    ∀ᵐ ω ∂P, 0 < P[(Set.indicator {ω | weights ω 0 ≤ K} (fun _ => (1 : ℝ))) |
      outsideSigma weights B {0}] ω

end LPP.Busemann
