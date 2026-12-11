/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Environment law

The canonical iid site environment with marginal probability law mu.
-/

@[expose] public section

open MeasureTheory

namespace LPPDifferentiability

/-- The canonical iid site environment with marginal probability law mu. -/
noncomputable def environmentLaw (μ : Measure ℝ) :
    Measure Environment :=
  Measure.infinitePi (fun _ : Lattice => μ)

end LPPDifferentiability
