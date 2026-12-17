/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHChartCutoffSmooth

/-! # Realification Module Topology -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem realification_moduleTopology_t2 {κ L : Type*} [Finite κ]
    [AddCommGroup L] [Module ℚ L] (b : Basis κ ℚ L) :
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] L)
    T2Space (ℝ ⊗[ℚ] L) := by
  let _ := Fintype.ofFinite κ
  let := moduleTopology ℝ (ℝ ⊗[ℚ] L)
  have hc : Continuous (b.baseChange ℝ).equivFun :=
    IsModuleTopology.continuous_of_linearMap (b.baseChange ℝ).equivFun.toLinearMap
  exact T2Space.of_injective_continuous (b.baseChange ℝ).equivFun.injective hc

end Erdos3

end

end OAI
