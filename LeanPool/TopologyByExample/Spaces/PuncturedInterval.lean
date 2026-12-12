/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SeparatedRealSubsets
public import Mathlib.Tactic.NormNum

/-!
# The open unit interval with its midpoint removed

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology
namespace TopologyByExample.PuncturedInterval

/-- The exact subset in Example 32, item 5. -/
def subset : Set ℝ := Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1

/-- The punctured interval is the sum of two real lines. -/
def homeomorph : subset ≃ₜ ℝ ⊕ ℝ :=
  (SeparatedRealSubsets.cutHomeomorph (Ioo 0 (1 / 2)) (Ioo (1 / 2) 1) (1 / 2)
    (fun _ h ↦ h.2) (fun _ h ↦ h.1)).trans
      ((SeparatedRealSubsets.intervalReal 0 (1 / 2) (by norm_num)).sumCongr
        (SeparatedRealSubsets.intervalReal (1 / 2) 1 (by norm_num)))

end TopologyByExample.PuncturedInterval
