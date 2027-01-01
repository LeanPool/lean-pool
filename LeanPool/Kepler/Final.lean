/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Assembly
public import LeanPool.Kepler.DensityBridge

/-!
# The Kepler conjecture and its density consequences

The packing bound yields the sharp density in the two volume-based
formulations, with the lower bound supplied by the face-centered cubic packing.
-/

@[expose] public section

/-! # Top-Level Unconditional Entry Point (`Kepler.Final`)

Exports the complete, unconditional proof of the Kepler Conjecture in all
three community-standard formulations (all pure Standard Three:
`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `native_decide`):

1. **Flyspeck counting formulation** (`the_main_statement.hl:19-24`):
   `Kepler.the_kepler_conjecture_e2e` (and canonical alias `Kepler.the_kepler_conjecture`).
2. **`SAIR Mathathon P15 / Sphere-Packing-Lean` (`ENNReal`) formulation**:
   `Kepler.spherePackingConstant_three_eq`
   (`SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)`).
3. **`lean-eval` (`ℝ`) formulation**:
   `Kepler.leanEval_delta_three_eq` (`Δ 3 = Real.pi / Real.sqrt 18`).
-/

namespace Kepler

/-- **The Kepler Conjecture** (Flyspeck counting formulation, end-to-end):
    for every packing `V` of unit balls in ℝ³ there exists `c : ℝ` such that
    for all `r ≥ 1`, `|(V ∩ ball 0 r)| ≤ π r³ / √18 + c r²`. -/
theorem the_kepler_conjecture_e2e :
    ∀ V : Set Space3, Packing V →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ Metric.ball 0 r).ncard : ℝ) ≤
          Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2 :=
  Assembly.the_kepler_conjecture_from_interfaces

/-- Canonical alias for `Kepler.the_kepler_conjecture_e2e` (replaces the
    retired Phase-1 placeholder previously in `Kepler.Statement`). -/
theorem the_kepler_conjecture : TheKeplerConjectureStmt :=
  the_kepler_conjecture_e2e

/-- **Unconditional `SAIR Mathathon P15 / Sphere-Packing-Lean` (`ENNReal`) theorem**:
    the 3-dimensional sphere packing constant equals `π / √18`. -/
theorem spherePackingConstant_three_eq :
    SpherePackingBridge.SpherePackingConstant 3 =
      ENNReal.ofReal (Real.pi / Real.sqrt 18) :=
  Kepler.DensityBridge.spherePackingConstant_three_eq the_kepler_conjecture_e2e

/-- **Unconditional `lean-eval` (`ℝ`) theorem**:
    the 3-dimensional optimal packing density `Δ 3` equals `π / √18`. -/
theorem leanEval_delta_three_eq :
    LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18 :=
  Kepler.DensityBridge.leanEval_delta_three_eq the_kepler_conjecture_e2e


end Kepler

end
