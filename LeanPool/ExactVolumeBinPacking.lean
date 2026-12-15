/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

public import LeanPool.ExactVolumeBinPacking.NormalizedPacking

/-!
# Unbounded additive gaps in exact-volume three-item bin packing

Source: doi:10.5281/zenodo.24869188, url:https://github.com/Kuberwastaken/exact-volume-bin-packing/blob/80b84fcf70206821afbdde6ea0bb24b51c5619f5/PROOF.md
Authors: Kuber Mehta, OpenAI
Status: verified
Main declarations: `ExactPacking.refute_conjecture_9_1`, `ExactPacking.unbounded_deficit`,
  `NormalizedPacking.unbounded_normalized_gap`
Tags: bin packing, configuration linear programming, integrality gaps, fractional matching
MSC: 90C27, 05C65, 68W25
-/

-- Modified for Lean Pool.
