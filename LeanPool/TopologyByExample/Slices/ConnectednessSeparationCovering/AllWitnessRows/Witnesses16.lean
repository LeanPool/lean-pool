/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.AllWitnessRows.Table
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard00
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard01
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard02
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard03
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard04
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard05
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard06
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard07
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard08
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard09
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard10
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard11
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard12
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard13
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard14
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard15

/-! # Realizability of rows in the witness table -/

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses

universe u

/-- Every indexed row in this range has a concrete topological witness. -/
theorem witness_range_1440 (i : Fin 1448) (lower : 1440 ≤ i.val)
    (upper : i.val < 1448) : witnessRows i ∈ realisedRows :=
  if below0 : i.val < 1444 then
    if below1 : i.val < 1442 then
      if below2 : i.val < 1441 then
        witness_mem_of_val_eq i ⟨1440, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below2) lower) existsRow1440
      else
        witness_mem_of_val_eq i ⟨1441, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below2)) existsRow1441
    else
      if below2 : i.val < 1443 then
        witness_mem_of_val_eq i ⟨1442, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below1)) existsRow1442
      else
        witness_mem_of_val_eq i ⟨1443, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below0) (Nat.not_lt.mp below2)) existsRow1443
  else
    if below1 : i.val < 1446 then
      if below2 : i.val < 1445 then
        witness_mem_of_val_eq i ⟨1444, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below0)) existsRow1444
      else
        witness_mem_of_val_eq i ⟨1445, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below1) (Nat.not_lt.mp below2)) existsRow1445
    else
      if below2 : i.val < 1447 then
        witness_mem_of_val_eq i ⟨1446, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ below2) (Nat.not_lt.mp below1)) existsRow1446
      else
        witness_mem_of_val_eq i ⟨1447, of_decide_eq_true rfl⟩
          (Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.not_lt.mp below2)) existsRow1447

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
