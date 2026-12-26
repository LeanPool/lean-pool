/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartition
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Time partition mesh -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The maximum length of a subinterval of the time partition. -/
noncomputable def TimePartition.mesh {T : ℝ≥0} (p : TimePartition T) : ℝ≥0 :=
  Finset.univ.sup (fun k : Fin p.count =>
    (p.point k.succ).val - (p.point k.castSucc).val)

end PathLaws

end
