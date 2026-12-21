/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Bundle profiles -/

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

/-- Bundle a family of continuous real paths as one continuous path into the product. -/
def bundleProfiles {ι : Type*} (f : ι → C(ℝ, ℝ)) : C(ℝ, ι → ℝ) :=
  ContinuousMap.piEquiv ℝ (fun _ : ι => ℝ) f

end PathLaws.WholeLine

end
