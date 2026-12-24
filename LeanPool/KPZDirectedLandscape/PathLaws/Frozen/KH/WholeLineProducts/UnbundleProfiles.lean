/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Unbundle profiles -/

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

/-- Extract the family of continuous coordinate paths from a product-valued path. -/
def unbundleProfiles {ι : Type*} (f : C(ℝ, ι → ℝ)) : ι → C(ℝ, ℝ) :=
  (ContinuousMap.piEquiv ℝ (fun _ : ι => ℝ)).symm f

end PathLaws.WholeLine

end
