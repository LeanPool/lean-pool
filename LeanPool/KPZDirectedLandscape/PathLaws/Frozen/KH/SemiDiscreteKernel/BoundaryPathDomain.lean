/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryDomain

/-! # Boundary path domain -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

def boundary_path_domain (B : Environment) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, boundary_domain B β n f y

end PathLaws.Polymer.SemiDiscrete

end
