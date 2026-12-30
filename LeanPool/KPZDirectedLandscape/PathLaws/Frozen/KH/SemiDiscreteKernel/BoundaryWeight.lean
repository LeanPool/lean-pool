/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd

/-! # Boundary weight -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The contribution to the boundary partition integral from entrance time `x`. -/
noncomputable def boundaryWeight (B : Environment) (β : InverseTemperature) (n : ℤ)
    (hn : 0 ≤ n) (f : ℝ → ℝ) (y : ℝ) (x : Set.Iic y) : ℝ :=
  f x.val * (zSd B β ⟨(0, n), hn⟩ ⟨(x.val, y), x.property⟩).val

end PathLaws.Polymer.SemiDiscrete

end
