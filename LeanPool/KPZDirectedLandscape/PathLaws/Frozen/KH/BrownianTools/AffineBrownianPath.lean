/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.LinearDriftPath

/-! # Affine brownian path -/

@[expose] public section

open Set
universe u v

namespace PathLaws

/-- Apply a spatial scale and add a linear drift to the continuous path. -/
noncomputable def affineBrownianPath (σ m : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  σ • w + linearDriftPath m

end PathLaws

end
