/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Exponential
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleEntry

/-! # Whittaker energy -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The sum of the exponential interaction terms between adjacent rows of the triangle. -/
noncomputable def whittakerEnergy (N : ℕ) (x : TodaState N)
    (u : TriangleCoordinates N) : ℝ :=
  ∑ k : Fin N, ∑ i : Fin (k.val + 1),
    (Real.exp (u ⟨k, i⟩ - triangleEntry N x u k.succ i.castSucc) +
      Real.exp (triangleEntry N x u k.succ i.succ - u ⟨k, i⟩))

end PathLaws.Polymer.OCY

end
