/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates

/-! # Triangle entry -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def triangleEntry (N : ℕ) (x : TodaState N) (u : TriangleCoordinates N)
    (k : Fin (N + 1)) (i : Fin (k.1 + 1)) : ℝ :=
  if h : k.1 < N then u ⟨⟨k.1, h⟩, i⟩ else x ⟨i.1, by omega⟩

end PathLaws.Polymer.OCY

end
