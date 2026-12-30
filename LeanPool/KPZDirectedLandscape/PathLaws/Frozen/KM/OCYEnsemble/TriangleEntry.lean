/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates

/-! # Triangle entry -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- Read an entry of the triangular array, using `x` on the top row. -/
def triangleEntry (N : ℕ) (x : TodaState N) (u : TriangleCoordinates N)
    (k : Fin (N + 1)) (i : Fin (k.val + 1)) : ℝ :=
  if h : k.val < N then u ⟨⟨k.val, h⟩, i⟩ else x ⟨i.val, by omega⟩

end PathLaws.Polymer.OCY

end
