/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.PoissonSimplex.WithEndpoints

/-! # Path length -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The sum of row increments on the intervals between successive jumps. -/
noncomputable def pathLength {k : ℕ} (f : RowProfiles k) (xy : TimeInterval)
    (t : jumpSimplex k xy) : ℝ :=
  ∑ j : Fin (k + 1),
    (f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.succ) -
      f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.castSucc))

end PathLaws.DL

end
