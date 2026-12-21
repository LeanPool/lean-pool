/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.Path
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowLevel

/-! # Has jump times -/

@[expose] public section

namespace PathLaws.DL

/-- The condition identifying the row path with the prescribed vector of jump times. -/
def HasJumpTimes {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) (t : jumpSimplex k xy) : Prop :=
  ∀ j : Fin k, ∀ s : Set.Icc xy.val.1 xy.val.2,
    (s.val < t.val j → rowLevel ℓ j.castSucc ≤ π.val s) ∧
      (t.val j ≤ s.val → π.val s ≤ rowLevel ℓ j.succ)

end PathLaws.DL

end
