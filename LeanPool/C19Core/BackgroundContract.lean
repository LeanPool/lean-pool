/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Foundation

/-! The shared occupied-background contract for canonical LFM runs. -/

@[expose] public section

namespace LeanDirac

variable {Site : Type}

noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: matterBackgroundDensity. -/
def matterBackgroundDensity (state : State Site) (site : Site) : ℝ :=
  density (state.psi site)

/-- Exported C19Core declaration: OccupiedMatterBackground. -/
structure OccupiedMatterBackground (state : State Site) : Prop where
  positive : ∀ site, 0 < matterBackgroundDensity state site

/-! New cosmological derivations consume this typed state. -/
/-- A typed state carrying the occupied-background contract. -/
structure CanonicalOccupiedState (Site : Type) where
  /-- Exported field state. -/
  state : State Site
  background : OccupiedMatterBackground state

end
end LeanDirac
