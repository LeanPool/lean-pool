/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.GBranch
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreeBranching
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath

/-!
# instDecidableEqGBranch

Wave B tier B1 (WaveB1-Core.lean), source: — (DecidableEq instance for `GBranch`; no source
object). Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

section Forest

open TTree
variable {w : ℕ} (tree : Fin w → TTree)

@[instance_reducible, instance] def instDecidableEqGBranch : DecidableEq (GBranch tree) :=
  inferInstanceAs (DecidableEq (Subtype _))

end Forest
end WaveTurbulence
