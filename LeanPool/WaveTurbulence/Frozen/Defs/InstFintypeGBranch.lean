/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.ForestSet
public import LeanPool.WaveTurbulence.Frozen.Defs.GBranch
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreeBranching
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath

/-!
# instFintypeGBranch

Wave B tier B1 (WaveB1-Core.lean), source: — (Fintype instance for `GBranch`; no source object).
Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

section Forest

open TTree
variable {w : ℕ} (tree : Fin w → TTree)

@[instance_reducible, instance] def instFintypeGBranch : Fintype (GBranch tree) :=
  Fintype.subtype (forestSet tree TTree.branching) fun a => by
    simp only [forestSet, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    constructor
    · rintro ⟨j, q, hq, rfl⟩
      exact hq
    · intro h
      exact ⟨a.1, a.2, h, rfl⟩

end Forest
end WaveTurbulence
