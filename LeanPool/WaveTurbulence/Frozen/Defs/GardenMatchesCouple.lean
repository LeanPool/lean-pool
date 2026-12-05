/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.GLeaf
public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.IsCouple
public import LeanPool.WaveTurbulence.Frozen.Defs.SymmPairs
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreeLeaves
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath

/-!
# Garden.MatchesCouple

Wave B tier B2 (WaveB2-Regular.lean), source: (section) T Def `defreg`, L826–L829. Frozen by
ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

open TTree

/-- A couple carrier `G` has the trees `T = (𝒯⁺, 𝒯⁻)` and the leaf pairs of the list `P`
  (unordered). -/
def Garden.MatchesCouple (G : Garden 2) (T : TTree × TTree)
    (P : List ((Fin 2 × Path) × (Fin 2 × Path))) : Prop :=
  IsCouple G ∧ G.tree 0 = T.1 ∧ G.tree 1 = T.2 ∧
    ∀ ℓ : GLeaf G.tree, (ℓ.1, (G.pair ℓ).1) ∈ symmPairs P

end WaveTurbulence
