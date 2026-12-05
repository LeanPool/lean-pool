/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePre

/-!
# TTree.branching

Wave B tier B1 (WaveB1-Core.lean), source: (section) T Def `deftree`, L625–L631. Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

namespace TTree

/-- Addresses of the branching nodes `𝒩`. -/
def branching : TTree → Finset Path
  | leaf => ∅
  | node l m r => insert [] (pre 0 l.branching ∪ pre 1 m.branching ∪ pre 2 r.branching)

end TTree
end WaveTurbulence
