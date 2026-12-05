/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import Mathlib.Data.Finset.Powerset
public import LeanPool.WaveTurbulence.Frozen.Defs.ChosenSet
public import LeanPool.WaveTurbulence.Frozen.Defs.InstDecidableIsSpecialSet
public import LeanPool.WaveTurbulence.Frozen.Defs.IsSpecialSet
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath

/-!
# specialSets

Wave B tier B2 (WaveB2-Regular.lean), source: (file) WAVE-B v2 §2.7; L826–L829; L848–L850. Frozen
by ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

open TTree

/-- The special subsets of `𝒩^ch` (a finite set). -/
def specialSets {w : ℕ} (links : List ((Fin w × Path) × (Fin w × Path))) :
    Finset (Finset (Fin w × Path)) :=
  (chosenSet links).powerset.filter (IsSpecialSet links)

end WaveTurbulence
