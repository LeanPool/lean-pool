/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.GardenMatchesTreeCouple
public import LeanPool.WaveTurbulence.Frozen.Defs.IsPairedTree
public import LeanPool.WaveTurbulence.Frozen.Defs.RawCpl
public import LeanPool.WaveTurbulence.Frozen.Defs.RawRegular
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree

/-!
# IsRegularTree

Wave B tier B2 (WaveB2-Regular.lean), source: T Def `defreg`. Frozen by ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

open TTree

/-- **A regular tree** (T Def `defreg`): a paired tree `𝒯` such that `(𝒯, •)` (sign `+`; `(•, 𝒯)`
  for
sign `-`) is a regular couple with the lone leaf paired with `•`. -/
def IsRegularTree (G : Garden 1) : Prop :=
  IsPairedTree G ∧ ∃ R : RawCpl, RawRegular R ∧ G.MatchesTreeCouple R

end WaveTurbulence
