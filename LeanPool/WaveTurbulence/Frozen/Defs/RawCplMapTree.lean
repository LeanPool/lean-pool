/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.RawCpl
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath

/-!
# RawCpl.mapTree

Wave B tier B2 (WaveB2-Regular.lean), source: (section) T Def `defreg`, L826–L829. Frozen by
ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

namespace WaveTurbulence

open TTree

namespace RawCpl

/-- Apply `f` to the tree on side `j`. -/
def mapTree (R : RawCpl) (j : Fin 2) (f : TTree → TTree) : TTree × TTree :=
  if j = 0 then (f R.1.1, R.1.2) else (R.1.1, f R.1.2)

end RawCpl
end WaveTurbulence
