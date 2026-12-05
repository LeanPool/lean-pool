/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.MiniCplCode
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree

/-!
# MiniCplCode.partner

Wave B tier B2 (WaveB2-Regular.lean), source: (file) WAVE-B v2 §2.7; L826–L829; L848–L850. Frozen
by ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

namespace WaveTurbulence

open TTree

/-- The slot of the `-` tree paired with slot `x` of the `+` tree. -/
def MiniCplCode.partner (c : MiniCplCode) (x : Fin 3) : Fin 3 := if c = 0 then x else 2 - x

end WaveTurbulence
