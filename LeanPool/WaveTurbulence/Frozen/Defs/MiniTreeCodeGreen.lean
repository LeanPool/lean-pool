/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import Mathlib.Data.Fin.VecNotation
public import LeanPool.WaveTurbulence.Frozen.Defs.MiniTreeCode
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree

/-!
# MiniTreeCode.green

Wave B tier B2 (WaveB2-Regular.lean), source: (file) WAVE-B v2 §2.7; L826–L829; L848–L850. Frozen
by ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

open Set

namespace WaveTurbulence

open TTree

namespace MiniTreeCode

/-- The green pair `(ρ-slot, ν-slot)`: the pair containing the other leaf child of `ρ`. -/
def green (m : MiniTreeCode) : Fin 3 × Fin 3 :=
  (![![(2, 1), (2, 1)], ![(2, 2), (2, 0)], ![(1, 0), (1, 2)]] : Fin 3 → Fin 2 →
    Fin 3 × Fin 3) m.c m.b

end MiniTreeCode
end WaveTurbulence
