/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree

/-!
# treeOfSign

Wave B tier B2 (WaveB2-Regular.lean), source: (file) WAVE-B v2 §2.7; L826–L829; L848–L850. Frozen
by ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

open Set

namespace WaveTurbulence

open TTree

/-- The tree of a couple code on the side of sign `s` (`+`: `𝒯⁺`). -/
def treeOfSign (T : TTree × TTree) (s : ℤˣ) : TTree := if s = 1 then T.1 else T.2

end WaveTurbulence
