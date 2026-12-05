/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import Mathlib.Order.Fin.Basic
public import LeanPool.WaveTurbulence.Frozen.Defs.AddrExt
public import LeanPool.WaveTurbulence.Frozen.Defs.IsSpecialSet
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath

/-!
# instDecidableIsSpecialSet

Wave B tier B2 (WaveB2-Regular.lean), source: — (Decidable instance for `IsSpecialSet`; no source
object). Frozen by ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

open TTree

@[instance_reducible, instance] def instDecidableIsSpecialSet {w : ℕ} (links : List ((Fin w × Path)
    × (Fin w × Path)))
    (Z : Finset (Fin w × Path)) : Decidable (IsSpecialSet links Z) := by
  unfold IsSpecialSet
  infer_instance

end WaveTurbulence
