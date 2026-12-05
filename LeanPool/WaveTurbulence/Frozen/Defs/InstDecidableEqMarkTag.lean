/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.MarkTag

/-!
# instDecidableEqMarkTag

Wave B tier B1 (WaveB1-Core.lean), source: — (DecidableEq instance for `MarkTag`; no source
object). Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

namespace WaveTurbulence

@[instance_reducible, instance] def instDecidableEqMarkTag : DecidableEq MarkTag := fun a b =>
  match a, b with
  | .lower, .lower => isTrue rfl
  | .lower, .equal => isFalse fun h => MarkTag.noConfusion h
  | .equal, .lower => isFalse fun h => MarkTag.noConfusion h
  | .equal, .equal => isTrue rfl

end WaveTurbulence
