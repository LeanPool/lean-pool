/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TimeBox

/-!
# timeBoxGt

Wave B tier B2 (WaveB2-Statements.lean), source: (file) WAVE-B v2 §4.11; T Prop `regref1`;
L1145–L1232. Frozen by ruling D8
(`docs/DECISIONS.md#D8`); do not edit.
-/

@[expose] public section

open Set

namespace WaveTurbulence

open TTree

/-- The time box `([q, q+1] × [q', q'+1]) ∩ {t > s}` of regular trees. -/
def timeBoxGt (q q' : ℝ) : Set (Fin 2 → ℝ) := {ts | ts ∈ timeBox q q' ∧ ts 1 < ts 0}

end WaveTurbulence
