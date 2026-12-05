/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.GBranch
public import LeanPool.WaveTurbulence.Frozen.Defs.GBranchChild
public import LeanPool.WaveTurbulence.Frozen.Defs.GBranchToNode
public import LeanPool.WaveTurbulence.Frozen.Defs.GNode
public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.Mom
public import LeanPool.WaveTurbulence.Frozen.Defs.ResFactor

/-!
# omegaNode

Wave B tier B1 (WaveB1-Core.lean), source: T (defomega). Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

section Decorations

variable {w : ℕ} (G : Garden w)

/-- `Ω_𝔫` of a branching node for a vector decoration `k` (T (defomega)). -/
noncomputable def omegaNode {d : ℕ} (k : GNode G.tree → Mom d) (b : GBranch G.tree) : ℝ :=
  resFactor (k (b.child 0)) (k (b.child 1)) (k (b.child 2)) (k b.toNode)

end Decorations
end WaveTurbulence
