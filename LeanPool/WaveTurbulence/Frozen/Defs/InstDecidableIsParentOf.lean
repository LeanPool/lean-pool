/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.GBranch
public import LeanPool.WaveTurbulence.Frozen.Defs.GBranchIsParentOf
public import LeanPool.WaveTurbulence.Frozen.Defs.GLeaf
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreeBranching
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreeLeaves
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath

/-!
# instDecidableIsParentOf

Wave B tier B1 (WaveB1-System.lean), source: — (Decidable instance for `IsParentOf`; no source
object). Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

section Kernels

variable {w : ℕ}

@[instance_reducible, instance] def instDecidableIsParentOf {w : ℕ} {tree : Fin w → TTree}
    (b : GBranch tree) (ℓ : GLeaf tree) : Decidable (b.IsParentOf ℓ) := by
  unfold GBranch.IsParentOf
  infer_instance

end Kernels
end WaveTurbulence
