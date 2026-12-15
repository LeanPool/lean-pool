/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

-- From openai/math at 231fff3d84657fd4e36282e32c099d048bbe6b68.
-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.OAI.Computability.BinPacking.Packing.PhaseIteration

/-!
# Competing Trees
-/

@[expose] public section

namespace OAI

namespace BinPackingGap

/-- The pair of competing trees extracted from the auxiliary tree with enough phases for the
requested depth demand. -/
def competingTrees (d : ℕ) (hd : 0 < d) : CompetingTrees d :=
  CompetingTrees.ofAuxiliary d hd (buildAuxiliary (2 * d - 1))

theorem exists_competingTrees (d : ℕ) (hd : 0 < d) : Nonempty (CompetingTrees d) :=
  ⟨competingTrees d hd⟩

end BinPackingGap

end OAI
