/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.PairedOrderGraph

/-!
# Paired skorokhod path

Paired traces whose chronological order graph is compact.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- Paired traces whose chronological order graph is compact. -/
def PairedSkorokhodPath (S : Set ℝ) (J : Type*) :=
  {f : RawPairedTrace S J // IsCompact (pairedOrderGraph S f)}

end LPP.Busemann
