/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.RawPairedTrace

/-!
# Paired trace graph

The two poles and both finite traces of a paired path.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The two poles and both finite traces of a paired path. -/
def pairedTraceGraph {J : Type*} (S : Set ℝ) (f : RawPairedTrace S J) :
    Set (SqueezedState J) :=
  {p | p = .bottom ∨ p = .top ∨
    ∃ t : {u : ℝ // u ∈ S},
      p = .finite (f.1 t) t.val ∨ p = .finite (f.2 t) t.val}

end LPP.Busemann
