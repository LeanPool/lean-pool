/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OrderedPair
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.LastPassage

/-!
# Ordered passage

Terminal-excluded passage on its actual ordered-pair carrier.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- Terminal-excluded passage on its actual ordered-pair carrier. -/
noncomputable def orderedPassage (ω : Environment) (p : OrderedPair) : ℝ :=
  lastPassage ω p.val.1
    ((p.val.2.1 - p.val.1.1).toNat, (p.val.2.2 - p.val.1.2).toNat)

end LPP.Busemann
