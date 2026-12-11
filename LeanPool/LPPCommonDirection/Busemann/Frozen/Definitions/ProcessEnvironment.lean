/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessSample

/-!
# Process environment

The original environment coordinate of the extension.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The original environment coordinate of the extension. -/
def processEnvironment (s : ProcessSample) : Environment := s.1

end LPP.Busemann
