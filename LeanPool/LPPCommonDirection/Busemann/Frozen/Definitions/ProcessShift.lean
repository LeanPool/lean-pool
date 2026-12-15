/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessSample
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv

/-!
# Process shift

Translation of both the original weights and the edge array by the same lattice vector.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- Translation of both the original weights and the edge array by the same lattice vector. -/
def processShift (z : Lattice) (s : ProcessSample) : ProcessSample :=
  (environmentTranslationEquiv z s.1, fun j x i => s.2 j (z + x) i)

end LPP.Busemann
