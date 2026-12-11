/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv

/-!
# Shift environment

`T_z ω`, Section 2.1: translation of the weight environment by `z`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `T_z ω`, Section 2.1: translation of the weight environment by `z`. -/
abbrev shiftEnvironment := environmentTranslationEquiv

end LPP.NoThreeGeodesics
