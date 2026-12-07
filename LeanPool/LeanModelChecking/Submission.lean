/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanModelChecking.LTLNBWResult
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_for_any_LTL_formula_exists_an_equivalent_NBW :
    LeanModelChecking.forAnyLTLFormulaExistsAnEquivalentNBWStatement :=
  _root_.LeanModelChecking.for_any_LTL_formula_exists_an_equivalent_NBW
