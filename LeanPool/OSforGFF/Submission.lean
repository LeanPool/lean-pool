/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OSforGFF.OS.Master
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_gaussianFreeField_satisfies_all_OS_axioms :
    ∀ (m : ℝ) [Fact (0 < m)], SatisfiesAllOS (muGFF m) :=
  _root_.OSforGFF.gaussianFreeField_satisfies_all_OS_axioms
