/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.Results
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

universe u

public theorem uniformEventualCategoricity :
    (∃ threshold : Cardinal.{u} → Cardinal.{u}, AEC.IsUniformThreshold threshold) :=
  AEC.theorem_1_2

public theorem qualitativeEventualCategoricity :
    ∀ K : AEC.AbstractElementaryClass.{u}, AEC.CategoricalUnbounded K → AEC.CategoricalOnTail K :=
  AEC.theorem_1_3
