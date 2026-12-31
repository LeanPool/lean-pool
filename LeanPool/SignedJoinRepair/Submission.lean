/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair
meta import LeanPoolLinters.Challenge

/-! # A quotient product for the six-state Hamiltonian-cycle join -/

challenge_pair

public theorem exactRepair : ClosureOriginal.ExactRepair :=
  ClosureOriginal.exact_repair

public theorem blockTransformSpec : ClosureBlockSpec.BlockTransformSpec :=
  ClosureBlockProof.block_transform_spec
