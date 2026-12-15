/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ReadL1.Explicit
public import LeanPool.ReadL1.Main
public import LeanPool.ReadL1.Operator
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_invariant_subspace_problem_l1 :
    ∃ (T : ↥(lp (fun (_x : ℕ) ↦ ℂ) 1) →L[ℂ] ↥(lp (fun (_x : ℕ) ↦ ℂ) 1)),
      IsEmpty (InvariantSubspaceProblem.ClosedInvariantSubspace T) :=
  _root_.ReadL1.invariant_subspace_problem_l1

public theorem problem_norm_readOp_le :
    ∀ {d : ℕ → ℕ} (h : ReadL1.GrowthHyp d), ‖ReadL1.readOp h‖ ≤ ReadL1.alpha :=
  _root_.ReadL1.norm_readOp_le

public theorem problem_theorem7Hyp_dRead :
    ReadL1.Theorem7Hyp ReadL1.dRead :=
  _root_.ReadL1.theorem7Hyp_dRead
