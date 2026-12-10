/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.LookupOperation

/-! # GlobalPool

Part of the certified ternary Goldbach development. -/

@[expose] public section

open Real
namespace GoldbachEnergy

/-- An operation, operand indices, and claimed enclosure in the shared arithmetic pool. -/
structure PoolNode where
  /-- The arithmetic or lookup operation stored in the node. -/
  op : LookupOp
  /-- The index of the left operand in the pool. -/
  left : Nat
  /-- The index of the right operand in the pool. -/
  right : Nat
  /-- The claimed rational enclosure for the node's value. -/
  bound : RatBounds

/-- The literal-zero node used for out-of-range references. -/
def PoolNode.zero : PoolNode := ⟨.ordinary (.lit 0), 0, 0, zeroBounds⟩
/-- An array of arithmetic nodes shared among certificate templates. -/
abbrev Pool := Array PoolNode

/-- Read a pool node, supplying the zero node out of range. -/
def Pool.node (p : Pool) (i : Nat) := p.getD i PoolNode.zero
/-- Read the bound of an earlier node, supplying the zero interval otherwise. -/
def Pool.prior (p : Pool) (i j : Nat) := if j < i then (p.node j).bound else zeroBounds

/-- Validate one node against earlier pool bounds and the lookup function. -/
def Pool.test (p : Pool) (t : Nat → LookupEntry) (i : Nat) : Bool :=
  let n := p.node i
  n.op.test t (fun _ => zeroBounds) n.bound (p.prior i n.left) (p.prior i n.right)

/-- Interpret a pool node recursively using only earlier nodes. -/
noncomputable def Pool.value (p : Pool) (i : Nat) : ℝ :=
  let n := p.node i
  n.op.code.value (fun _ => 0) (if _h : n.left < i then p.value n.left else 0)
    (if _h : n.right < i then p.value n.right else 0)
termination_by i

theorem Pool.correct (p : Pool) {t : Nat → LookupEntry} (ht : ∀ j, (t j).Correct)
    (hc : ∀ i, i < p.size → p.test t i = true) (i : Nat) (hi : i < p.size) : (p.node
      i).bound.Contains (p.value i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have prior (j : Nat) : (p.prior i j).Contains (if j < i then p.value j else 0) := by
      by_cases hj : j < i
      · simpa [Pool.prior, hj] using ih j hj (hj.trans hi)
      · simp [Pool.prior, hj, zeroBounds, RatBounds.Contains]
    rw [Pool.value]
    have hzero : zeroBounds.Contains (0 : ℝ) := by simp [zeroBounds, RatBounds.Contains]
    exact (p.node i).op.correct ht (fun _ => hzero) (prior _) (prior _) (hc i hi)

end GoldbachEnergy
