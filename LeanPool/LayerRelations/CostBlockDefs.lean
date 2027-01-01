/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Totient

/-!
# Numerical certificates for a period

A block consists of a multiplier, a finite set of positive orders, a positive
rank allowance and a budget. These data carry no spectral hypotheses.
-/

@[expose] public section

namespace NP13

/-- The set of orders may be empty. A positive rank allowance is still required. -/
structure CostBlock where
  /-- Positive integer that scales the least common multiple of the orders. -/
  a : ℕ
  /-- Orders in the block, counted once each in the totient sum. -/
  orders : Finset ℕ
  /-- Positive upper bound on the sum of the totients of these orders. -/
  r : ℕ
  /-- Allowance charged to the ambient dimension budget for this block. -/
  b : ℕ
  a_pos : 0 < a
  orders_pos : ∀ d ∈ orders, 0 < d
  r_pos : 0 < r
  phi_le : (∑ d ∈ orders, d.totient) ≤ r
  fits : a * r ≤ b

/-- The least common multiple of the orders within a block. -/
def CostBlock.K (J : CostBlock) : ℕ := J.orders.lcm id

/-- The contribution of the block to the outer least common multiple. -/
def CostBlock.multiplier (J : CostBlock) : ℕ := J.a * J.K

/-- Blocks are indexed to count the dimensions of equal blocks separately.
For an empty family the outer lcm is one and the dimension sum is zero. -/
def HasBlocks (n P : ℕ) : Prop :=
  0 < P ∧ ∃ (t : ℕ) (J : Fin t → CostBlock),
    P ∣ Finset.univ.lcm (fun i => (J i).multiplier) ∧
    (∑ i, (J i).b) ≤ n - 1

end NP13
