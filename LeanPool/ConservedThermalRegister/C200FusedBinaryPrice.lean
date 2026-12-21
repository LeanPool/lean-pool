/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200FusedOuterMeter

/-! # Exact memory-meter attachment to the existing explicit binary-field prices -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Worst-case scan cost of the native binary alphabet for an inverse,
including the proved quadratic coefficient multiplication/check. -/
def binaryInversePrice (w : Nat) : Nat := 2 ^ w * (10 * w * w + w + 1)

/-- Existing primitive bit allowance: register/negation cost, inverse lookup,
then multiplication for division. Witnessed by the original finite field library. -/
def binaryPrimitivePrice (w : Nat) : Nat :=
  w + 1 + binaryInversePrice w + 10 * w * w + w + 1

/-- The native finite search tests every candidate and every element at most
once at a layer. This is an explicit bound, not a run-time cost oracle. -/
def binarySetupPrice (w : Nat) : Nat :=
  2 ^ w * (2 ^ w * (w + 1 + binaryInversePrice w + 1) + 1 + 1)

/-- Specialized resource assembly for one native binary-word decoder
execution. Explicit price attaches to its own measured primitive counter. -/
def binaryPaid (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) : Vector A k × Nat :=
  let r := outerBoth w op k t nodes samples
  (r.data, paidRuntime (binarySetupPrice w) (binaryPrimitivePrice w) r)

/-- Separate memory, field setup, and actual per-primitive bit allowances.
This core is independent of the native field's compiled package; the adapter
matches the exact field operations and price functions before venue use. -/
theorem binaryPaid_ok (w k t : Nat) (op : Ops A) (nodes samples : Vector A n) :
    (binaryPaid w op k t nodes samples).1 = outerReference op k t nodes samples ∧
    (binaryPaid w op k t nodes samples).2 ≤
      outerCap w k t n + binarySetupPrice w + scalarCap k t n * binaryPrimitivePrice w :=
  fusedRuntime_ok w k t (binarySetupPrice w) (binaryPrimitivePrice w) op nodes samples

end C200.Protected.ArrayCore
end
