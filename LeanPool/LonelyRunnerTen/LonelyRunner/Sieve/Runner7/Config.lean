/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

@[expose] public section

namespace LonelyRunner.Sieve567

/-- The exceptional residue tuple representatives for six moving runners. -/
def orbits6 : List (List Nat) := [[1, 2, 3, 4, 5, 6]]

/-- Primes with sieve certificates for six moving runners. -/
def P6 : List Nat := [37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

end LonelyRunner.Sieve567
