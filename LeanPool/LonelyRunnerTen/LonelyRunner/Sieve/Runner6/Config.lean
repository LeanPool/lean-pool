/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

@[expose] public section

namespace LonelyRunner.Sieve567

/-- The exceptional residue tuple representatives for five moving runners. -/
def orbits5 : List (List Nat) := [[1, 2, 3, 4, 5], [1, 3, 4, 5, 9]]

/-- Primes with sieve certificates for five moving runners. -/
def P5 : List Nat := [83, 101, 103, 107, 131, 149, 151, 163, 167, 173, 179]

end LonelyRunner.Sieve567
