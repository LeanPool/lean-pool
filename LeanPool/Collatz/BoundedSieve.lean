/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Defs
public import LeanPool.Collatz.PackedOrbit

/-!
# Residue sieve for bounded Collatz descent

A residue certificate at modulus `2^level` covers every integer in its class above the
representative. Checking the representative separately lets the sieve use a single tree for the
whole range, including numbers smaller than the leaf modulus.
-/

@[expose] public section

namespace Collatz

/-- Test both the representative and the symbolic trajectory above it. -/
def certifiesClass (fuel level residue : Nat) : Bool :=
  cert level residue && (residue.blt 2 || kdesc residue fuel residue)

/-- The power of three and the constant term of an affine accelerated orbit state. -/
def orbitPrefix (length residue : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (1, residue)
    (fun _ state =>
      (bif state.2 % 2 == 0 then state.1 else 3 * state.1, kstepT state.2)) length

/-- Test the remaining trajectories together after their common initial orbit segment. -/
def checkAfterPrefix (blocks fuel level residue : Nat) : Bool :=
  let data := orbitPrefix level residue
  ((blocks == 434) && Nat.ble level 24 && Nat.blt residue (2 ^ level) && Nat.ble 2 residue) &&
    Packed.vectorCheck (2 ^ level * Packed.laneIndices + residue * Packed.laneRepunit)
      (fuel - level) (data.1 * Packed.laneIndices + data.2 * Packed.laneRepunit)

/-- Replay the affine descent certificate once per class. Bisect only classes for which it fails. -/
def boundedSieve (blocks fuel : Nat) (depth : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun level residue =>
      certifiesClass fuel level residue || checkAfterPrefix blocks fuel level residue)
    (fun _ check level residue =>
      certifiesClass fuel level residue ||
        (check (level + 1) residue && check (level + 1) (residue + 2 ^ level))) depth

/-- Descending on both child classes certifies their parent without replaying its test. -/
theorem boundedSieve_of_children {blocks fuel depth level residue : Nat}
    (even : boundedSieve blocks fuel depth (level + 1) residue = true)
    (odd : boundedSieve blocks fuel depth (level + 1) (residue + 2 ^ level) = true) :
    boundedSieve blocks fuel (depth + 1) level residue = true := by
  change (certifiesClass fuel level residue ||
    (boundedSieve blocks fuel depth (level + 1) residue &&
      boundedSieve blocks fuel depth (level + 1) (residue + 2 ^ level))) = true
  simp only [even, odd, Bool.and_true, Bool.or_true]

end Collatz
