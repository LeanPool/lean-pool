/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

/-!
# Packed Collatz trajectories

Each 64-bit field represents one trajectory. The low bit in each field determines
whether that field's ordinary step is multiplication by three followed by addition
of one. A guard ensures the subsequent arithmetic cannot carry across field
boundaries. Setting the high bit before subtracting the starting values lets one
bitwise comparison check descent in all fields.
-/

@[expose] public section

namespace Collatz.Packed

/-- Radix of the packed orbit representation. -/
def laneBase : Nat := 2 ^ 64

/-- The packed vector with value one in every field. -/
def laneRepunit : Nat := (laneBase ^ 434 - 1) / (laneBase - 1)

/-- The packed vector with each zero-based field index as its value. -/
def laneIndices : Nat :=
  (433 * laneBase ^ 435 - 434 * laneBase ^ 434 + laneBase) / (laneBase - 1) ^ 2

/-- Perform one accelerated Collatz step per field when the fields satisfy `safe`. -/
def vectorStep (lanes : Nat) : Nat :=
  let parity := lanes &&& laneRepunit
  let oddValues := lanes &&& (parity * (laneBase - 1))
  (lanes + 2 * oddValues + parity) >>> 1

/-- Test whether the high two bits of every field are zero. -/
def safe (lanes : Nat) : Bool :=
  (lanes &&& (laneRepunit * (laneBase - 2 ^ 62))) == 0

/-- Compare every current value strictly to its starting value using the high-bit marker. -/
def allDescend (starts lanes : Nat) : Bool :=
  let marker := laneRepunit * 2 ^ 63
  ((lanes + marker - starts) &&& marker) == 0

/-- Search for simultaneous descent within the fuel while maintaining the field bounds. -/
def vectorCheck (starts fuel : Nat) : Nat → Bool :=
  Nat.rec
    (fun x => safe x && allDescend starts x)
    (fun _ recur x => safe x && (allDescend starts x || recur (vectorStep x))) fuel

end Collatz.Packed
