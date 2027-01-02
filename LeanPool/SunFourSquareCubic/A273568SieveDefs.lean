/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Std

/-! # Sieve -/

@[expose] public section

namespace Sun273568

/-- Test whether the congruence has a square root modulo the given prime. -/
def qr (p m i : Nat) (strict : Bool) : Bool :=
  (List.range p).any fun j =>
    (!strict || j != 0) && (22 * i + j ^ 2) % p == (4 * m ^ 6) % p

/-- Set bit i exactly when the characteristic function holds at i below the bound. -/
def bits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => bits f i ||| (if f i then 1 <<< i else 0)

/-- Repeat a residue mask over successive translates of its period. -/
def repeatBits (p a : Nat) : Nat → Nat
  | 0 => a
  | k + 1 =>
    let b := repeatBits p a k
    b ||| (b <<< (p * 2 ^ k))

/-- Extend the permitted square-residue classes periodically as a bitset. -/
def qrMask (p m depth : Nat) (strict : Bool) : Nat :=
  repeatBits p (bits (fun i => qr p m i strict) p) depth

/-- Combine the prime-wise conditions for a fixed cubic parameter. -/
def goodBits (m : Nat) : Nat :=
  let a := qrMask 17 m 18 true
  let b := qrMask 19 m 18 true
  let c := qrMask 23 m 18 true
  let d := qrMask 29 m 17 true
  let anyPair := ((a ||| b) &&& (c ||| d)) ||| (a &&& b) ||| (c &&& d)
  let both := qrMask 3 m 21 true &&& qrMask 5 m 20 true
  let weak := qrMask 3 m 21 false &&& qrMask 5 m 20 false
  (both &&& (a ||| b ||| c ||| d)) ||| (weak &&& anyPair)

/-- Collect the residue classes covered by positive parameters up to the bound. -/
def through : Nat → Nat
  | 0 => 0
  | m + 1 => through m ||| (if (m + 1) % 11 = 0 then 0 else goodBits (m + 1))

/-- Construct a mask with the given number of low bits set. -/
@[noinline]
def completeMask (width : Nat) : Nat := (1 <<< width) - 1

/-- The mask for one full period of the sieve. -/
def full : Nat := completeMask 3231615

/-- Sieve a consecutive interval of candidate cubic parameters. -/
def throughRange (start : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 =>
    let m := start + count + 1
    throughRange start count ||| (if m % 11 = 0 then 0 else goodBits m)

theorem through_append_range (start count : Nat) :
    through (start + count) = through start ||| throughRange start count := by
  induction count with
  | zero => simp [throughRange]
  | succ count ih => rw [Nat.add_succ, through, throughRange, ih, Nat.or_assoc]

end Sun273568
