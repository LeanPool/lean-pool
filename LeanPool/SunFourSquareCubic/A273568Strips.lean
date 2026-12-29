/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Seed

/-! # Strips -/

@[expose] public section

namespace Sun273568.Strips
open Even

/-- The two data for the strips construction. -/
def two (v m : Nat) := (22 * v) % 5 != (4 * m ^ 6) % 5

/-- Check the pass condition in the strips reduction. -/
def pass (v p m b : Nat) : Bool :=
  let C := cost p (two v m)
  C != 0 && m % 3 != 0 && m % 11 != 0 &&
    allowed ((22 * v + 512 - (4 * m ^ 6) % 512) % 512) &&
    qr 5 m v (two v m) &&
    decide (4 * (1 + C ^ 2) * m ^ 6 ≤ 22 * v) &&
    (22 * 3840 * b + 4 * m ^ 6) % p == (22 * v) % p

/-- The row data for the strips construction. -/
abbrev Row := Nat × List Nat
/-- The band data for the strips construction. -/
abbrev Band := Nat × List Row × List Nat
/-- Certificate data describing the configured finite reduction. -/
abbrev Plan := List Band × Row

/-- Set the requested number of least significant bits. -/
def low (w : Nat) := (1 <<< w) - 1

/-- Extend a periodically repeated bitset. -/
def tile (v p d : Nat) : Nat :=
  let b := d / 256
  if pass v p (d % 256) b then
    ((repeatBits p (seed p) 1) >>> b) &&& low p
  else 0

/-- The union bits data for the strips construction. -/
def unionBits (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::is => f i ||| unionBits f is

/-- The row data for the strips construction. -/
def row (v : Nat) (r : Row) := unionBits (tile v r.1) r.2

/-- The bands data for the strips construction. -/
def bands (v w : Nat) : List Row → Nat
  | [] => 0
  | r::rs => repeatBits r.1 (row v r) ((w / r.1).log2 + 1) ||| bands v w rs

/-- The direct data for the strips construction. -/
def direct (v w k : Nat) :=
  let i := (wn k - v) / 3840
  if (decide (i < w) && wn k == v + 3840 * i && witnessTest k) then 1 <<< i else 0

/-- Check the cover condition in the strips reduction. -/
def cover (v : Nat) (b : Band) : Bool :=
  let m := low b.1
  ((bands v b.1 b.2.1 ||| unionBits (direct v b.1) b.2.2) &&& m) == m

/-- The scan data for the strips construction. -/
def scan (r : Row) (v : Nat) : List Band → Bool
  | [] => r.1 != 0 && row v r == low r.1
  | b :: bs => cover v b && scan r (v + 3840 * b.1) bs

/-- The start data for the strips construction. -/
def start (a : Nat) := a + 3840 * ((cutoff a + 3839 - a) / 3840)

/-- The verify data for the strips construction. -/
def verify (a : Nat) (plan : Plan) := scan plan.2 (start a) plan.1

end Sun273568.Strips
