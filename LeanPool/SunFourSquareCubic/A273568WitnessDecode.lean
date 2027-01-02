/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Std

/-! # Packed four-square witnesses -/

@[expose] public section

namespace Sun273568

/- Packed nonnegative fields from low to high: m, z, y, x, w+2^20, n.
   Each record is checked by the kernel against both original equations. -/
/-- The wm data for the witness decode construction. -/
def wm (k : Nat) := k % 256
/-- The wz data for the witness decode construction. -/
def wz (k : Nat) : Int := ((k >>> 8) % 1048576 : Nat)
/-- The wy data for the witness decode construction. -/
def wy (k : Nat) : Int := ((k >>> 28) % 1048576 : Nat)
/-- The wx data for the witness decode construction. -/
def wx (k : Nat) : Int := ((k >>> 48) % 1048576 : Nat)
/-- The ww data for the witness decode construction. -/
def ww (k : Nat) : Int := (((k >>> 68) % 2097152 : Nat) : Int) - 1048576
/-- The wn data for the witness decode construction. -/
def wn (k : Nat) := k >>> 89

/-- Check both equations for the decoded finite witness. -/
def witnessTest (k : Nat) : Bool :=
  (ww k ^ 2 + wx k ^ 2 + wy k ^ 2 + wz k ^ 2 == (wn k : Int)) &&
  (ww k + wx k + 2 * wy k - 4 * wz k == 2 * (wm k : Int) ^ 3)

end Sun273568
