/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCore
public import LeanPool.DegreeFibreSwitches.BoxFacts

/-! # Accounting for copies cancelled between signed squares -/

@[expose] public section
namespace DegreeBox.Lower

variable {n : Nat}

/-- The net change of the two lists of copies agrees with the endpoint change. -/
def Net (X Y R B : Graph n) : Prop := (B ++ X).Perm (R ++ Y)

/-- A balanced nonempty group of copies, allowing cancellations across colours. -/
structure Part (n : Nat) where
  /-- Red edge copies in this part, before any cancellation against blue copies. -/
  red : Graph n
  /-- Blue edge copies in this part, before any cancellation against red copies. -/
  blue : Graph n
  /-- Each red copy has strictly increasing endpoints. -/
  rc : Clean red
  /-- Each blue copy has strictly increasing endpoints. -/
  bc : Clean blue
  /-- At every vertex the red and blue degrees agree. -/
  same : Same red blue
  /-- The part contains equally many red and blue copies. -/
  eq : red.length = blue.length
  /-- The red list is nonempty, so equality of lengths also makes the blue list nonempty. -/
  pos : 0 < red.length

/-- All the red copies of the given groups. -/
def rs (D : List (Part n)) := D.flatMap Part.red
/-- All the blue copies of the given groups. -/
def bs (D : List (Part n)) := D.flatMap Part.blue

end DegreeBox.Lower
