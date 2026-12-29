/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Twins

/-! # Line Audit -/

@[expose] public section

namespace Sun273568.Lines
open Mark Twins Walk

/-- The finite list of prime-tagged projective directions. -/
abbrev Bundle := List (Int × Vec)
/-- The part data for the line audit construction. -/
abbrev Part := Nat × Nat × Nat × List Vec

/-- The tagged data for the line audit construction. -/
def tagged (a : Part) : Bundle := a.2.2.2.map (fun d => ((a.1:Int),d))

/-- The ordered data for the line audit construction. -/
def ordered : List Part → Bundle → Bool
  | [], l => l.isEmpty
  | a::tail, l =>
    let k := a.2.2.1
    let front := l.take k
    front.length == k && front.reverse.isSublist (tagged a) && ordered tail (l.drop k)

/-- Check the audit condition in the line audit reduction. -/
def audit (b : Book) (states : List Component) : Bool :=
  (keys states).all fun i =>
    let a := Mark.decode b i
    book0.reps.contains a.x && b.dirs.contains a.back && ordered b.other a.lines


theorem ok0 : audit book0 family0 = true := by decide +kernel
theorem ok1 : audit book1 family1 = true := by decide +kernel
theorem ok2 : audit book2 family2 = true := by decide +kernel
theorem ok3 : audit book3 family3 = true := by decide +kernel
theorem ok4 : audit book4 family4 = true := by decide +kernel
theorem ok5 : audit book5 family5 = true := by decide +kernel
theorem ok6 : audit book6 family6 = true := by decide +kernel
theorem ok7 : audit book7 family7 = true := by decide +kernel
theorem ok8 : audit book8 family8 = true := by decide +kernel
theorem ok9 : audit book9 family9 = true := by decide +kernel
end Sun273568.Lines
