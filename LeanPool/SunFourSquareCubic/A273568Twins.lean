/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Projection
public import LeanPool.SunFourSquareCubic.A273568Mark0
public import LeanPool.SunFourSquareCubic.A273568Mark1
public import LeanPool.SunFourSquareCubic.A273568Mark2
public import LeanPool.SunFourSquareCubic.A273568Mark3
public import LeanPool.SunFourSquareCubic.A273568Mark4
public import LeanPool.SunFourSquareCubic.A273568Mark5
public import LeanPool.SunFourSquareCubic.A273568Mark6
public import LeanPool.SunFourSquareCubic.A273568Mark7
public import LeanPool.SunFourSquareCubic.A273568Mark8
public import LeanPool.SunFourSquareCubic.A273568Mark9

/-! # Twins -/

@[expose] public section

namespace Sun273568.Twins
open Mark Walk



/-- The keys data for the twins construction. -/
def keys (L : List Component) : List Nat :=
  L.flatMap fun g => (g.incoming ++ g.loop).map Arc.src


/-- Check the same pair condition in the twins reduction. -/
def samePair (b : Book) (i j : Nat) : Bool :=
  let u := Mark.decode b i
  let v := Mark.decode b j
  (i / (b.p + 1) == j / (b.p + 1)) && u.go != u.back &&
    u.x == v.x && u.lines == v.lines && u.back == v.go && u.go == v.back

/-- The side data for the twins construction. -/
def side (b : Book) (k i : Nat) := (i / (b.p + 1)).testBit k

/-- The paired data for the twins construction. -/
def paired (b : Book) : Nat → List Nat → Bool
  | 0, [i,j] => samePair b i j
  | 0, [] => true
  | 0, _ => false
  | _ + 1, [] => true
  | _ + 1, [_] => false
  | _ + 1, [i,j] => samePair b i j
  | k + 1, i::j::a::r =>
    let l := i::j::a::r
    paired b k (l.filter (side b k)) && paired b k (l.filter (fun x => !side b k x))

/-- The test pairs data for the twins construction. -/
def testPairs (b : Book) (l : List Component) (num : Nat) :=
  (keys l).length == 2 * num && paired b 36 (keys l)

theorem twins0 : testPairs book0 family0 40 = true := by decide +kernel
theorem twins1 : testPairs book1 family1 266 = true := by decide +kernel
theorem twins2 : testPairs book2 family2 264 = true := by decide +kernel
theorem twins3 : testPairs book3 family3 272 = true := by decide +kernel
theorem twins4 : testPairs book4 family4 63 = true := by decide +kernel
theorem twins5 : testPairs book5 family5 357 = true := by decide +kernel
theorem twins6 : testPairs book6 family6 406 = true := by decide +kernel
theorem twins7 : testPairs book7 family7 57 = true := by decide +kernel
theorem twins8 : testPairs book8 family8 315 = true := by decide +kernel
theorem twins9 : testPairs book9 family9 51 = true := by decide +kernel
end Sun273568.Twins
