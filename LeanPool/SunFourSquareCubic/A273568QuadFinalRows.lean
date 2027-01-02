/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof

/-! # Checking terminal pruning masks by representative -/

@[expose] public section

namespace Sun273568.Quad.Lite
open Sun273568.Mark

/-- Verify all terminal cells at one representative against the retained entries. -/
def checkFinalRow (F : Family) (q : Nat) (D E : List Vec) (Lfin : QuadLayer)
    (keptAll : List (List (List (Nat × Nat)))) (ix : Nat) : Bool :=
  let row := keptAll[ix]?.getD []
  (List.range 24).all fun t =>
    let m := Lfin.get 9 (ix * 24 + t)
    (m &&& keptMask F q D E ix t (row[t]?.getD [])) == m

end Sun273568.Quad.Lite
