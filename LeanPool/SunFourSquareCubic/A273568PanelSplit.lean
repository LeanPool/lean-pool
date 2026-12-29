/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Combining checked geometric subdivisions -/

@[expose] public section

namespace Sun273568.Panels

theorem certify_split_of_true {p : Nat} {D : List Vec} {C : Nat} {s : Bool}
    {x b r : Vec} {first second third fourth : Tree}
    (hfirst : certify p D C s x (Geo.child b r 1 1 1) r first = true)
    (hsecond : certify p D C s x (Geo.child b r 1 (-1) (-1)) r second = true)
    (hthird : certify p D C s x (Geo.child b r (-1) 1 (-1)) r third = true)
    (hfourth : certify p D C s x (Geo.child b r (-1) (-1) 1) r fourth = true) :
    certify p D C s x b r (.split first second third fourth) = true := by
  simp only [certify, hfirst, hsecond, hthird, hfourth, Bool.and_self]

end Sun273568.Panels
