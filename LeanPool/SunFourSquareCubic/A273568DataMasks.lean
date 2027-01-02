/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568DataPacked7

/-! # Masks for the finite range checks -/

@[expose] public section

namespace Sun273568.D

/-- The base2 data for the data masks construction. -/
noncomputable def base2 := packed7

/-- The shift2 data for the data masks construction. -/
noncomputable def shift2 (i : Nat) := tree base2 11 i <<< (2 * i ^ 2)
/-- The end2 data for the data masks construction. -/
noncomputable def end2 := tree base2 8 8192 <<< 134217728

/-- The numerical pair parameter for the data masks construction. -/
def pair (a b : Nat) : Nat := tile 240 ((1 <<< a) ||| (1 <<< b)) 20

/-- The need2 data for the data masks construction. -/
def need2 := (tile 4 14 20 &&& low 2250001) |||
    (pair 2 194 &&& low 142000001) ||| (pair 26 218 &&& low 26000001) |||
    (pair 234 234 &&& low 6000001)

/-- The numerical extra2 parameter for the data masks construction. -/
def extra2 : Nat := (1 <<< 1) ||| (1 <<< 29) ||| (1 <<< 43) ||| (1 <<< 74) |||
  (1 <<< 79) ||| (1 <<< 119)

/-- Mask the half-open interval between the two bit indices. -/
def span (a b : Nat) := low (b - a) <<< a

end Sun273568.D
