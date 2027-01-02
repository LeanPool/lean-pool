/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Criterion
public import LeanPool.SunFourSquareCubic.A273568Heads15
public import LeanPool.SunFourSquareCubic.A273568Heads16
public import LeanPool.SunFourSquareCubic.A273568Heads17
public import LeanPool.SunFourSquareCubic.A273568Heads18
public import LeanPool.SunFourSquareCubic.A273568Heads19
public import LeanPool.SunFourSquareCubic.A273568Heads20
public import LeanPool.SunFourSquareCubic.A273568Heads21

/-! # Pass21 -/

@[expose] public section

namespace Sun273568.Batch

/-- The bands21 data for the pass21 construction. -/
noncomputable def bands21 : List Nat := [
  (move mask15y0 ||| move mask15y1 ||| move mask15y2 ||| move mask15y3 ||| move mask15y4 ||| move
    mask15y5 ||| move mask15y6 ||| move mask15y7 ||| move mask15y8 ||| move mask15y9 ||| move
    mask15y10 ||| move mask15y11 ||| move mask15y12 ||| move mask15y13 ||| move mask15y14 |||
    move mask15y15 ||| move mask15y16 ||| move mask15y17 ||| move mask15y18 ||| move mask15y19
    ||| move mask15y20 ||| move mask15y21 ||| move mask15y22 ||| move mask15y23 ||| move
    mask15y24 ||| move mask15y25),
  (move mask16y0 ||| move mask16y1),
  (move mask17y0 ||| move mask17y1),
  (move mask18y0),
  (move mask19y0 ||| move mask19y1 ||| move mask19y2),
  (move mask20y0),
  (move mask21y0 ||| move mask21y1 ||| move mask21y2 ||| move mask21y3)]


theorem pass21 : passes 14 bands21 = true := by decide +kernel

end Sun273568.Batch
