/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Locate
public import LeanPool.SunFourSquareCubic.A273568Pass21

/-! # Rows21 -/

@[expose] public section

namespace Sun273568.Batch


theorem rows21 : AllRows 14 bands21 :=
  consRows (lo := 14) (join (join (join (join (join (join (join (join (join (join (join (join
    (join (join (join (join (join (join (join (join (join (join (join (join (join (piece test15x0
    cm15y0) (piece test15x0 cm15y1)) (piece test15x0 cm15y2)) (piece test15x0 cm15y3)) (piece
    test15x0 cm15y4)) (piece test15x0 cm15y5)) (piece test15x0 cm15y6)) (piece test15x0 cm15y7))
    (piece test15x0 cm15y8)) (piece test15x0 cm15y9)) (piece test15x0 cm15y10)) (piece test15x0
    cm15y11)) (piece test15x0 cm15y12)) (piece test15x0 cm15y13)) (piece test15x0 cm15y14))
    (piece test15x1 cm15y15)) (piece test15x1 cm15y16)) (piece test15x1 cm15y17)) (piece test15x1
    cm15y18)) (piece test15x1 cm15y19)) (piece test15x1 cm15y20)) (piece test15x1 cm15y21))
    (piece test15x1 cm15y22)) (piece test15x1 cm15y23)) (piece test15x1 cm15y24)) (piece test15x1
    cm15y25))
    (consRows (lo := 15) (join (piece test16x0 cm16y0) (piece test16x0 cm16y1))
    (consRows (lo := 16) (join (piece test17x0 cm17y0) (piece test17x0 cm17y1))
    (consRows (lo := 17) (piece test18x0 cm18y0)
    (consRows (lo := 18) (join (join (piece test19x0 cm19y0) (piece test19x0 cm19y1)) (piece
      test19x1 cm19y2))
    (consRows (lo := 19) (piece test20x0 cm20y0)
    (consRows (lo := 20) (join (join (join (piece test21x0 cm21y0) (piece test21x1 cm21y1))
      (piece test21x2 cm21y2)) (piece test21x3 cm21y3))
    (noRows 21)))))))

theorem band21 (r : Nat) (hr : r < 3231615) (hit : (through 21).testBit r = true) :
    (through 14).testBit r = true ∨
      ∃ k, k ≤ 21 ∧ (through k).testBit r = true ∧ Starts k r := by
  have hlen : 14 + bands21.length = 21 := by rfl
  have hh := descend 14 bands21 r hr pass21 rows21
  rw [hlen] at hh
  exact hh hit

end Sun273568.Batch
