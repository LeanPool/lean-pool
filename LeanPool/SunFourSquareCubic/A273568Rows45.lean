/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Locate
public import LeanPool.SunFourSquareCubic.A273568Pass45

/-! # Rows45 -/

@[expose] public section

namespace Sun273568.Batch


theorem rows45 : AllRows 27 bands45 :=
  consRows (lo := 27) (grouped 28 group28 valid28)
    (consRows (lo := 28) (grouped 29 group29 valid29)
    (consRows (lo := 29) (grouped 30 group30 valid30)
    (consRows (lo := 30) (grouped 31 group31 valid31)
    (consRows (lo := 31) (grouped 32 group32 valid32)
    (consRows (lo := 32) (noneReady 33)
    (consRows (lo := 33) (grouped 34 group34 valid34)
    (consRows (lo := 34) (noneReady 35)
    (consRows (lo := 35) (grouped 36 group36 valid36)
    (consRows (lo := 36) (grouped 37 group37 valid37)
    (consRows (lo := 37) (grouped 38 group38 valid38)
    (consRows (lo := 38) (grouped 39 group39 valid39)
    (consRows (lo := 39) (noneReady 40)
    (consRows (lo := 40) (noneReady 41)
    (consRows (lo := 41) (grouped 42 group42 valid42)
    (consRows (lo := 42) (noneReady 43)
    (consRows (lo := 43) (noneReady 44)
    (consRows (lo := 44) (grouped 45 group45 valid45)
    (noRows 45))))))))))))))))))

theorem band45 (r : Nat) (hr : r < 3231615) (hit : (through 45).testBit r = true) :
    (through 27).testBit r = true ∨
      ∃ k, k ≤ 45 ∧ (through k).testBit r = true ∧ Starts k r := by
  have hlen : 27 + bands45.length = 45 := by rfl
  have hh := descend 27 bands45 r hr pass45 rows45
  rw [hlen] at hh
  exact hh hit

end Sun273568.Batch
