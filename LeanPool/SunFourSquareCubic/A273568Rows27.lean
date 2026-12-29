/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Locate
public import LeanPool.SunFourSquareCubic.A273568Pass27

/-! # Rows27 -/

@[expose] public section

namespace Sun273568.Batch


theorem rows27 : AllRows 21 bands27 :=
  consRows (lo := 21) (noneReady 22)
    (consRows (lo := 22) (grouped 23 group23 valid23)
    (consRows (lo := 23) (grouped 24 group24 valid24)
    (consRows (lo := 24) (grouped 25 group25 valid25)
    (consRows (lo := 25) (grouped 26 group26 valid26)
    (consRows (lo := 26) (grouped 27 group27 valid27)
    (noRows 27))))))

theorem band27 (r : Nat) (hr : r < 3231615) (hit : (through 27).testBit r = true) :
    (through 21).testBit r = true ∨
      ∃ k, k ≤ 27 ∧ (through k).testBit r = true ∧ Starts k r := by
  have hlen : 21 + bands27.length = 27 := by rfl
  have hh := descend 21 bands27 r hr pass27 rows27
  rw [hlen] at hh
  exact hh hit

end Sun273568.Batch
