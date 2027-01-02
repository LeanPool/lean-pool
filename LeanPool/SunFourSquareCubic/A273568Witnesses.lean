/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568WitnessGroup0
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup1
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup2
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup3
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup4
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup5
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup6
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup7
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup8
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup9
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup10
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup11
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup12
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup13
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup14
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup15
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup16
public import LeanPool.SunFourSquareCubic.A273568WitnessGroup17

/-! # Finite four-square witnesses -/

@[expose] public section

namespace Sun273568

/-- The ordered list of encoded four-square witnesses. -/
def records : List Nat := [
    witnessGroup0, witnessGroup1, witnessGroup2, witnessGroup3, witnessGroup4, witnessGroup5,
    witnessGroup6, witnessGroup7, witnessGroup8, witnessGroup9, witnessGroup10,
    witnessGroup11, witnessGroup12, witnessGroup13, witnessGroup14, witnessGroup15,
    witnessGroup16, witnessGroup17].flatten

theorem records_ok : records.all witnessTest = true := by
  simp only [records, List.all_flatten, List.all_cons, List.all_nil,
    witnessGroup0_ok, witnessGroup1_ok, witnessGroup2_ok, witnessGroup3_ok, witnessGroup4_ok,
    witnessGroup5_ok, witnessGroup6_ok, witnessGroup7_ok, witnessGroup8_ok, witnessGroup9_ok,
    witnessGroup10_ok, witnessGroup11_ok, witnessGroup12_ok, witnessGroup13_ok,
    witnessGroup14_ok, witnessGroup15_ok, witnessGroup16_ok, witnessGroup17_ok, Bool.and_self]

end Sun273568
