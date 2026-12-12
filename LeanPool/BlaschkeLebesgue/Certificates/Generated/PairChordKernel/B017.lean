/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B017.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B017.Rows07

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B017

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨95285350442, 97556217693, 94286895117, 96656384721⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨377389141136, 386503767562, 373546576967, 383058296369⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨827753731569, 848360843658, 819651974359, 841161714451⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1417517060567, 1454336990687, 1404385684323, 1442830959718⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2110217893980, 2167969098368, 2092049999787, 2152376854836⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2865055226279, 2948306120750, 2842617771942, 2929629723799⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3640307829503, 3753263692300, 3615047558617, 3733186280459⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4396555517553, 4542802256406, 4370419278119, 4523499120511⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5099375835099, 5281609187890, 5074573534155, 5265499158518⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨5721368440289, 5941138130628, 5700110340313,
    5930607984486⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6243367007480, 6500861366685, 6227605163847,
    6497994190930⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨6654831458912, 6948720770806, 6646029381678,
    6955053485216⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨6929012016862, 7253261394450, 6927175673667,
    7268595132754⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨7075837633763, 7422006927903, 7079863260552,
    7444863280796⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨7124116931636, 7482347513312, 7131899307148,
    7510085615528⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨7124116931636, 7482347513312, 7131899307148,
    7510085615528⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨7124116931636, 7482347513312, 7131899307148,
    7510085615528⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨7124116931636, 7482347513312, 7131899307148,
    7510085615528⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨7124116931636, 7482347513312, 7131899307148, 7510085615528⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B017
