/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B034.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B034.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B034.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B034

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨101369100117, 103584798394, 100683548213, 102968595861⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨401778165119, 410681747197, 399181469507, 408365414331⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨883377990506, 903547293076, 878058923983, 898869802051⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1518239901805, 1554376634034, 1510007938754, 1547310694767⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2270756461005, 2327637475800, 2260156277559, 2318906805794⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3100567035041, 3182921657914, 3088887294960, 3174010252145⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3965667932683, 4077988232015, 3954846922989, 4071043829667⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4825404765577, 4971707142305, 4817849629180, 4969355535255⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5643065309764, 5826628906160, 5641411262143, 5831725683825⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6387894515562, 6611003995489, 6394734601154,
    6626354790947⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7036475126188, 7300192870040, 7054090130983,
    7328272470016⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7573328985832, 7877315988448, 7603442339255,
    7920012016817⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7991062543119, 8333459926875, 8034638066754,
    8391859844363⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨8277005647572, 8652819741248, 8333482342568,
    8726332734453⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨8425898834050, 8826050262263, 8492648064357,
    8911749266330⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨8473742173327, 8888967861946, 8547503912983,
    8983232805236⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨8473742173327, 8888967861946, 8547503912983,
    8983232805236⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨8473742173327, 8888967861946, 8547503912983,
    8983232805236⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨8473742173327, 8888967861946, 8547503912983, 8983232805236⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B034
