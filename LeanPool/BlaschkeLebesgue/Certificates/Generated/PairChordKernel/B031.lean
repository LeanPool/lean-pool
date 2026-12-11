/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B031.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B031.Rows07

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B031

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨94331987802, 96701477404, 93405976527, 95861124760⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨373658414927, 383170134326, 370092024689, 379948802127⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨819853546262, 841363286349, 812324550415, 834619263211⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1404699813289, 1443145088683, 1392474026266, 1432334393853⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2092498142743, 2152824997784, 2075539640462, 2138112298007⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2843221326142, 2930233277990, 2822204725898, 2912502118837⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3615825666786, 3733964388618, 3592053794873, 3714729878056⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4371386231785, 4524466074169, 4346629677967, 4505706701875⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5075741412439, 5266667036789, 5052025082794, 5250601282457⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨5701489299099, 5931986943258, 5680854379128,
    5920823907219⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6229216202228, 6499605229300, 6213484442871,
    6495297176680⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨6647905021826, 6956929125352, 6638467307225,
    6960948896896⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨6929325540144, 7270744999219, 6926253171623,
    7282994206947⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨7082224973902, 7447224994135, 7084570953627,
    7466430452301⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨7140693860267, 7520280970285, 7146928029034,
    7544539296083⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨7140693860267, 7520280970285, 7146928029034,
    7544539296083⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨7140693860267, 7520280970285, 7146928029034,
    7544539296083⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨7140693860267, 7520280970285, 7146928029034,
    7544539296083⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨7140693860267, 7520280970285, 7146928029034, 7544539296083⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B031
