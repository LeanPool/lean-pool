/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B036.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B036.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B036.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B036

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨105804067425, 107920316263, 105251978241, 107427198136⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨419513742374, 428023514646, 417456966522, 426205846274⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨923500147450, 942799270035, 919417978446, 939266898758⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1590094816737, 1624727280892, 1584114206015, 1619752413257⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2383858556567, 2438482309447, 2376874732878, 2433124010062⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3264361580292, 3343643006866, 3258048533970, 3339759575530⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨4189161308491, 4297603743317, 4185873926212, 4297754307404⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨5116695639459, 5258418093226, 5119279953759, 5265669628347⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨6008833376674, 6187322677920, 6020371635946, 6204989184167⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6832887503502, 7050749515412, 6856409541054,
    7082095150261⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7563048220864, 7821782041969, 7601240154406,
    7869719833363⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨8181151915974, 8480966109216, 8236088716653,
    8547779567442⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨8676826585862, 9016509925748, 8749748132468,
    9103618024882⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨9047355398024, 9424207743580, 9138497879199,
    9531985952768⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨9272760201071, 9679628274704, 9379721342043,
    9805544327143⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨9378377503992, 9807389778705, 9497896181170,
    9947997291065⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨9381696952371, 9811864150398, 9501885190709,
    9953276571767⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨9381696952371, 9811864150398, 9501885190709,
    9953276571767⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨9381696952371, 9811864150398, 9501885190709, 9953276571767⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B036
