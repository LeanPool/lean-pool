/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B025.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B025.Rows05
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B025.Rows10
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B025.Rows15

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B025

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨76919422306, 79399362591, 76710361186, 79254216486⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨305994009625, 315957383792, 305239339304, 315461882315⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨679226572432, 701799404582, 677826294985, 700995296740⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1183779742958, 1224265637872, 1182001806127, 1223579556577⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨1802649657849, 1866548430130, 1801225026509, 1866892836316⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2515531335786, 2608513140993, 2515703983756, 2611341199530⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3299803976948, 3427636134878, 3303331772223, 3434946137857⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4131583290617, 4300012293908, 4140690568373, 4314302078264⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨4986782002909, 5201377852806, 5004068935708, 5225554032572⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨5842075188156, 6108048675908, 5870392414973,
    6145298968304⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6675762260511, 6997767833784, 6718061363535,
    7051407029187⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7468467354939, 7850404731931, 7527638617072,
    7923705863004⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨8203669782111, 8648496665598, 8282378335745,
    8744518764545⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨8868063094151, 9377629498206, 8968593322811,
    9499052212201⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨9451739397322, 10026651602669, 9575855577764,
    10175625152960⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨9948207395135, 10587726767156, 10097036376889,
    10765743587721⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨10354336032430, 11056315191050, 10528275516703,
    11264107340886⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨10658309527573, 11417073825359, 10856086679957,
    11653482730522⟩ := addRow (f := row) pref17 row17
theorem pref19 : sumRange 19 row = some ⟨10857745264591, 11664513628938, 11076512706380,
    11926562947041⟩ := addRow (f := row) pref18 row18
theorem pref20 : sumRange 20 row = some ⟨10967347278605, 11812639424844, 11203657860303,
    12096680731838⟩ := addRow (f := row) pref19 row19
theorem pref21 : sumRange 21 row = some ⟨10987566177889, 11844013340230, 11229055958109,
    12134764858256⟩ := addRow (f := row) pref20 row20
theorem pref22 : sumRange 22 row = some ⟨10987566177889, 11844013340230, 11229055958109,
    12134764858256⟩ := addRow (f := row) pref21 row21

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨10987566177889, 11844013340230, 11229055958109, 12134764858256⟩

theorem checked : check 52 22 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref22⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B025
