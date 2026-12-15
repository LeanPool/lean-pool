/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B021.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B021.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B021.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B021

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨104199813269, 106289280260, 103561729017, 105727406671⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨413010533451, 421407893599, 410621104905, 419326663700⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨908224736145, 927251057589, 903434143564, 923166091405⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1561344840775, 1595442798963, 1554195962525, 1589577182473⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2336021468645, 2389710879799, 2327374503356, 2383122953749⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3191023835415, 3268787114209, 3182560611037, 3263375399117⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨4083402076735, 4189506103679, 4077513182042, 4187894097848⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4971533221878, 5109804977776, 4971107303874, 5115125068871⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5817749574886, 5991329632419, 5825895131450, 6006936690961⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6590391037194, 6801490937853, 6610125741119,
    6830641197585⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7265216600895, 7514903772604, 7299158044257,
    7560433711968⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7826034235068, 8114062669021, 7876120438309,
    8178097202551⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨8264839151355, 8589537092817, 8332099139399,
    8673248344936⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨8567713484261, 8924438910884, 8651321817008,
    9026974616892⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨8738751722557, 9120383885452, 8836113481719,
    9238946268118⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨8799068982935, 9196691183477, 8906057589570,
    9326765988935⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨8799068982935, 9196691183477, 8906057589570,
    9326765988935⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨8799068982935, 9196691183477, 8906057589570,
    9326765988935⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨8799068982935, 9196691183477, 8906057589570, 9326765988935⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B021
