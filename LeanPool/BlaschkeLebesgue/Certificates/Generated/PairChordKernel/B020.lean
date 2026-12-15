/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B020.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B020.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B020.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B020

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨102040001002, 104174034014, 101320251480, 103535949759⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨404376257797, 412949979118, 401656968485, 410560550568⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨888703691038, 908119257408, 883159362249, 903328664827⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1526414687513, 1561184348608, 1517898738122, 1554035470362⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2281102068413, 2335796907810, 2270268927720, 2327149942524⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3111600032535, 3190727473128, 3099909625871, 3182264248752⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3975210371628, 4083027676361, 3964818482327, 4077138781668⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4830793533066, 4971075694040, 4824347399302, 4970649776038⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5641414763296, 5817201934553, 5641783894716, 5825347491121⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6376397059842, 6589748415782, 6386373639775,
    6609483119711⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7012699271672, 7264477429926, 7034701129431,
    7298418873293⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7535455835267, 7825160123318, 7571259323940,
    7875246326564⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7938127517842, 8263787019267, 7988649623556,
    8331047007315⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨8196778795386, 8551957648185, 8260570868832,
    8634768639090⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨8334424920208, 8711893856171, 8409161867712,
    8807696972508⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨8361340631819, 8747357823026, 8440670941251,
    8848780318685⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨8361340631819, 8747357823026, 8440670941251,
    8848780318685⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨8361340631819, 8747357823026, 8440670941251,
    8848780318685⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨8361340631819, 8747357823026, 8440670941251, 8848780318685⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B020
