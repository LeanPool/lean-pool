/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B023.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B023.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B023.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B023

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨108385281209, 110387099880, 107894256476, 109961651629⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨429749934144, 437800177252, 427955593017, 436271755087⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨946099774039, 964358946300, 942673043872, 961543758554⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1629191174473, 1661962614885, 1624526100729, 1658416427037⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2442844454498, 2494542604594, 2438189742326, 2491696572278⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3345776434504, 3420827356264, 3343241730381, 3420996355107⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨4294636520655, 4397315785831, 4297075727302, 4403581048779⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨5246959820454, 5381183193805, 5257750502599, 5397168057921⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨6163753805765, 6332842786276, 6186503395584, 6362412306417⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨7011550766699, 7217997350604, 7049765645220,
    7264918234110⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨7763864503472, 8009117830296, 7820617418722,
    8076714821943⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨8401978712682, 8686271604474, 8479604759850,
    8777111412873⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨8915093484023, 9237320646926, 9014936878165,
    9352946583233⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨9300186214772, 9657839338260, 9422411172825,
    9798570875591⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨9536032286048, 9922374291892, 9677633970220,
    10085063060085⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨9648228921460, 10055840723482, 9805216659296,
    10236291391929⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨9651861375539, 10060588515443, 9809674127566,
    10242015103319⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨9651861375539, 10060588515443, 9809674127566,
    10242015103319⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨9651861375539, 10060588515443, 9809674127566, 10242015103319⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B023
