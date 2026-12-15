/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B033.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B033.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B033.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B033

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨99075431555, 101341759708, 98315196779, 100656207803⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨392609920170, 401713825506, 389711686238, 399117129891⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨862654416363, 883265720178, 856646766304, 877946653650⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1481169617768, 1518068762701, 1471689794386, 1509836799647⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2212494959800, 2270516499768, 2199901229268, 2259916316318⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3016348909282, 3100249744175, 3001729648209, 3088570004088⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3851005545662, 3965265634180, 3836087931857, 3954444624481⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4676336114290, 4824911223009, 4663311184311, 4817356086608⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5456418418240, 5642471620203, 5447708567490, 5640817572574⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6161554379860, 6387194827946, 6159553251796,
    6394034913527⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6769608280724, 7035662849989, 6776421837852,
    7053277854773⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7266523543334, 7572360699688, 7283736232829,
    7602474053103⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7646471459692, 7989888903246, 7674954440367,
    8033464426873⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨7887800252832, 8261904109266, 7926525999827,
    8317750062858⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨8004535940987, 8400145691701, 8051212238310,
    8465643728390⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨8022217454754, 8423988335799, 8071368708307,
    8492588827841⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨8022217454754, 8423988335799, 8071368708307,
    8492588827841⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨8022217454754, 8423988335799, 8071368708307,
    8492588827841⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨8022217454754, 8423988335799, 8071368708307, 8492588827841⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B033
