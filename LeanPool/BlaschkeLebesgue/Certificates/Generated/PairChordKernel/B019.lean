/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B019.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B019.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B019.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B019

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨99834785368, 102013897316, 99027819637, 101294147791⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨395563028023, 404315045389, 392491850736, 401595756073⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨868788445440, 888597159914, 862441527301, 883052831121⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1490805531142, 1526252675551, 1480837581214, 1517736726154⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2225168543626, 2280875441257, 2212020760585, 2270042300557⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨3030804206994, 3111301029826, 3015709788255, 3099610623154⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3865301697710, 3974832355106, 3850180377272, 3964440465798⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4688048367634, 4830330502456, 4675309259966, 4823884368690⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5462892447746, 5640858796226, 5455174725677, 5641227927645⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨6160195233052, 6375744097684, 6160080229526,
    6385720677618⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6758158400383, 7011937846624, 6767885135111,
    7033939704382⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨7243303969837, 7534548054255, 7264514386564,
    7570351542928⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7610594792827, 7937022395228, 7644127057371,
    7987544500939⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨7828419982934, 8181838171249, 7872443898984,
    8244931250536⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨7927901589530, 8299634747807, 7979826151825,
    8372325189779⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨7933591294344, 8307529998228, 7986554591494,
    8381526923299⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨7933591294344, 8307529998228, 7986554591494,
    8381526923299⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨7933591294344, 8307529998228, 7986554591494,
    8381526923299⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨7933591294344, 8307529998228, 7986554591494, 8381526923299⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B019
