/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B018.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B018.Rows07
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B018.Rows14

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B018

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨97583634900, 99808353209, 96683801927, 99001387481⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨386568850452, 395501151253, 383123379257, 392429973968⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨848474990972, 868680853694, 841275861767, 862333935557⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1454511461261, 1490641987789, 1443005430294, 1480674037860⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨2168214050272, 2224939710996, 2152621806742, 2211791927957⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2948630222467, 3030501561660, 2929953825522, 3015407142923⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨3753673906641, 3864917567390, 3733596494809, 3849796246950⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨4543306016936, 4687576696514, 4524002881053, 4674837588844⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨5282209918256, 5462325648075, 5266099888896, 5454607926001⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨5941840029329, 6159529408784, 5931309883200,
    6159414405253⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨6501689396678, 6757375849978, 6498822220936,
    6767102584699⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨6949721024766, 7242362381742, 6956053739190,
    7263572798458⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨7268911629398, 7594340519574, 7284744745625,
    7627270695912⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨7449429772794, 7799311502150, 7473283529772,
    7842134378870⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨7524355975229, 7890032770833, 7554062086702,
    7940175071309⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨7524355975229, 7890032770833, 7554062086702,
    7940175071309⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨7524355975229, 7890032770833, 7554062086702,
    7940175071309⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨7524355975229, 7890032770833, 7554062086702,
    7940175071309⟩ := addRow (f := row) pref17 row17

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨7524355975229, 7890032770833, 7554062086702, 7940175071309⟩

theorem checked : check 52 18 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref18⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B018
