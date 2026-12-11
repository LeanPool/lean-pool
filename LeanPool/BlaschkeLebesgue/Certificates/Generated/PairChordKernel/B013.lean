/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B013.Rows00
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B013.Rows06
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordKernel.B013.Rows13

/-! Assemble the checked row sums into a four-corner quadrature. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord.Kernel.B013

open FixedPoint

theorem pref0 : sumRange 0 row = some ⟨0, 0, 0, 0⟩ := rfl
theorem pref1 : sumRange 1 row = some ⟨67599485308, 71626165330, 66317263047, 70547954707⟩ :=
    addRow (f := row) pref0 row0
theorem pref2 : sumRange 2 row = some ⟨268035036920, 284167542078, 262999947207, 279950193151⟩ :=
    addRow (f := row) pref1 row1
theorem pref3 : sumRange 3 row = some ⟨588839552970, 625212977316, 577851972413, 616070747744⟩ :=
    addRow (f := row) pref2 row2
theorem pref4 : sumRange 4 row = some ⟨1010516890886, 1075292578269, 991795933668, 1059862486619⟩
    := addRow (f := row) pref3 row3
theorem pref5 : sumRange 5 row = some ⟨1508236609190, 1609486147112, 1480523714479, 1586927537240⟩
    := addRow (f := row) pref4 row4
theorem pref6 : sumRange 6 row = some ⟨2053893117704, 2199386411647, 2016503317935, 2169423653129⟩
    := addRow (f := row) pref5 row5
theorem pref7 : sumRange 7 row = some ⟨2618336521884, 2815242219740, 2571156258838, 2778149447474⟩
    := addRow (f := row) pref6 row6
theorem pref8 : sumRange 8 row = some ⟨3173563503974, 3428085329590, 3117000263459, 3384619197207⟩
    := addRow (f := row) pref7 row7
theorem pref9 : sumRange 9 row = some ⟨3694603919698, 4011586545361, 3629497737618, 3962878282393⟩
    := addRow (f := row) pref8 row8
theorem pref10 : sumRange 10 row = some ⟨4161029040385, 4543570843205, 4088538602262,
    4490991903260⟩ := addRow (f := row) pref9 row9
theorem pref11 : sumRange 11 row = some ⟨4557983900389, 5007091645466, 4479460510664,
    4952107881834⟩ := addRow (f := row) pref10 row10
theorem pref12 : sumRange 12 row = some ⟨4828929890099, 5331609027899, 4746405881469,
    5275592809844⟩ := addRow (f := row) pref11 row11
theorem pref13 : sumRange 13 row = some ⟨5000555848708, 5545142720376, 4915618736738,
    5489089483258⟩ := addRow (f := row) pref12 row12
theorem pref14 : sumRange 14 row = some ⟨5074770750320, 5643087511312, 4988873671981,
    5587464971947⟩ := addRow (f := row) pref13 row13
theorem pref15 : sumRange 15 row = some ⟨5074770750320, 5643087511312, 4988873671981,
    5587464971947⟩ := addRow (f := row) pref14 row14
theorem pref16 : sumRange 16 row = some ⟨5074770750320, 5643087511312, 4988873671981,
    5587464971947⟩ := addRow (f := row) pref15 row15
theorem pref17 : sumRange 17 row = some ⟨5074770750320, 5643087511312, 4988873671981,
    5587464971947⟩ := addRow (f := row) pref16 row16
theorem pref18 : sumRange 18 row = some ⟨5074770750320, 5643087511312, 4988873671981,
    5587464971947⟩ := addRow (f := row) pref17 row17
theorem pref19 : sumRange 19 row = some ⟨5074770750320, 5643087511312, 4988873671981,
    5587464971947⟩ := addRow (f := row) pref18 row18
theorem pref20 : sumRange 20 row = some ⟨5074770750320, 5643087511312, 4988873671981,
    5587464971947⟩ := addRow (f := row) pref19 row19

/-- The four integer corner sums at fixed-point precision 52. -/
def result : Corners ℤ := ⟨5074770750320, 5643087511312, 4988873671981, 5587464971947⟩

theorem checked : check 52 20 masks a0 a1 t0 t1 = some result :=
  Option.bind_eq_some_iff.2 ⟨params, params_ok, pref20⟩

end BlaschkeLebesgue.Certificates.PairChord.Kernel.B013
